#!/usr/bin/env python3
# -*- coding: utf-8 -*-
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 The NTFS-Rettung contributors
#
# EN: Licensed under the MIT License (see LICENSE). Free of charge, WITHOUT ANY WARRANTY.
#     Use at your own responsibility and risk. Repair functions write to the storage
#     device and can destroy data - work only on a copy (image) and make a backup first.
#     Large parts of the code were created with the help of AI. The software has been
#     tested, but not fully and not for every scenario; it may contain errors that can
#     lead to data loss or damage. Analysis and recovery only read; repair writes to the
#     device. Liability within the statutory provisions, otherwise excluded to the extent
#     permitted by law. See HAFTUNGSAUSSCHLUSS.md.
#
# DE: Lizenz: MIT (siehe LICENSE). Kostenlos, OHNE JEDE GEWAEHRLEISTUNG. Nutzung auf
#     eigene Verantwortung und eigenes Risiko. Reparaturfunktionen schreiben auf den
#     Datentraeger und koennen Daten zerstoeren - nur mit einer Kopie (Image) arbeiten und
#     vorher sichern. Grosse Teile des Codes wurden mit KI-Unterstuetzung erstellt. Die
#     Software wurde getestet, aber nicht im vollen Umfang und nicht fuer jedes Szenario;
#     es koennen Fehler enthalten sein, die zu Datenverlust oder Schaeden fuehren. Analyse
#     und Retten lesen nur; Reparieren schreibt auf den Datentraeger. Haftung im Rahmen der
#     gesetzlichen Vorschriften, im Uebrigen ausgeschlossen, soweit gesetzlich zulaessig.
#     Siehe HAFTUNGSAUSSCHLUSS.md.
"""
ntfsrettung.py - Analyse, Dateirettung und Reparatur fuer NTFS, FAT12/16/32, exFAT und ext2/3/4.
Dazu: RAID-Verbuende als Quelle (raid:auto:A,B,C - Linux-md 0/1/4/5/6/10/linear, sonst raid:raten: oder von Hand),
Rohdateisuche ohne Dateisystem (rohdateien), Datentraeger-Art und SMART-Warnung.

  * Analyse   : findet Partitionen und Fehler im Dateisystem (liest nur)
  * Retten    : extrahiert alle Dateien mit Namen und Ordnerstruktur (liest nur)
  * Reparieren: behebt Fehler nur nach ausdruecklicher Bestaetigung, mit Rueckgaengig-Datei

Ohne Argumente startet die Oberflaeche (oder ein Terminal-Menue).
Nur Python-3-Standardbibliothek; Linux (auch Live-Systeme) und Windows.
Texte bewusst ohne Umlaute, damit sie in jeder Windows-Konsole lesbar sind.
"""

import argparse
import bisect
import copy
import csv
import errno
import heapq
import os
import shutil
import stat
import struct
import sys
import time
import zlib

VERSION = "1.0"
NTFS_EPOCH = 116444736000000000
CHUNK = 4 * 1024 * 1024
SYSTEM_RECORDS = 16          # 0-15 sind NTFS-Systemdateien
EXTEND_REC = 11
ROOT_REC = 5

# --------------------------------------------------------------------------
# Hilfsfunktionen
# --------------------------------------------------------------------------

_U16 = struct.Struct("<H").unpack_from
_U32 = struct.Struct("<I").unpack_from
_U64 = struct.Struct("<Q").unpack_from
_REC_HDR = struct.Struct("<4sHHQHHHH").unpack_from        # FILE-Kopf bis 0x18
_ATTR_HDR = struct.Struct("<IIBBHH").unpack_from           # Typ, Laenge, nonres, nlen, noff, flags
_RES = struct.Struct("<IH").unpack_from                    # Wertlaenge, Wertoffset (ab 0x10)
_NONRES = struct.Struct("<QQHH4xQQQ").unpack_from          # svcn, evcn, roff, cu, alloc, real, init (ab 0x10)


def u16(b, o): return _U16(b, o)[0]
def u32(b, o): return _U32(b, o)[0]
def u64(b, o): return _U64(b, o)[0]
def s8(v): return v - 256 if v > 127 else v


def human(n):
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if abs(n) < 1024 or unit == "TB":
            return f"{n:.1f} {unit}" if unit != "B" else f"{n} B"
        n /= 1024.0


def ntfs_time(t):
    if not t:
        return None
    v = (t - NTFS_EPOCH) / 1e7
    if v < 0 or v > 4102444800:   # vor 1970 oder nach 2100 -> unplausibel
        return None
    return v


class Cancelled(RuntimeError):
    pass


class Log:
    """Ausgabe ins Terminal oder (mit sink) in die GUI."""

    def __init__(self, quiet=False, sink=None, cancel=None):
        self.quiet = quiet
        self.sink = sink          # Funktion(art, text) fuer die GUI
        self.cancel = cancel      # threading.Event zum Abbrechen
        self.lines = []
        self._last = 0
        self._rate = {}

    def check(self):
        if self.sink is not None:
            time.sleep(0)            # GUI-Thread kurz ranlassen (Balken/Zahlen bleiben fluessig)
        if self.cancel is not None and self.cancel.is_set():
            raise Cancelled("Vom Benutzer abgebrochen.")

    def rate(self, key, label, done, total):
        """Fortschritt mit Geschwindigkeit und Restzeit."""
        now = time.time()
        t0, d0 = self._rate.setdefault(key, (now, done))
        el = now - t0
        speed = (done - d0) / el if el > 1 else 0
        eta = ""
        if speed > 0 and total > done:
            sec = (total - done) / speed
            eta = (f"  noch ca. {int(sec // 3600)} h {int(sec % 3600 // 60)} min" if sec >= 3600
                   else f"  noch ca. {int(sec // 60)} min {int(sec % 60)} s")
        self.progress(f"{label} {human(done)} / {human(total)}  ({human(speed)}/s){eta}")

    def __call__(self, msg=""):
        self.lines.append(msg)
        if len(self.lines) > 200000:          # lange Sitzungen: Speicher begrenzen
            del self.lines[:50000]
        if self.sink:
            self.sink("line", msg)
        elif not self.quiet:
            print(msg, flush=True)

    def progress(self, msg):
        self.check()
        now = time.time()
        if now - self._last < 0.3:
            return
        self._last = now
        if self.sink:
            self.sink("progress", msg.strip())
        elif not self.quiet:
            sys.stdout.write("\r" + msg[:110].ljust(110))
            sys.stdout.flush()

    def end_progress(self):
        if self.sink:
            self.sink("progress", "")
        elif not self.quiet:
            sys.stdout.write("\r" + " " * 110 + "\r")
            sys.stdout.flush()


# --------------------------------------------------------------------------
# Plattform: Linux und Windows
# --------------------------------------------------------------------------

IS_WIN = os.name == "nt"


def is_device_path(path):
    r"""True fuer Festplatten: /dev/sdX unter Linux, \\.\PhysicalDriveN unter Windows."""
    if IS_WIN:
        return path.startswith("\\\\.\\") or path.startswith("//./")
    try:
        return stat.S_ISBLK(os.stat(path).st_mode)
    except OSError:
        return False


def path_exists(path):
    if path.lower().startswith("raid:"):
        try:
            return all(n is None or path_exists(n) for n in parse_raid_spec(path)[1])
        except RuntimeError:
            return False
    if IS_WIN and is_device_path(path):
        try:
            open(path, "rb").close()
            return True
        except OSError:
            return False
    return os.path.exists(path)


def is_admin():
    try:
        if IS_WIN:
            import ctypes
            return bool(ctypes.windll.shell32.IsUserAnAdmin())
        return os.geteuid() == 0
    except Exception:
        return False


def win_disk_size(f):
    """Groesse einer Windows-Festplatte (IOCTL_DISK_GET_LENGTH_INFO)."""
    import ctypes
    import msvcrt
    from ctypes import wintypes
    h = msvcrt.get_osfhandle(f.fileno())
    out = ctypes.c_longlong(0)
    ret = wintypes.DWORD(0)
    ok = ctypes.windll.kernel32.DeviceIoControl(wintypes.HANDLE(h), 0x0007405C, None, 0,
                                                ctypes.byref(out), 8, ctypes.byref(ret), None)
    if not ok:
        raise OSError("Groesse der Festplatte nicht ermittelbar (als Administrator starten?)")
    return out.value


def list_disks():
    """Erkannte Festplatten: Liste von (Pfad, Groesse, Beschreibung)."""
    disks = []
    if IS_WIN:
        for i in range(32):
            path = f"\\\\.\\PhysicalDrive{i}"
            try:
                with open(path, "rb", buffering=0) as f:
                    disks.append((path, win_disk_size(f), f"Festplatte {i}"))
            except OSError:
                continue
        return disks
    base = "/sys/block"
    if not os.path.isdir(base):
        return disks
    for name in sorted(os.listdir(base)):
        if name.startswith(("ram", "zram", "dm-", "sr", "fd")):
            continue
        try:
            sectors = int(open(f"{base}/{name}/size").read().strip())
        except (OSError, ValueError):
            continue
        if sectors == 0:
            continue
        model = ""
        for fn in ("device/model", "device/name"):
            try:
                model = open(f"{base}/{name}/{fn}").read().strip()
                break
            except OSError:
                pass
        try:
            vendor = open(f"{base}/{name}/device/vendor").read().strip()
            if vendor.startswith("0x") or vendor == "ATA":     # Kennnummer statt Name bzw. nichtssagend
                vendor = ""
        except OSError:
            vendor = ""
        try:
            rem = open(f"{base}/{name}/removable").read().strip() == "1"
        except OSError:
            rem = False
        desc = " ".join(x for x in (vendor, model) if x) or name
        if name.startswith("loop"):              # Loop-Geraet: zeigen, auf welche Image-Datei es verweist
            try:
                backing = open(f"{base}/{name}/loop/backing_file").read().strip()
            except OSError:
                backing = ""
            desc = f"Loop-Geraet -> {backing}" if backing else "Loop-Geraet"
        disks.append((f"/dev/{name}", sectors * 512, desc + ("  (Wechseldatentraeger/USB)" if rem else "")))
    return disks


def _desktop_user():
    """Der eigentliche Benutzer, wenn das Programm per sudo oder pkexec als root laeuft: (name, uid) oder None."""
    if IS_WIN or not hasattr(os, "geteuid") or os.geteuid() != 0:
        return None
    import pwd
    for var in ("SUDO_UID", "PKEXEC_UID"):
        v = os.environ.get(var)
        if v and v.isdigit() and int(v) != 0:
            try:
                return pwd.getpwuid(int(v)).pw_name, int(v)
            except KeyError:
                pass
    return None


def open_with_desktop(path):
    """Datei im passenden Programm oeffnen - unter Linux als der angemeldete Benutzer, nicht als root.
    Rueckgabe (ok, grund)."""
    import subprocess
    try:
        if IS_WIN:
            os.startfile(path)
            return True, ""
        if sys.platform == "darwin":
            subprocess.Popen(["open", path])
            return True, ""
        cmd = ["xdg-open", path]
        du = _desktop_user()
        if du:
            name, uid = du
            try:                                   # Kopie und Ordner fuer den Benutzer lesbar machen
                os.chmod(os.path.dirname(path), 0o755)
                os.chmod(path, 0o644)
            except OSError:
                pass
            env = [f"HOME=/home/{name}", f"XDG_RUNTIME_DIR=/run/user/{uid}",
                   f"DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/{uid}/bus"]
            for k in ("DISPLAY", "WAYLAND_DISPLAY", "XAUTHORITY"):
                if os.environ.get(k):
                    env.append(f"{k}={os.environ[k]}")
            if not os.environ.get("DISPLAY") and not os.environ.get("WAYLAND_DISPLAY"):
                env.append("DISPLAY=:0")
            runner = ["runuser", "-u", name, "--"] if shutil.which("runuser") else ["sudo", "-u", name]
            cmd = runner + ["env"] + env + cmd
        if not shutil.which("xdg-open"):
            return False, "xdg-open fehlt"
        pr = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        try:
            rc = pr.wait(timeout=4)                # xdg-open kehrt meist sofort zurueck
        except subprocess.TimeoutExpired:
            return True, ""                        # laeuft noch = Programm startet
        if rc != 0:
            err = (pr.stderr.read() or b"").decode("utf-8", "replace").strip().splitlines()
            return False, (err[-1] if err else f"Fehlercode {rc}")
        return True, ""
    except Exception as ex:
        return False, str(ex)


def target_fs(path):
    """Dateisystem des Zielordners (z. B. 'ntfs', 'vfat', 'exfat', 'ext4', 'FAT32')."""
    path = os.path.abspath(path)
    try:
        if IS_WIN:
            import ctypes
            root = os.path.splitdrive(path)[0] + "\\"
            buf = ctypes.create_unicode_buffer(64)
            if ctypes.windll.kernel32.GetVolumeInformationW(root, None, 0, None, None, None, buf, 64):
                return buf.value
            return ""
        best, fs = "", ""
        with open("/proc/mounts") as f:
            for line in f:
                parts = line.split()
                if len(parts) >= 3:
                    mp = parts[1].replace("\\040", " ")
                    if (path == mp or path.startswith(mp.rstrip("/") + "/")) and len(mp) > len(best):
                        best, fs = mp, parts[2]
        return fs
    except Exception:
        return ""


def _disk_of_dir(path):
    """Name der physischen Platte, auf der ein Ordner liegt (z. B. 'sdb' bzw. 'PhysicalDrive1') oder None."""
    try:
        if IS_WIN:
            import ctypes
            from ctypes import wintypes
            drive = os.path.splitdrive(os.path.abspath(path))[0]
            if not drive or drive.startswith("\\\\"):
                return None
            h = ctypes.windll.kernel32.CreateFileW(f"\\\\.\\{drive}", 0, 3, None, 3, 0, None)
            if h in (-1, 0xFFFFFFFF, None):
                return None
            buf = (ctypes.c_ulong * 3)()
            ret = wintypes.DWORD()
            ok = ctypes.windll.kernel32.DeviceIoControl(wintypes.HANDLE(h), 0x2D1080, None, 0,
                                                        ctypes.byref(buf), 12, ctypes.byref(ret), None)
            ctypes.windll.kernel32.CloseHandle(wintypes.HANDLE(h))
            return f"PhysicalDrive{buf[1]}" if ok else None
        st = os.stat(path)
        link = os.path.realpath(f"/sys/dev/block/{os.major(st.st_dev)}:{os.minor(st.st_dev)}")
        parts = link.split("/")
        if "block" in parts:
            return parts[parts.index("block") + 1]
    except (OSError, AttributeError, ValueError, IndexError):
        pass
    return None


def check_target(img, outdir):
    """Verhindert, dass auf die Quellplatte selbst gerettet wird (das ueberschreibt, was man retten will)."""
    if not getattr(img, "is_device", False):
        return
    if hasattr(img, "members"):                      # RAID: jedes Mitglied einzeln pruefen
        for m in img.members:
            if m is not None:
                check_target(m, outdir)
        return
    d = outdir
    while d and not os.path.exists(d):
        d = os.path.dirname(d)
    disk = _disk_of_dir(d or ".")
    src = os.path.basename(img.path.replace("\\", "/").rstrip("/"))
    same = disk and src and (src.lower() == disk.lower() or (
        src.startswith(disk) and src[len(disk):].lstrip("p").isdigit()))    # /dev/sdb1 liegt auf sdb
    if same:
        raise RuntimeError(f"Der Zielordner liegt auf der Quellplatte selbst ({img.path}). Dorthin zu retten wuerde "
                           "genau die Daten ueberschreiben, die gerettet werden sollen. Bitte eine ANDERE Platte waehlen.")


def preflight(vol, outdir, deleted=False, only=None, log=None):
    """Prueft VOR dem Sichern Platz und Dateigroessen-Grenzen des Ziels.
    Rueckgabe: Liste von Warntexten (leer = alles in Ordnung)."""
    ex = Extractor(vol, outdir, log or Log(quiet=True), deleted=deleted)
    todo = ex.candidates()
    if only:
        pref = [os.path.normpath(p) for p in only]
        todo = [e for e in todo if any(os.path.normpath(ex.rel_of(e)) == p or
                                       os.path.normpath(ex.rel_of(e)).startswith(p + os.sep) for p in pref)]
    sizes = [e.streams[""].size for e in todo if not e.isdir and "" in e.streams]
    need = sum(sizes)
    os.makedirs(outdir, exist_ok=True)
    free = shutil.disk_usage(outdir).free
    fs = target_fs(outdir)
    warn = []
    if need > free:
        warn.append(f"Zu wenig Platz im Ziel: noetig ca. {human(need)}, frei nur {human(free)}. "
                    f"Es wuerden nur etwa {human(free)} gesichert, der Rest scheitert.")
    if fs.lower() in ("vfat", "fat32", "fat", "msdos"):
        big = [x for x in sizes if x >= 4 * 1024 ** 3]
        if big:
            warn.append(f"Das Ziel ist FAT32 - dort passen keine Dateien ueber 4 GB. {len(big)} Dateien "
                        f"({human(sum(big))}) wuerden scheitern. Ziel mit NTFS, exFAT oder ext4 nehmen.")
    return warn, need, free, fs


def long_path(p):
    """Windows: lange Pfade (> 260 Zeichen) erlauben."""
    if IS_WIN:
        p = os.path.abspath(p)
        if p.startswith("\\\\?\\"):
            return p
        if p.startswith("\\\\"):                    # UNC: \\server\share -> \\?\UNC\server\share
            return "\\\\?\\UNC\\" + p[2:]
        return "\\\\?\\" + p
    return p


# --------------------------------------------------------------------------
# Image / Geraet lesen (nur lesend) + ddrescue-Mapdatei
# --------------------------------------------------------------------------

def load_ddrescue_map(path):
    """Liefert sortierte Liste nicht geretteter Bereiche (start, ende)."""
    bad = []
    first_data = True
    with open(path, "r", errors="replace") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split()
            if first_data:              # Statuszeile: pos status [pass]
                first_data = False
                if len(parts) >= 2 and len(parts) <= 3 and len(parts[1]) == 1 and not parts[1].startswith("0x"):
                    continue
            if len(parts) < 3 or parts[2] not in ("?", "*", "/", "-", "+"):
                continue
            try:
                pos, size, st = int(parts[0], 0), int(parts[1], 0), parts[2]
            except ValueError:
                continue
            if st != "+" and size > 0:
                if bad and bad[-1][1] == pos:
                    bad[-1] = (bad[-1][0], pos + size)
                else:
                    bad.append((pos, pos + size))
    bad.sort()
    return bad


class Image:
    def __new__(cls, path="", *a, **k):
        if cls is Image and isinstance(path, str) and path.lower().startswith("raid:"):
            return object.__new__(RaidImage)          # 'raid:...' als Quelle: Verbund aus mehreren Mitgliedern
        return object.__new__(cls)

    def __init__(self, path, mapfile=None, writable=False):
        self.path = path
        self.writable = writable
        mode = "r+b" if writable else "rb"
        self.is_device = is_device_path(path)
        try:
            self.f = open(path, mode, buffering=0)
        except PermissionError:
            raise RuntimeError(f"Kein Zugriff auf {path} - bitte als "
                               f"{'Administrator' if IS_WIN else 'root (sudo)'} starten.")
        except FileNotFoundError:
            raise RuntimeError(f"{path} gibt es nicht (Pfad pruefen; Festplatte noch angeschlossen?).")
        except IsADirectoryError:
            raise RuntimeError(f"{path} ist ein Ordner - bitte ein Image oder eine Festplatte waehlen.")
        except OSError as ex:
            raise RuntimeError(f"{path} laesst sich nicht oeffnen: {ex.strerror or ex}")
        if IS_WIN and self.is_device:
            self.size = win_disk_size(self.f)
            self.align = 4096        # Windows-Festplatten nur in ganzen Sektoren lesbar
        else:
            self.size = self.f.seek(0, 2)
            self.align = 1
        if mapfile and not os.path.isfile(mapfile):
            self.f.close()
            raise RuntimeError(f"Mapdatei {mapfile} nicht gefunden.")
        self.bad = load_ddrescue_map(mapfile) if mapfile else []
        self.bad_starts = [b[0] for b in self.bad]
        self.read_errors = 0

    def close(self):
        self.f.close()

    def bad_bytes(self, off, n):
        """Anzahl Bytes in [off, off+n) die laut Mapdatei nicht gelesen wurden."""
        if not self.bad:
            return 0
        end = off + n
        i = max(0, bisect.bisect_right(self.bad_starts, off) - 1)
        total = 0
        while i < len(self.bad) and self.bad[i][0] < end:
            s, e = self.bad[i]
            if e > off:
                total += min(e, end) - max(s, off)
            i += 1
        return total

    def read(self, off, n):
        if n <= 0:
            return b""
        if off >= self.size or off < 0:
            return bytes(n)
        want = min(n, self.size - off)
        if self.align > 1:
            al = self.align
            a = off - off % al
            e = min(-(-(off + want) // al) * al, -(-self.size // al) * al)
            data = self._raw(a, e - a)[off - a: off - a + want]
        else:
            data = self._raw(off, want)
        if len(data) < n:
            data += bytes(n - len(data))
        return data

    read_time = 0.0
    zeroed_bytes = 0          # Bytes, die wegen Lesefehlern als Nullen geliefert wurden (versucht, defekt)
    skipped_bytes = 0         # Bytes, die hinter einer Fehlerserie uebersprungen wurden (nicht versucht)
    skip_max = 1 << 20        # groesster Sprung hinter einer Fehlerserie; 0 = nie ueberspringen
    dead = ()                 # in DIESEM Lauf als unlesbar erkannte Bereiche (start, ende), sortiert
    dead_starts = ()

    @staticmethod
    def _merge(lst, starts, a, e):
        """Bereich [a, e) in eine sortierte, ueberlappungsfreie Liste einfuegen."""
        i = bisect.bisect_left(starts, a)
        if i > 0 and lst[i - 1][1] >= a:
            i -= 1
            a = lst[i][0]
        j = i
        while j < len(lst) and lst[j][0] <= e:
            e = max(e, lst[j][1])
            j += 1
        lst[i:j] = [(a, e)]
        starts[i:j] = [a]

    def _note_bad(self, a, e, tried=True):
        """Unlesbaren Bereich merken: er wird nie wieder angefasst (schont die Platte, spart die Wartezeit)
        und zaehlt ueber bad_bytes() bei jeder betroffenen Datei als 'unlesbar'."""
        if e <= a:
            return
        if not isinstance(self.dead, list):
            self.dead, self.dead_starts = [], []
        if "tried_ranges" not in self.__dict__:
            self.tried_ranges, self.skipped_ranges = [], []
        if tried:
            self.read_errors += 1
            self.zeroed_bytes += e - a
            self.tried_ranges.append((a, e))
        else:
            self.skipped_bytes += e - a
            self.skipped_ranges.append((a, e))
        self._merge(self.dead, self.dead_starts, a, e)
        self._merge(self.bad, self.bad_starts, a, e)

    def _dead_end(self, pos):
        """Ende des bekannten unlesbaren Bereichs, in dem pos liegt - sonst None."""
        i = bisect.bisect_right(self.dead_starts, pos) - 1
        if i >= 0 and self.dead[i][1] > pos:
            return self.dead[i][1]
        return None

    def _dead_next(self, pos, end):
        """Anfang des naechsten bekannten unlesbaren Bereichs in (pos, end) - sonst end."""
        i = bisect.bisect_right(self.dead_starts, pos)
        if i < len(self.dead) and self.dead[i][0] < end:
            return self.dead[i][0]
        return end

    def _raw(self, off, n):
        t0 = time.perf_counter()
        try:
            if self.dead and (self._dead_end(off) is not None or self._dead_next(off, off + n) < off + n):
                return self._read_careful(off, n)       # bekannte Schadstelle im Bereich: gezielt umgehen
            try:
                self.f.seek(off)
                data = self.f.read(n)
                while data is not None and len(data) < n:      # kurze Lesungen (Geraete) fortsetzen
                    more = self.f.read(n - len(data))
                    if not more:
                        break
                    data += more
                return data
            except OSError:
                return self._read_careful(off, n)
        finally:
            self.read_time += time.perf_counter() - t0

    def _read_careful(self, off, n):
        """Bei Lesefehlern (wie ddrescue): in 64-KB-Stuecken lesen, an einer Fehlerstelle auf 4 KB
        verfeinern, nur wirklich defekte Stuecke werden zu Nullen. Jedes Byte landet an SEINER Stelle -
        auch wenn das Geraet vor einem defekten Sektor nur einen Teil liefert (kurze Lesung).
        Nach mehreren Fehlern in Folge wird mit wachsender Weite uebersprungen (hoechstens skip_max),
        damit eine sterbende Platte nicht stundenlang auf derselben Schadstelle arbeitet."""
        out = bytearray(n)
        unit = max(4096, self.align)
        big = max(65536, unit)
        end = off + n
        pos, step, fails = off, big, 0
        while pos < end:
            d = self._dead_end(pos)
            if d is not None:                      # schon als unlesbar bekannt: nicht noch einmal anfassen
                pos = min(d, end)
                continue
            want = min(step, self._dead_next(pos, end) - pos)
            try:
                self.f.seek(pos)
                got = self.f.read(want)
            except OSError:
                got = None
            if got:
                out[pos - off: pos - off + len(got)] = got
                pos += len(got)
                fails = 0
                if len(got) == want and step < big:
                    step = min(big, step * 2)
                continue
            if got is not None:                    # 0 Byte ohne Fehler = Ende der Quelle
                break
            if want > unit:                        # Fehler irgendwo im Stueck: feiner nachlesen
                step = unit
                continue
            self._note_bad(pos, pos + want)
            pos += want
            fails += 1
            if fails >= 4 and self.skip_max:       # Fehlerserie: Sprungweite verdoppeln (8 KB ... skip_max)
                jump = min(unit << min(fails - 3, 16), self.skip_max, end - pos)
                jump -= jump % unit
                if jump > 0:
                    self._note_bad(pos, pos + jump, tried=False)
                    pos += jump
        return bytes(out)

    undo = None

    def write(self, off, data):
        # Schutz: Unter Windows wird blockweise (4 KB) geschrieben. Die NACHBARsektoren im Block werden vorher
        # gelesen und unveraendert zurueckgeschrieben. Ist einer davon unlesbar, kaeme er als Nullen zurueck und
        # wuerde beim Schreiben endgueltig zerstoert - dann wird NICHT geschrieben.
        # Die Schreibstelle selbst darf unlesbar sein (genau die soll ja ersetzt werden).
        def neighbor(a_, n_):
            if n_ <= 0:
                return b""
            before = self.read_errors
            if self.bad_bytes(a_, n_):
                raise RuntimeError(f"Ein Nachbarsektor der Schreibstelle (Byte {a_}) ist unlesbar (Mapdatei/Lesefehler) - "
                                   "nichts geschrieben. Bitte zuerst ein Image mit ddrescue machen und dort reparieren.")
            d = self._raw(a_, n_).ljust(n_, b"\0")
            if self.read_errors != before:
                raise RuntimeError(f"Lesefehler in einem Nachbarsektor der Schreibstelle (Byte {a_}) - nichts geschrieben, "
                                   "damit dort keine noch rettbaren Daten mit Nullen ueberschrieben werden. "
                                   "Bitte zuerst ein Image mit ddrescue machen und dort reparieren.")
            return d
        old = self._raw(off, len(data)).ljust(len(data), b"\0")
        if self.align > 1:
            al = self.align
            a = off - off % al
            e = -(-(off + len(data)) // al) * al
            block = neighbor(a, off - a) + old + neighbor(off + len(data), e - off - len(data))
        if self.undo is not None:
            self.undo.record(off, old, bytes(data))
        if self.align > 1:
            buf = bytearray(block.ljust(e - a, b"\0"))
            buf[off - a: off - a + len(data)] = data
            off, data = a, bytes(buf)
        if not getattr(self, "writable", False):
            raise RuntimeError("Interner Schutz: Quelle ist nur zum Lesen geoeffnet - es wurde nichts geschrieben.")
        try:
            self.f.seek(off)
            mv = memoryview(data)
            while mv:
                n = self.f.write(mv)
                if not n:
                    raise OSError("Schreiben auf das Ziel nicht moeglich (0 Byte geschrieben).")
                mv = mv[n:]
            self.f.flush()
            os.fsync(self.f.fileno())
        except PermissionError:
            raise RuntimeError("Schreiben verweigert. Unter Windows ist eine Festplatte gesperrt, solange "
                               "ein Volume darauf eingebunden ist: in 'diskpart' mit 'select disk N' und "
                               "'offline disk' offline nehmen - oder auf einem Image arbeiten.")


# --------------------------------------------------------------------------
# Partitionen finden
# --------------------------------------------------------------------------

class Partition:
    def __init__(self, off, size, desc):
        self.off = off
        self.size = size
        self.desc = desc
        self.state = ""
        self.fs = None          # erkanntes fremdes Dateisystem (kein NTFS)
        self.lost = False       # nicht in der Partitionstabelle (verloren/geloescht)
        self.sysname = None     # Systempartition ohne Benutzerdaten
        self.gptname = ""
        self.label = ""

    def __str__(self):
        lab = f" '{self.label}'" if self.label else ""
        return f"Start {self.off:>14} Byte  Groesse {human(self.size):>10}  {self.desc}{lab}  [{self.state}]"


BASIC_DATA_GUID = bytes.fromhex("a2a0d0ebe5b9334487c068b6b72699c7")
import uuid as _uuid
GPT_SYSTEM = {   # Partitionen ohne Benutzerdaten
    _uuid.UUID("e3c9e316-0b5c-4db8-817d-f92df00215ae").bytes_le: "Microsoft-reserviert (enthaelt keine Dateien)",
    _uuid.UUID("c12a7328-f81f-11d2-ba4b-00a0c93ec93b").bytes_le: "EFI-Systempartition (Startdateien)",
    _uuid.UUID("de94bba4-06d1-4d40-a16a-bfd50179d6ac").bytes_le: "Windows-Wiederherstellung",
    _uuid.UUID("5808c8aa-7e8f-42e0-85d2-e1e90434cfb3").bytes_le: "Windows LDM-Metadaten",
}
GPT_KIND = {     # weitere bekannte Typen nur zur Anzeige (enthalten Daten)
    _uuid.UUID("af9b60a0-1431-4f62-bc68-3311714a69ad").bytes_le:
        "Dynamischer Datentraeger (LDM) - Daten; Volumes ueber mehrere Bereiche kann dieses Tool nicht zusammensetzen",
    _uuid.UUID("0fc63daf-8483-4772-8e79-3d69d8477de4").bytes_le: "Linux-Daten",
    _uuid.UUID("48465300-0000-11aa-aa11-00306543ecac").bytes_le: "Mac HFS+",
    _uuid.UUID("7c3457ef-0000-11aa-aa11-00306543ecac").bytes_le: "Mac APFS",
    _uuid.UUID("e75caf8f-f680-4cee-afa3-b001e56efc2d").bytes_le: "Windows-Speicherplaetze",
}
MBR_SYSTEM = {0x27: "Windows-Wiederherstellung", 0xEF: "EFI-Systempartition (Startdateien)",
              0x82: "Linux-Swap", 0x83: None}


def parse_boot(b):
    """NTFS-Bootsektor pruefen und auswerten. None wenn ungueltig."""
    if len(b) < 512 or b[3:11] != b"NTFS    ":
        return None
    bps = u16(b, 0x0B)
    spc = b[0x0D]
    if bps not in (512, 1024, 2048, 4096):
        return None
    if spc > 0x80:
        spc = 1 << (256 - spc)
    if spc == 0 or spc & (spc - 1):
        return None
    cs = bps * spc
    total = u64(b, 0x28)
    mft = u64(b, 0x30)
    mirr = u64(b, 0x38)
    cpr = s8(b[0x40])
    rec = cs * cpr if cpr > 0 else (1 << -cpr if cpr < 0 else 0)
    cpi = s8(b[0x44])
    idx = cs * cpi if cpi > 0 else (1 << -cpi if cpi < 0 else 0)
    if total == 0 or rec not in (512, 1024, 2048, 4096):
        return None
    clusters = total // spc
    if mft >= clusters or mirr >= clusters:
        return None
    return {"bps": bps, "spc": spc, "cs": cs, "total_sectors": total,
            "clusters": clusters, "mft_lcn": mft, "mirr_lcn": mirr,
            "rec_size": rec, "idx_size": idx or 4096,
            "serial": u64(b, 0x48), "sig_ok": b[510:512] == b"\x55\xaa", "hidden": u32(b, 0x1C)}


def detect_fs(img, off):
    """Erkennt gaengige Dateisysteme an einer Position. 'NTFS', anderer Name oder None."""
    b = img.read(off, 4096)
    if parse_boot(b):
        return "NTFS"
    if b[3:11] == b"-FVE-FS-":
        return "BitLocker (verschluesselt)"
    if b[3:11] == b"EXFAT   " or any(exfat_region_ok(img, off + 12 * s2) == s2 for s2 in (512, 4096)):
        return "exFAT"
    if b[3:11] == b"ReFS\0\0\0\0":
        return "ReFS"
    if b[0x52:0x5A] == b"FAT32   ":
        return "FAT32"
    if b[3:11] in (b"", bytes(8)) or b[510:512] != b"\x55\xaa":
        b6 = img.read(off + 6 * 512, 512)          # FAT32-Backup-Bootsektor (Sektor 6)
        if b6[0x52:0x5A] == b"FAT32   " and b6[510:512] == b"\x55\xaa":
            return "FAT32"
    if b[0x36:0x3B] in (b"FAT12", b"FAT16") or b[0x36:0x3E] == b"FAT     ":
        return "FAT12/16"
    if b[:4] == b"XFSB":
        return "XFS"
    if b[:6] == b"LUKS\xba\xbe":
        return "LUKS (verschluesselt)"
    if len(b) >= 1024 + 0x3A and u16(b, 1024 + 0x38) == 0xEF53:
        return "ext2/3/4"
    if b[1024:2048] == bytes(1024) or u16(b, 1024 + 0x38) != 0xEF53:
        if not b[3:11].strip(b"\0 ") and ext_find_backup_sb(img, off):
            return "ext2/3/4"
    if b[1024:1026] in (b"H+", b"HX"):
        return "HFS+ (Mac)"
    if b[32:36] == b"NXSB":
        return "APFS (Mac)"
    if img.read(off + 0x10040, 8) == b"_BHRfS_M":
        return "Btrfs"
    if img.read(off + 0x8001, 5) == b"CD001":
        return "ISO 9660 (CD/DVD-Image)"
    return None


FS_ADVICE = {
    "exFAT": "Fuer exFAT: TestDisk/PhotoRec oder unter Windows chkdsk.",
    "FAT32": "Fuer FAT32: TestDisk (kann FAT reparieren) oder PhotoRec.",
    "FAT12/16": "Fuer FAT: TestDisk oder PhotoRec.",
    "BitLocker (verschluesselt)": "BitLocker muss zuerst mit dem Schluessel entsperrt werden (z. B. dislocker unter Linux).",
    "ext2/3/4": "Fuer ext: e2fsck (an einer Kopie!) oder TestDisk/PhotoRec.",
}


def mbr_sector_size(img):
    """512 oder 4096: in welcher Sektorgroesse die Partitionstabelle zaehlt."""
    b0 = img.read(0, 512)
    if img.read(4096, 8) == b"EFI PART" and img.read(512, 8) != b"EFI PART":
        return 4096
    if b0[510:512] != b"\x55\xaa":
        return 512
    hits = {512: 0, 4096: 0}
    for i in range(4):
        e = b0[446 + 16 * i: 462 + 16 * i]
        if e[4] and e[4] != 0xEE and u32(e, 8):
            for sz in hits:
                if detect_fs(img, u32(e, 8) * sz):
                    hits[sz] += 1
    return 4096 if hits[4096] > hits[512] else 512


def mft_ok(img, p):
    """True, wenn Datensatz 0 der MFT dieser Partition lesbar ist und wirklich auf sich selbst zeigt."""
    if "ueber die Dateitabelle" in (p.desc or "") + (p.state or ""):
        return True
    bt = parse_boot(img.read(p.off, 512))
    if not bt:
        bt = parse_boot(img.read(p.off + p.size - 512, 512))
    if not bt:
        return False
    try:
        prm = params_from_rec0(img, p.off + bt["mft_lcn"] * bt["cs"])
    except Exception:
        prm = None
    return bool(prm) and prm.get("start") == p.off


def mark_stale(img, parts):
    """Veraltet nur, wenn eindeutig: eigene MFT kaputt, umgebende Partition mit lesbarer MFT.
    Sind beide lesbar, wird nichts markiert (keine Verwechslung)."""
    ok = {}
    for p in parts:
        if "NTFS" in p.state and "kein NTFS" not in p.state:
            ok[id(p)] = mft_ok(img, p)
    for p in parts:
        if not p.lost or "veraltet" in p.state or id(p) not in ok:
            continue
        outer = [q for q in parts if q is not p and id(q) in ok and q.off <= p.off < q.off + q.size
                 and q.off != p.off]
        if not ok[id(p)] and any(ok[id(q)] for q in outer):
            p.desc = "alte Reste innerhalb einer anderen Partition"
            p.state += " - vermutlich veraltet"
        elif outer:
            p.state += " - ueberlappt mit einer anderen Partition, beide Dateitabellen lesbar"


def find_partitions(img, log):
    parts = []
    b0 = img.read(0, 512)
    bt0 = parse_boot(b0)
    if bt0:
        # Groesse aus dem Bootsektor - dahinter koennen weitere Partitionen liegen
        sz0 = min(img.size, (bt0["total_sectors"] + 1) * bt0["bps"])
        parts.append(Partition(0, sz0, "NTFS direkt am Anfang (Partitions-Image)" if sz0 >= img.size - (1 << 20)
                               else "NTFS direkt am Anfang der Quelle"))

    # MBR-Eintraege zaehlen in Sektoren der Platte - bei manchen USB-Gehaeusen/4Kn-Platten 4096 Byte.
    msec = mbr_sector_size(img)
    if msec == 4096:
        log("  Hinweis: Die Partitionstabelle zaehlt in 4096-Byte-Sektoren (USB-Gehaeuse oder 4K-Platte).")

    def add(lba, cnt, desc, sector=None):
        sector = sector or msec
        if cnt == 0:
            return
        off, size = lba * sector, cnt * sector
        if off >= img.size:
            return
        if any(p.off == off for p in parts):
            return
        parts.append(Partition(off, min(size, img.size - off), desc))

    fs_at0 = bt0 is not None or detect_fs(img, 0) in ("FAT32", "FAT12/16", "exFAT")
    gpt = False
    if b0[510:512] == b"\x55\xaa" and not fs_at0:
        for i in range(4):
            e = b0[446 + 16 * i: 462 + 16 * i]
            typ, lba, cnt = e[4], u32(e, 8), u32(e, 12)
            if typ == 0xEE:
                gpt = True
            elif typ in (0x05, 0x0F, 0x85):
                ext_base = lba
                cur = lba
                seen = set()
                for n in range(128):
                    if cur in seen:
                        break
                    seen.add(cur)
                    ebr = img.read(cur * msec, 512)
                    if ebr[510:512] != b"\x55\xaa":
                        break
                    e1, e2 = ebr[446:462], ebr[462:478]
                    l_start, l_cnt = cur + u32(e1, 8), u32(e1, 12)
                    if e1[4] and l_cnt and (not cnt or l_start + l_cnt <= ext_base + cnt):
                        add(l_start, l_cnt, f"logische Partition (Typ 0x{e1[4]:02X})")
                    if e2[4] and u32(e2, 8):
                        cur = ext_base + u32(e2, 8)
                    else:
                        break
            elif typ:
                tname = {0x07: "NTFS/exFAT", 0x17: "NTFS versteckt", 0x0B: "FAT32", 0x0C: "FAT32",
                         0x0E: "FAT16", 0x27: "Wiederherstellung", 0x83: "Linux", 0x82: "Linux-Swap",
                         0xEF: "EFI", 0x42: "dynamischer Datentraeger (LDM)", 0xAF: "Mac HFS+"}.get(typ, "")
                add(lba, cnt, f"MBR-Partition {i + 1} (Typ 0x{typ:02X}{' ' + tname if tname else ''})")
                q = next((x for x in parts if x.off == lba * msec), None)
                if q is not None:
                    q.sysname = MBR_SYSTEM.get(typ)
    # GPT immer versuchen (auch wenn der MBR neu angelegt wurde und keinen 0xEE-Eintrag mehr hat),
    # aber nur mit gueltiger Pruefsumme (Kopf und Eintraege)
    if not fs_at0:
        for sector in (512, 4096):
            g = gpt_read(img, 1, sector)
            if not g:
                continue
            for i in range(g["n"]):
                e = g["ents"][i * g["esz"]:(i + 1) * g["esz"]]
                if e[:16] == bytes(16):
                    continue
                first, last = u64(e, 0x20), u64(e, 0x28)
                if last < first:
                    continue
                name = e[0x38:0x38 + 72].decode("utf-16-le", "replace").rstrip("\x00")
                sysname = GPT_SYSTEM.get(bytes(e[:16]))
                kind = "Basisdaten" if e[:16] == BASIC_DATA_GUID else (
                    sysname.split(" (")[0] if sysname else GPT_KIND.get(bytes(e[:16]), "anderer Typ"))
                add(first, last - first + 1, f"GPT-Partition {i + 1} {kind}" + (f" '{name}'" if name else ""), sector)
                q = next((x for x in parts if x.off == first * sector), None)
                if q is not None:
                    q.sysname = sysname
                    q.gptname = name if name and name not in ("Basic data partition", "Microsoft reserved partition",
                                                             "EFI system partition") else ""
            break

    # Vordere GPT fehlt/ueberschrieben: Sicherungs-GPT am Plattenende lesen (CRC-geprueft)
    if not any("GPT" in p.desc for p in parts):
        for sector in (512, 4096):
            if img.size < 64 * sector:
                continue
            g = gpt_read(img, img.size // sector - 1, sector)
            if not g:
                continue
            log("  Hinweis: Vordere GPT fehlt - Partitionen aus der Sicherungs-GPT am Plattenende gelesen.")
            for i in range(g["n"]):
                e = g["ents"][i * g["esz"]:(i + 1) * g["esz"]]
                if e[:16] == bytes(16):
                    continue
                first, last = u64(e, 0x20), u64(e, 0x28)
                if last < first:
                    continue
                name = e[0x38:0x38 + 72].decode("utf-16-le", "replace").rstrip("\x00")
                sysname = GPT_SYSTEM.get(bytes(e[:16]))
                kind = "Basisdaten" if e[:16] == BASIC_DATA_GUID else (
                    sysname.split(" (")[0] if sysname else GPT_KIND.get(bytes(e[:16]), "anderer Typ"))
                add(first, last - first + 1, f"GPT-Partition {i + 1} {kind} (aus Sicherungs-GPT)"
                    + (f" '{name}'" if name else ""), sector)
                q = next((x for x in parts if x.off == first * sector), None)
                if q is not None:
                    q.sysname = sysname
            break

    if not parts:
        fs0 = detect_fs(img, 0)
        if fs0 and fs0 != "NTFS":       # Medium ohne Partitionstabelle (z. B. USB-Stick)
            p = Partition(0, img.size, "ganzes Medium ohne Partitionstabelle")
            p.fs, p.state = fs0, f"{fs0} - kein NTFS"
            return [p]

    for p in parts:
        prim = parse_boot(img.read(p.off, 512))
        back = None
        for bps in (512, 4096):
            if p.size >= bps:
                back = back or parse_boot(img.read(p.off + p.size - bps, 512))
        if prim:
            p.state = "NTFS, Bootsektor ok"
        elif back:
            p.state = "NTFS, nur Backup-Bootsektor ok"
        else:
            fs = detect_fs(img, p.off)
            if p.sysname:
                p.fs, p.state = p.sysname, p.sysname
            elif fs and fs != "NTFS":
                p.fs, p.state = fs, f"{fs} - kein NTFS"
            else:
                p.state = "kein NTFS-Bootsektor - Schaden? (Tiefensuche moeglich)"
    return parts


def foreign_only(parts):
    """True, wenn nur fremde Dateisysteme (kein NTFS) gefunden wurden."""
    return bool(parts) and all(p.fs for p in parts)


def foreign_text(parts):
    names = sorted({p.fs for p in parts if p.fs and not p.sysname}) or sorted({p.fs for p in parts if p.fs})
    txt = ("Auf diesem Medium wurde " + " und ".join(names) + " gefunden - kein NTFS.\n\n"
           "Dieses Tool ist fuer NTFS (Windows-Festplatten). ")
    adv = [FS_ADVICE[n] for n in names if n in FS_ADVICE]
    if adv:
        txt += "\n" + "\n".join(adv)
    return txt


def ntfs_label(img, off, bt):
    """Volume-Name aus $Volume (MFT-Eintrag 3) - hilft beim Wiedererkennen."""
    try:
        r = parse_record(img.read(off + bt["mft_lcn"] * bt["cs"] + 3 * bt["rec_size"], bt["rec_size"]))
        if r:
            e = Entry(3)
            e.add_attrs(r["attrs"])
            return (e.label or "").strip()
    except Exception:
        pass
    return ""


CLUSTER_SIZES = (512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152)


def _cs_from_attr(r, atype):
    """Clustergroesse exakt aus belegter Groesse / Anzahl Cluster eines nichtresidenten Attributs."""
    for a in r["attrs"]:
        if a.type == atype and not a.resident and a.svcn == 0 and a.alloc and a.evcn is not None:
            n = a.evcn + 1
            if n and a.alloc % n == 0:
                cs = a.alloc // n
                if cs in CLUSTER_SIZES:
                    return cs
    return None


def exact_cluster_size(img, off, rec_size, r0):
    """Clustergroesse eindeutig bestimmen: zuerst ueber $Boot (Eintrag 7, immer ein Stueck ab Cluster 0),
    dann ueber $MFT selbst. None, wenn nicht eindeutig."""
    r7 = parse_record(img.read(off + 7 * rec_size, rec_size))
    if r7 and r7.get("recno") in (7, None):
        cs = _cs_from_attr(r7, 0x80)
        if cs:
            return cs
    if not any(a.type == 0x20 for a in r0["attrs"]):     # ohne Attributliste deckt das erste Stueck alles ab
        return _cs_from_attr(r0, 0x80)
    return None


def params_from_rec0(img, off, raw=None, prefer_start=None, part_size=None):
    """Aus einem gefundenen $MFT-Eintrag (Eintrag 0, Original ODER Spiegel) die Volume-Parameter
    ableiten - ganz ohne Bootsektor. Rueckgabe: dict mit start, cs, mft_lcn, mirr_lcn, rec_size,
    clusters, total_sectors - oder None, wenn es sich nicht eindeutig bestaetigen laesst."""
    raw = raw if raw is not None else img.read(off, 1024)
    if raw[:4] != b"FILE" or raw[0x2C:0x30] != bytes(4):
        return None
    r = parse_record(raw)
    if not r or r["recno"] != 0:
        return None
    e0 = Entry(0)
    e0.add_attrs(r["attrs"])
    nm = e0.best_name()
    st = e0.streams.get("")
    if not (nm and nm[2] == "$MFT" and st and not st.resident and st.runs()):
        return None
    mft_lcn = st.runs()[0][2]
    rec_size = u32(r["buf"], 0x1C) or 1024
    if rec_size not in (1024, 4096):
        rec_size = 1024
    r1 = parse_record(img.read(off + rec_size, rec_size))
    mirr_lcn = None
    if r1:
        e1 = Entry(1)
        e1.add_attrs(r1["attrs"])
        s1 = e1.streams.get("")
        if s1 and not s1.resident and s1.runs():
            mirr_lcn = s1.runs()[0][2]
    exact = exact_cluster_size(img, off, rec_size, r)
    if not mft_lcn or (not mirr_lcn and not exact):
        return None          # ohne Spiegel UND ohne eindeutige Clustergroesse nicht sicher bestimmbar
    cands = []
    for cs in ((exact,) if exact else CLUSTER_SIZES):
        for L in ((mft_lcn, mirr_lcn) if mirr_lcn else (mft_lcn,)):
            start = off - L * cs
            if start < 0 or start % 512:
                continue
            mft_off = start + mft_lcn * cs
            hits = sum(img.read(mft_off + k * rec_size, 4) == b"FILE" for k in range(1, 16))
            if hits < 8:
                continue
            # Spiegel als Bestaetigung nur noetig, wenn die Clustergroesse geraten ist - ein zerstoerter
            # $MFTMirr darf eine Partition mit intakter Dateitabelle nicht unsichtbar machen
            if not exact and img.read(start + mirr_lcn * cs + rec_size, 4) != b"FILE":
                continue
            cands.append((start != prefer_start, cs, start))
    if not cands:
        return None
    _, cs, start = min(cands)
    clusters = 0
    r6 = parse_record(img.read(start + mft_lcn * cs + 6 * rec_size, rec_size))
    if r6:
        e6 = Entry(6)
        e6.add_attrs(r6["attrs"])
        s6 = e6.streams.get("")
        if s6:
            clusters = s6.size * 8
    max_cl = (img.size - start - 512) // cs
    if part_size and start == prefer_start:
        max_cl = min(max_cl, (part_size - 512) // cs)
    clusters = min(clusters, max_cl) if clusters else max_cl
    spc = cs // 512
    total = clusters * spc
    if part_size and start == prefer_start and part_size // 512 - 1 >= total:
        total = part_size // 512 - 1
    return {"start": start, "cs": cs, "spc": spc, "mft_lcn": mft_lcn, "mirr_lcn": mirr_lcn or mft_lcn,
            "mirr_unknown": not mirr_lcn,
            "rec_size": rec_size, "clusters": clusters, "total_sectors": total}


MFT_TYPICAL_LCN = (786432, 4, 16, 2, 32, 524288, 262144, 1048576, 8, 3, 6)


def probe_mft_at(img, start, log=None):
    """Prueft die typischen Stellen der Dateitabelle relativ zu einem moeglichen Partitionsanfang."""
    for cs in (4096,) + tuple(c for c in CLUSTER_SIZES if c != 4096):
        if log:
            log.check()
        for lcn in MFT_TYPICAL_LCN:
            off = start + lcn * cs
            if off + 1024 > img.size:
                continue
            raw = img.read(off, 1024)
            if raw[:4] == b"FILE" and raw[0x2C:0x30] == bytes(4):
                prm = params_from_rec0(img, off, raw, prefer_start=start)
                if prm:
                    return prm
    return None


def scan_all_mft(img, log):
    """Liest die GANZE Platte und sammelt ALLE Dateitabellen (MFT-Eintrag 0) -> Liste von Partitionen."""
    found = {}
    pos = 0
    while pos < img.size:
        data = img.read(pos, min(CHUNK, img.size - pos) + 1024)
        i = data.find(b"FILE")
        while i != -1 and i < CHUNK:
            if (pos + i) % 512 == 0 and data[i + 0x2C:i + 0x30] == bytes(4) and u16(data, i + 4) >= 0x30:
                prm = params_from_rec0(img, pos + i)
                if prm and prm["start"] not in found:
                    found[prm["start"]] = prm
                    log(f"  Dateitabelle gefunden: Partition ab Sektor {prm['start'] // 512}, "
                        f"{human((prm['total_sectors'] + 1) * 512)}")
            i = data.find(b"FILE", i + 1)
        pos += CHUNK
        log.rate("allmft", f"Suche Dateitabellen auf der ganzen Platte ({len(found)} gefunden) ...", pos, img.size)
    log.end_progress()
    return [mft_partition(img, prm, "ueber die Dateitabelle gefunden") for _, prm in sorted(found.items())]


def mft_partition(img, prm, how):
    """Partition-Objekt fuer eine ueber ihre Dateitabelle gefundene Partition."""
    size = (prm["total_sectors"] + 1) * 512
    p = Partition(prm["start"], min(size, img.size - prm["start"]), "VERLOREN - nicht in der Partitionstabelle")
    p.lost = True
    p.state = f"NTFS, Bootsektor fehlt - {how}"
    bt = {"cs": prm["cs"], "mft_lcn": prm["mft_lcn"], "rec_size": prm["rec_size"]}
    p.label = ntfs_label(img, prm["start"], bt)
    return p


def _start_confirmed(img, start, bt):
    """True, wenn die MFT an der aus dem Bootsektor berechneten Stelle auf genau diesen Start zeigt."""
    try:
        prm = params_from_rec0(img, start + bt["mft_lcn"] * bt["cs"])
    except Exception:
        return False
    return bool(prm) and prm["start"] == start


def _other_size(img, off, fsn):
    """Groesse eines FAT-/ext-Dateisystems aus seinen eigenen Kopfdaten (0 = unbekannt)."""
    try:
        if fsn and fsn.startswith("FAT"):
            b = img.read(off, 512)
            if _fat_boot_ok(b):
                return (u16(b, 19) or u32(b, 32)) * u16(b, 11)
        elif fsn == "ext2/3/4":
            sb = img.read(off + 1024, 1024)
            if ext_sb_ok(sb):
                hi = (u32(sb, 0x150) << 32) if u32(sb, 0x60) & 0x80 else 0
                return (u32(sb, 4) | hi) * (1024 << u32(sb, 0x18))
    except (struct.error, IndexError):
        pass
    return 0


def _verified_range(img, p):
    """(start, ende) wenn die Partition zweifelsfrei intakt an ihrem Platz liegt - dann muss die gruendliche
    Suche ihr Inneres nicht lesen. NTFS: Bootsektor + passender Backup-Bootsektor + Dateitabelle zeigt auf
    genau diesen Anfang. FAT/ext: gueltige Kopfdaten am Anfang."""
    if p.off % 512 or p.lost:
        return None
    if p.fs:
        if not other_rescuer(p.fs) or p.fs == "exFAT":
            return None
        size = min(_other_size(img, p.off, p.fs), p.size)
        return (p.off, p.off + size - size % 512) if size >= 1 << 20 else None
    bt = parse_boot(img.read(p.off, 512))
    if not bt:
        return None
    size = bt["total_sectors"] * bt["bps"]
    if p.off + size + bt["bps"] > img.size:
        return None
    back = parse_boot(img.read(p.off + size, 512))
    if not back or (back["total_sectors"], back["mft_lcn"], back["cs"], back["serial"]) != \
            (bt["total_sectors"], bt["mft_lcn"], bt["cs"], bt["serial"]):
        return None
    if not _start_confirmed(img, p.off, bt):
        return None
    return (p.off, p.off + size + bt["bps"])


def seq_boot_scan(img, log, found, other_fs, mft_found=None, skip=(), mft_runs=None, indx=None):
    """Liest die Quelle EINMAL sequenziell und findet dabei jeden NTFS-Bootsektor (auch Backups) an jeder
    512-Grenze, jede Dateitabelle (MFT-Eintrag 0), zusammenhaengende MFT-Bereiche sowie FAT-, exFAT-,
    ext-, BitLocker- und ReFS-Anfaenge - alles in einem Durchgang. skip: bestaetigte Bereiche (start, ende),
    die nicht gelesen werden."""
    CH = 8 << 20
    hits = []
    fat_hits, ext_hits = {}, set()
    skip = sorted(skip)
    skip_starts = [a for a, _ in skip]
    pos = 0
    while pos < img.size:
        log.check()
        n = min(CH, img.size - pos)
        if skip:
            k = bisect.bisect_right(skip_starts, pos) - 1
            if k >= 0 and skip[k][1] > pos:
                pos = skip[k][1]
                continue
            if k + 1 < len(skip) and skip[k + 1][0] < pos + n:
                n = skip[k + 1][0] - pos
        b = img.read(pos, n)
        i = b.find(b"NTFS    ")
        while i >= 0:
            o = i - 3
            if o >= 0 and (pos + o) % 512 == 0:
                bt = parse_boot(b[o:o + 512]) if o + 512 <= len(b) else parse_boot(img.read(pos + o, 512))
                if bt:
                    hits.append((pos + o, bt))
            i = b.find(b"NTFS    ", i + 1)
        if mft_found is not None:
            i = b.find(b"FILE")
            while i >= 0:
                if (pos + i) % 512 == 0 and i + 0x30 <= len(b) and b[i + 4:i + 6] == b"\x30\x00":
                    a = pos + i
                    if mft_runs is not None:              # zusammenhaengende MFT-Bereiche mitschreiben
                        r = mft_runs[-1] if mft_runs else None
                        if r and 0 < a - r[1] <= 65536:
                            r[1] = a
                            r[3] += 1
                        else:
                            mft_runs.append([a, a, _U32(b, i + 0x2C)[0], 1])
                    if b[i + 0x2C:i + 0x30] == b"\0\0\0\0":
                        prm = params_from_rec0(img, a)
                        if prm and prm["start"] not in mft_found:
                            mft_found[prm["start"]] = prm
                i = b.find(b"FILE", i + 1)
        if indx is not None and len(indx) < 3000000:       # Lage der Ordner-Indexbloecke (fuer MFT-Bruchstuecke)
            i = b.find(b"INDX")
            while i >= 0:
                if (pos + i) % 512 == 0:
                    indx.add(pos + i)
                i = b.find(b"INDX", i + 1)
        for sig in (b"-FVE-FS-", b"EXFAT   ", b"ReFS\0\0\0\0"):
            i = b.find(sig)
            while i >= 0:
                o = pos + i - 3
                if o > 0 and o % 512 == 0 and o not in other_fs and not any(
                        other_fs.get(o - 12 * ss) == "exFAT" for ss in (512, 4096)):    # nicht die Sicherungskopie
                    fsn = detect_fs(img, o)
                    if fsn and fsn != "NTFS" and not fsn.startswith(("FAT", "ext")):
                        other_fs[o] = fsn
                i = b.find(sig, i + 1)
        for rel, sig in ((0x52, b"FAT32   "), (0x36, b"FAT16   "), (0x36, b"FAT12   ")):
            i = b.find(sig)
            while i >= 0:
                o = i - rel
                if o >= 0 and (pos + o) % 512 == 0 and o + 512 <= len(b) and _fat_boot_ok(b[o:o + 512]):
                    fat_hits[pos + o] = (u16(b, o + 11), rel == 0x52, u16(b, o + 0x32), u32(b, o + 0x1C))
                i = b.find(sig, i + 1)
        i = b.find(b"\x53\xef")                           # ext2/3/4-Superblock (1024 Byte hinter dem Anfang)
        while i >= 0:
            o = i - 0x438
            if (pos + o) % 512 == 0 and pos + o >= 0:
                sb = b[o + 1024:o + 2048] if o >= 0 and o + 2048 <= len(b) else img.read(pos + o + 1024, 1024)
                if ext_sb_ok(sb, 0):                      # Gruppe 0 = der eigentliche Superblock, keine Kopie
                    ext_hits.add(pos + o)
            i = b.find(b"\x53\xef", i + 1)
        pos += len(b) or CH
        log.rate("pscan", f"Gruendliche Partitionssuche ({len(hits)} Bootsektoren) ...", pos, img.size)
    log.end_progress()
    for o, (bps, is32, bk, hidden) in sorted(fat_hits.items()):
        if is32 and bk and (o - bk * bps) in fat_hits:
            continue                                      # Sicherungs-Bootsektor einer gefundenen FAT32
        start = o
        if is32 and bk and o - bk * bps > 0 and hidden * bps == o - bk * bps:
            start = o - bk * bps                          # vorderer Bootsektor zerstoert, dies ist die Sicherung
        if start > 0 and start not in other_fs:
            fsn = detect_fs(img, start)
            if fsn and fsn.startswith("FAT"):
                other_fs[start] = fsn
    for o in sorted(ext_hits):
        if o > 0 and o not in other_fs and detect_fs(img, o) == "ext2/3/4":
            other_fs[o] = "ext2/3/4"
    offs = {o for o, _ in hits}
    for o, bt in hits:
        size = bt["total_sectors"] * bt["bps"]
        back_start = o - size
        if back_start >= 0 and back_start in offs:
            continue                          # Backup einer bereits gefundenen Partition
        if _start_confirmed(img, o, bt):
            found.setdefault(o, (bt, "Bootsektor"))
        elif back_start >= 0 and _start_confirmed(img, back_start, bt):
            found.setdefault(back_start, (bt, "Backup-Bootsektor"))
        elif back_start >= 0 and bt["hidden"] and bt["hidden"] * bt["bps"] == back_start \
                and bt["hidden"] * bt["bps"] != o:
            # Dateitabelle unlesbar, aber das Feld 'Hidden Sectors' (Partitionsanfang laut Formatierung)
            # passt genau zum Backup-Fall
            found.setdefault(back_start, (bt, "Backup-Bootsektor"))
        else:
            found.setdefault(o, (bt, "Bootsektor"))   # Dateitabelle unlesbar - trotzdem anzeigen


def _indx_of_dir(img, off, recno):
    """True, wenn an off ein Ordner-Indexblock steht, dessen erster Eintrag den Ordner recno als Eltern nennt."""
    b = img.read(off, 512)
    if b[:4] != b"INDX":
        return False
    e = 0x18 + u32(b, 0x18)
    if e + 24 > 510:
        return False
    if u16(b, e + 12) & 2:                 # leerer Block: Kennung stimmt, Zugehoerigkeit nicht pruefbar
        return None
    return u64(b, e + 16) & 0xFFFFFFFFFFFF == recno


def partition_from_mft_run(img, run, start_hints=(), indx=None):
    """Partition nur aus einem MFT-Bruchstueck bestimmen (beide Bootsektoren UND Eintrag 0 in MFT und Spiegel
    zerstoert). Geprueft wird an den Ordner-Indexbloecken: nur bei richtigem Partitionsanfang und richtiger
    Clustergroesse steht an dem Cluster, den ein Ordner-Eintrag nennt, ein Indexblock, dessen Eintraege genau
    diesen Ordner als Eltern nennen. Erst werden die ueblichen MFT-Lagen probiert, dann wird die Lage allein
    aus den gefundenen Indexbloecken (indx) berechnet. Rueckgabe: dict oder None."""
    st, en, nr, cnt = run
    rec_size = u32(img.read(st, 1024).ljust(1024, b"\0"), 0x1C)
    if rec_size not in (1024, 4096):
        rec_size = 1024
    mft0 = st - nr * rec_size
    data = img.read(st, min(en + rec_size - st, 8192 * rec_size))
    dirs = []                              # (erster Cluster des Ordner-Index, Eintragsnummer des Ordners)
    for i in range(0, len(data) - rec_size + 1, rec_size):
        r = parse_record(data[i:i + rec_size])
        if not r or r["broken"] or r["torn"] or not r["flags"] & 1 or r["recno"] is None or r["base_raw"]:
            continue
        for a in r["attrs"]:
            if a.type == 0xA0 and not a.resident and a.svcn == 0 and a.runs and a.runs[0][2]:
                dirs.append((a.runs[0][2], r["recno"]))
                break
        if len(dirs) >= 12:
            break
    if len(dirs) < 2:
        return None
    need = max(2, len(dirs) * 3 // 4)

    def confirmed(start, cs):
        hits = miss = 0
        for l, rn in dirs:
            v = _indx_of_dir(img, start + l * cs, rn)
            hits += v is True
            miss += v is False
            if miss > len(dirs) - need:
                return False
        return hits >= need

    def result(start, cs):
        ok0 = mft0 >= start and (mft0 - start) % cs == 0
        return {"start": start, "cs": cs, "mft_lcn": (mft0 - start) // cs if ok0 else 0, "rec_size": rec_size,
                "mft_none": not ok0, "mft_clusters": -(-(en + rec_size - mft0) // cs) if ok0 else 0}
    sizes = (4096,) + tuple(c for c in CLUSTER_SIZES if c != 4096)
    for cs in sizes:
        for start in [mft0 - lcn * cs for lcn in MFT_TYPICAL_LCN] + \
                     [h for h in start_hints if h < st]:
            if start >= 0 and start % 512 == 0 and confirmed(start, cs):
                return result(start, cs)
    if indx:
        for t in range(min(3, len(dirs) - 1)):
            l1, l2 = dirs[t][0], dirs[t + 1][0]
            for cs in sizes:
                for x in indx:
                    start = x - l1 * cs
                    if start >= 0 and start % 512 == 0 and (start + l2 * cs) in indx and confirmed(start, cs):
                        return result(start, cs)
    return None


def find_all_partitions(img, log, thorough=False, full=False):
    """Partitionen aus der Tabelle UND verlorene Partitionen (nicht in der Tabelle).
    thorough: liest alle Bereiche, die nicht zu einer zweifelsfrei intakten Partition gehoeren.
    full: liest wirklich jeden Sektor (findet auch alte Reste INNERHALB intakter Partitionen)."""
    media_report(img, log)
    if not hasattr(img, "members"):
        sb = md_superblock(img)
        if sb and sb["level"] != 1:
            log(f"  HINWEIS: Diese Quelle ist EIN Mitglied eines Linux-RAID (Level {sb['level']}, {sb['n']} Platten). "
                "Allein ist sie nicht lesbar - alle Mitglieder zusammen angeben:  raid:auto:PLATTE1,PLATTE2,...")
        elif sb:
            log("  Hinweis: Mitglied eines Linux-RAID 1 (Spiegel) - allein lesbar; Partitionen koennen versetzt liegen "
                "(dann 'Gruendlich suchen' oder raid:auto:PLATTE1,PLATTE2).")
    parts = find_partitions(img, log)
    sect = img.size // 512
    known = [(p.off, p.off + p.size) for p in parts if p.off > 0 or p.fs]
    cands = set()
    # 1) uebliche Startpositionen (erste 4 GB jede MB-Grenze) wie bisher
    cands.update([63, 2048, 4096, 34, 40, 128, 256])
    cands.update(range(2048, min(sect, 8 * 1024 * 1024), 2048))
    # 2) Anfang jeder freien Luecke zwischen den bekannten Partitionen
    edges = sorted(known)
    gaps = []
    pos = 34 * 512
    for a, b in edges:
        if a - pos >= 1024 * 1024:
            gaps.append((pos, a))
        pos = max(pos, b)
    if img.size - 33 * 512 - pos >= 1024 * 1024:
        gaps.append((pos, img.size - 33 * 512))
    for a, b in gaps:
        la = a // 512
        cands.update([la, -(-la // 2048) * 2048, -(-la // 63) * 63, la + 63, la + 2048])
        # Anfang jeder Luecke (16 MB) am Stueck lesen: findet Bootsektoren an JEDER Sektorgrenze
        blk = img.read(a - a % 512, min(16 << 20, b - a + 512))
        i = blk.find(b"NTFS    ")
        while i >= 0:
            if (i - 3) % 512 == 0 and i >= 3:
                cands.add((a - a % 512 + i - 3) // 512)
            i = blk.find(b"NTFS    ", i + 1)
    found = {}
    other_fs = {}
    # 3) gruendlich: die GANZE Platte am Stueck lesen und JEDEN Sektor pruefen (jede Ausrichtung:
    #    MB-, Zylinder- (XP), 4K-Grenzen; Bootsektor und Backup-Bootsektor)
    mft_found = {}
    mft_runs = []
    indx = None
    verified = []
    if thorough:
        if not full:
            verified = [v for v in (_verified_range(img, p) for p in parts) if v]
            if verified:
                log(f"  {len(verified)} Partition(en) sind zweifelsfrei intakt ({human(sum(e - a for a, e in verified))}) - "
                    "ihr Inneres wird nicht noch einmal gelesen; durchsucht wird der gesamte Rest der Platte. "
                    "(Alte Reste INNERHALB dieser Partitionen findet nur die Suche ueber jeden Sektor: --jeden-sektor)")
        indx = set()
        seq_boot_scan(img, log, found, other_fs, mft_found, verified, mft_runs, indx)
        cands = set(c for c in cands if c < 2048 * 4)   # Rest ist durch den Scan abgedeckt
    cl = sorted(c for c in cands if 0 < c < sect)
    for k, lba in enumerate(cl):
        if k % 8 == 0:
            log.check()
            if not thorough:
                log.progress(f"Suche Partitionen (auch verlorene): Position {k} / {len(cl)}")
            if thorough:
                log.progress("Pruefe uebliche Startpositionen ...")
        raw0 = img.read(lba * 512, 512)
        bt = parse_boot(raw0)
        if not bt and thorough and lba % 2048 == 0 and raw0[3:11] in (b"-FVE-FS-", b"EXFAT   ", b"ReFS\0\0\0\0"):
            other_fs.setdefault(lba * 512, detect_fs(img, lba * 512))
        if bt:
            if lba % 2048 == 2047:          # Backup am Ende -> Partitionsanfang ausrechnen
                start = lba * 512 - bt["total_sectors"] * bt["bps"]
                if start > 0 and start not in found:
                    found[start] = (bt, "Backup-Bootsektor")
            else:
                found[lba * 512] = (bt, "Bootsektor")
    # 3b) direkt HINTER jeder gefundenen Partition weitersuchen (die naechste verlorene beginnt oft dort)
    todo = sorted(found)
    checked = set()
    for _ in range(256):
        if not todo:
            break
        st = todo.pop(0)
        if st in checked:
            continue
        checked.add(st)
        bt = found[st][0]
        end = st + (bt["total_sectors"] + 1) * bt["bps"]
        if end >= img.size:
            continue
        log.check()
        blk = img.read(end - end % 512, min(16 << 20, img.size - end))
        i = blk.find(b"NTFS    ")
        while i >= 0:
            o = end - end % 512 + i - 3
            if (i - 3) % 512 == 0 and o not in found:
                b2 = parse_boot(blk[i - 3:i + 509]) if i + 509 <= len(blk) else None
                if b2 and (o - b2["total_sectors"] * b2["bps"]) not in found:   # kein Backup einer bekannten
                    found[o] = (b2, "Bootsektor")
                    todo.append(o)
            i = blk.find(b"NTFS    ", i + 1)
    # 4) Backup-Bootsektoren am Ende von Luecken und der Platte (Bootsektor vorne kaputt)
    ends = [b for a, b in gaps] + [img.size]
    for e in ends:
        log.check()
        log.progress(f"Suche Backup-Bootsektoren verlorener Partitionen bei {human(e)}")
        a4 = max(0, e - (4 << 20))
        a4 -= a4 % 512
        blk = img.read(a4, e - a4)              # die letzten 4 MB in EINEM Zugriff statt 8192 Einzelzugriffen
        i = blk.rfind(b"NTFS    ")
        while i >= 3:                           # von hinten: der letzte gueltige Bootsektor vor dem Ende zaehlt
            if (i - 3) % 512 == 0 and i + 509 <= len(blk):
                bt = parse_boot(blk[i - 3:i + 509])
                if bt:
                    start = a4 + i - 3 - bt["total_sectors"] * bt["bps"]
                    if start > 0 and start not in found:
                        found[start] = (bt, "Backup-Bootsektor")
                    break
            i = blk.rfind(b"NTFS    ", 0, i)
    log.end_progress()
    for off, (bt, how) in sorted(found.items()):
        if any(p.off == off for p in parts):
            continue
        size = (bt["total_sectors"] + 1) * bt["bps"]
        p = Partition(off, min(size, img.size - off), "VERLOREN - nicht in der Partitionstabelle")
        p.lost = True
        if how == "Backup-Bootsektor":
            p.state = "NTFS, nur Backup-Bootsektor ok"
        else:
            p.state = "NTFS, Bootsektor ok"
        p.label = ntfs_label(img, off, bt)
        parts.append(p)
    cover_end = 0
    for off, fsn in sorted(other_fs.items()):
        if fsn and not any(p.off == off for p in parts):
            if not full and (off < cover_end or any(
                    p.off < off < p.off + p.size and not p.lost and (p.fs or p.state.startswith("NTFS, Bootsektor ok"))
                    for p in parts)):
                continue          # Kopie/Rest innerhalb einer anderen Partition (z. B. Image-Datei, Journal)
            fsize = _other_size(img, off, fsn)
            q = Partition(off, min(fsize, img.size - off) if fsize else img.size - off,
                          "VERLOREN - nicht in der Partitionstabelle")
            q.lost, q.fs, q.state = True, fsn, f"{fsn} - kein NTFS"
            parts.append(q)
            cover_end = max(cover_end, q.off + q.size)
    for st0, prm in sorted(mft_found.items()):        # aus dem gemeinsamen Durchgang der gruendlichen Suche
        if not any(q.off == st0 and "kein NTFS" not in q.state for q in parts):
            old = next((x for x in parts if x.off == st0), None)
            q = mft_partition(img, prm, "ueber die Dateitabelle gefunden")
            if old is not None:
                old.state, old.label, old.fs = q.state, q.label, None
            else:
                parts.append(q)
    # MFT-Bereiche, die zu keiner gefundenen NTFS-Partition gehoeren: Bootsektoren UND MFT-Anfang zerstoert
    hints = [p.off for p in parts if "kein NTFS-Bootsektor" in p.state]
    for run in mft_runs:
        if run[3] < 16:
            continue
        if any(p.off <= run[0] < p.off + p.size and "NTFS" in p.state and "kein NTFS" not in p.state for p in parts):
            continue
        log.check()
        prm = partition_from_mft_run(img, run, hints, indx)
        if not prm:
            log(f"  Hinweis: MFT-Bruchstueck bei Byte {run[0]} ({run[3]} Eintraege) gehoert zu keiner gefundenen "
                "Partition und laesst sich nicht sicher zuordnen (siehe 'rohanalyse').")
            continue
        if any(p.off == prm["start"] and "NTFS" in p.state and "kein NTFS" not in p.state for p in parts):
            continue
        nxt = min((p.off for p in parts if p.off > run[0] and not p.lost), default=img.size)
        old = next((x for x in parts if x.off == prm["start"]), None)
        q = old or Partition(prm["start"], nxt - prm["start"], "VERLOREN - nicht in der Partitionstabelle")
        q.lost = old is None
        q.fs, q.hint = None, prm
        q.state = "NTFS, Bootsektor fehlt - ueber die Dateitabelle gefunden (MFT-Anfang zerstoert, Lage berechnet)"
        q.label = ntfs_label(img, prm["start"], prm)
        if old is None:
            parts.append(q)
    # Partitionen ohne Bootsektor ueber ihre Dateitabelle finden (typische Lage relativ zum Anfang)
    starts = {2048 * 512, 63 * 512}
    starts.update(a for a, b in gaps)
    starts.update(-(-a // (1024 * 1024)) * 1024 * 1024 for a, b in gaps)
    starts.update(p.off for p in parts if p.off > 0 and "kein NTFS" in p.state)
    for k, st0 in enumerate(sorted(starts)):
        log.progress(f"Suche Partitionen ueber ihre Dateitabelle: {k + 1} / {len(starts)}")
        if any(p.off == st0 and "NTFS" in p.state and "kein NTFS" not in p.state for p in parts):
            continue
        prm = probe_mft_at(img, st0, log)
        if not prm or any(q.off == prm["start"] and "kein NTFS" not in q.state for q in parts):
            continue
        q = mft_partition(img, prm, "ueber die Dateitabelle gefunden")
        old = next((x for x in parts if x.off == prm["start"]), None)
        if old is not None:          # Tabelleneintrag ohne Bootsektor: als NTFS kennzeichnen
            old.state, old.label, old.fs = q.state, q.label, None
            old.size = max(old.size, q.size)
        else:
            parts.append(q)
    log.end_progress()
    for p in parts:
        if not p.fs and not p.label and "NTFS" in p.state:
            bt = parse_boot(img.read(p.off, 512)) or parse_boot(img.read(p.off + p.size - 512, 512))
            if bt:
                p.label = ntfs_label(img, p.off, bt)
    mark_stale(img, parts)
    parts.sort(key=lambda p: p.off)
    if not thorough:
        pos, free = 34 * 512, 0
        for p in parts:
            if p.off > pos:
                free += p.off - pos
            pos = max(pos, p.off + p.size)
        free += max(0, img.size - pos)
        if free > max(100 << 20, img.size // 50):
            log(f"  Hinweis: {human(free)} der Platte gehoeren zu keiner gefundenen Partition. "
                "Dort koennen weitere Partitionen liegen - 'Gruendlich suchen' durchsucht jeden Sektor.")
    return parts


def quick_scan_boot_sectors(img, log):
    """Prueft nur die ueblichen Startpositionen (schnell, auch bei sehr grossen Platten)."""
    offs = [63, 2048, 4096, 34, 40, 128, 256]
    offs += list(range(2048, min(img.size // 512, 4 * 1024 * 1024 * 2), 2048))   # jedes MB, erste 4 GB
    found, seen = [], set()
    for k, lba in enumerate(offs):
        if k % 8 == 0:
            log.check()
            log.progress(f"Suche NTFS-Partitionen an den ueblichen Positionen: {k} / {len(offs)}")
        off = lba * 512
        if off in seen or off >= img.size:
            continue
        seen.add(off)
        bt = parse_boot(img.read(off, 512))
        if bt:
            p = Partition(off, min((bt["total_sectors"] + 1) * bt["bps"], img.size - off), "gefundener Bootsektor")
            p.state = "NTFS, Bootsektor gefunden"
            found.append(p)
    # Backup-Bootsektoren am Plattenende (wenn der vordere fehlt)
    for back in (img.size - 512, img.size - 4096):
        for slack in range(0, 2 * 1024 * 1024, 512):
            if slack % (8 * 512) == 0:
                log.check()
            off = back - slack
            if off <= 0:
                break
            bt = parse_boot(img.read(off, 512))
            if bt:
                start = off - bt["total_sectors"] * bt["bps"]
                if start >= 0 and not any(q.off == start for q in found):
                    p = Partition(start, min((bt["total_sectors"] + 1) * bt["bps"], img.size - start),
                                  "ueber Backup-Bootsektor gefunden")
                    p.state = "NTFS, nur Backup-Bootsektor ok"
                    found.append(p)
                break
        else:
            continue
        break
    log.end_progress()
    return found


def scan_boot_sectors(img, log, limit=None):
    """Sucht NTFS-Bootsektoren im Image (wenn die Partitionstabelle fehlt)."""
    found = []
    end = min(img.size, limit) if limit else img.size
    pos = 0
    while pos < end:
        data = img.read(pos, CHUNK)
        i = data.find(b"NTFS    ")
        while i != -1:
            off = pos + i - 3
            if off >= 0 and off % 512 == 0:
                bt = parse_boot(img.read(off, 512))
                if bt:
                    found.append((off, bt))
            i = data.find(b"NTFS    ", i + 1)
        pos += CHUNK
        log.rate("boot", "Suche Bootsektoren ...", pos, end)
    log.end_progress()
    parts = []
    for off, bt in found:
        size = (bt["total_sectors"] + 1) * bt["bps"]
        # Backup-Bootsektor liegt am Ende -> Start = off - total*bps
        start_if_backup = off - bt["total_sectors"] * bt["bps"]
        if start_if_backup >= 0 and any(o == start_if_backup for o, _ in found):
            continue
        p = Partition(off, min(size, img.size - off), "gefundener Bootsektor")
        p.state = "NTFS, Bootsektor gefunden"
        if not any(q.off == off for q in parts):
            parts.append(p)
    return parts


# --------------------------------------------------------------------------
# MFT-Eintraege
# --------------------------------------------------------------------------

def apply_fixup(raw):
    """Update-Sequence anwenden. Gibt (bytearray, zerrissen, kaputt) zurueck."""
    buf = bytearray(raw)
    usa_off, usa_cnt = u16(buf, 4), u16(buf, 6)
    if usa_cnt < 2 or usa_off < 0x28 or usa_off + 2 * usa_cnt > len(buf) or (usa_cnt - 1) * 512 > len(buf):
        return buf, False, True
    usn = buf[usa_off:usa_off + 2]
    torn = False
    for i in range(1, usa_cnt):
        p = i * 512 - 2
        if buf[p:p + 2] != usn:
            torn = True
        q = usa_off + 2 * i
        buf[p:p + 2] = buf[q:q + 2]
    return buf, torn, False


def protect_record(buf):
    """Update-Sequence neu schreiben (Gegenstueck zu apply_fixup)."""
    buf = bytearray(buf)
    usa_off, usa_cnt = u16(buf, 4), u16(buf, 6)
    usn = (u16(buf, usa_off) + 1) & 0xFFFF
    if usn == 0 or usn == 0xFFFF:
        usn = 1
    struct.pack_into("<H", buf, usa_off, usn)
    for i in range(1, usa_cnt):
        p = i * 512 - 2
        buf[usa_off + 2 * i: usa_off + 2 * i + 2] = buf[p:p + 2]
        struct.pack_into("<H", buf, p, usn)
    return bytes(buf)


def decode_runs(d, vcn):
    runs, lcn, i = [], 0, 0
    ok = True
    while i < len(d):
        h = d[i]
        if h == 0:
            break
        ls, os_ = h & 0x0F, h >> 4
        i += 1
        if ls == 0 or ls > 8 or os_ > 8 or i + ls + os_ > len(d):
            ok = False
            break
        length = int.from_bytes(d[i:i + ls], "little")
        i += ls
        if length == 0:
            ok = False
            break
        if os_:
            lcn += int.from_bytes(d[i:i + os_], "little", signed=True)
            i += os_
            if lcn < 0:
                ok = False
                break
            runs.append((vcn, length, lcn))
        else:
            runs.append((vcn, length, None))
        vcn += length
    return runs, ok


class Attr:
    __slots__ = ("type", "name", "flags", "resident", "value", "svcn", "evcn",
                 "runs", "runs_ok", "cu", "alloc", "real", "init")


def parse_record(raw):
    """MFT-Eintrag auswerten. None wenn kein FILE-Eintrag."""
    if raw[:4] != b"FILE":
        return None
    buf, torn, broken = apply_fixup(raw)
    _, _, _, lsn, seq, _, aoff, flags = _REC_HDR(buf, 0)
    base_raw = _U64(buf, 0x20)[0]
    r = {"torn": torn, "broken": broken, "lsn": lsn, "seq": seq,
         "flags": flags, "base": base_raw & 0xFFFFFFFFFFFF,
         "base_raw": base_raw,
         "recno": _U32(buf, 0x2C)[0] if _U16(buf, 4)[0] >= 0x30 else None,
         "attrs": [], "buf": buf}
    if broken:                 # Update-Sequence unbrauchbar: Inhalt waere an Sektorgrenzen verfaelscht
        return r
    off = aoff
    n = len(buf)
    attrs = r["attrs"]
    while off + 16 <= n:
        t, ln, nonres, nlen, noff, aflags = _ATTR_HDR(buf, off)
        if t == 0xFFFFFFFF:
            break
        if ln < 16 or off + ln > n or ln % 8:
            r["broken"] = True
            break
        try:
            a = Attr()
            a.type = t
            a.flags = aflags
            a.name = bytes(buf[off + noff: off + noff + 2 * nlen]).decode("utf-16-le", "replace") if nlen else ""
            if not nonres:
                vlen, voff = _RES(buf, off + 0x10)
                if voff + vlen > ln:
                    r["broken"] = True
                    vlen = max(0, ln - voff)
                a.resident = True
                a.value = bytes(buf[off + voff: off + voff + vlen])
                a.real = a.init = a.alloc = len(a.value)
                a.runs, a.runs_ok, a.svcn, a.evcn, a.cu = [], True, 0, 0, 0
            else:
                a.resident = False
                a.value = None
                a.svcn, a.evcn, roff, a.cu, a.alloc, a.real, a.init = _NONRES(buf, off + 0x10)
                if roff < 0x40 or roff > ln:
                    r["broken"] = True
                    a.runs, a.runs_ok = [], False
                else:
                    a.runs, a.runs_ok = decode_runs(bytes(buf[off + roff: off + ln]), a.svcn)
                    if a.runs_ok and a.runs and a.evcn >= a.svcn and \
                            sum(x[1] for x in a.runs) != a.evcn - a.svcn + 1:
                        a.runs_ok = False          # Laenge passt nicht zum Kopf: Attribut beschaedigt
            attrs.append(a)
        except (struct.error, IndexError):
            r["broken"] = True
            break
        off += ln
    return r


# --------------------------------------------------------------------------
# LZNT1 (NTFS-Komprimierung)
# --------------------------------------------------------------------------

def lznt1_decompress(data, out_size):
    out = bytearray()
    i = 0
    n = len(data)
    while i + 2 <= n and len(out) < out_size:
        hdr = u16(data, i)
        i += 2
        if hdr == 0:
            break
        if hdr & 0x7000 != 0x3000:
            raise ValueError("ungueltiger LZNT1-Blockkopf")
        size = (hdr & 0x0FFF) + 1
        end = min(i + size, n)
        if not hdr & 0x8000:
            out += data[i:end]
            i = end
            continue
        start = len(out)
        while i < end:
            flags = data[i]
            i += 1
            for bit in range(8):
                if i >= end:
                    break
                if not (flags >> bit) & 1:
                    out.append(data[i])
                    i += 1
                else:
                    if i + 2 > end:
                        i = end
                        break
                    v = u16(data, i)
                    i += 2
                    pos = len(out) - start
                    l_mask, d_shift = 0x0FFF, 12
                    p = pos - 1
                    while p >= 0x10:
                        l_mask >>= 1
                        d_shift -= 1
                        p >>= 1
                    length = (v & l_mask) + 3
                    dist = (v >> d_shift) + 1
                    src = len(out) - dist
                    if src < start:
                        raise ValueError("ungueltiger LZNT1-Rueckverweis")
                    if dist >= length:
                        out += out[src:src + length]
                    else:                       # ueberlappend: Muster wiederholen
                        pat = out[src:]
                        reps = -(-length // dist)
                        out += (pat * reps)[:length]
        # Block auf 4096 auffuellen, falls kein letzter Block
        blk = len(out) - start
        if blk < 4096 and i < n and len(out) < out_size:
            out += bytes(4096 - blk)
    return bytes(out[:out_size]) + bytes(max(0, out_size - len(out)))


# --------------------------------------------------------------------------
# Datei-Eintraege
# --------------------------------------------------------------------------

class Stream:
    def __init__(self, name):
        self.name = name
        self.frags = []

    def add(self, a):
        self.frags.append(a)

    @property
    def first(self):
        for a in self.frags:
            if a.resident or a.svcn == 0:
                return a
        return self.frags[0]

    @property
    def size(self):
        f = self.first
        if not f.resident and f.svcn != 0:     # erstes Stueck (mit den Groessen) fehlt: aus der Lage schaetzen
            return 0
        return f.real

    @property
    def head_missing(self):
        """True, wenn das Stueck mit VCN 0 (enthaelt Groesse und Anfang) fehlt."""
        return not any(a.resident or a.svcn == 0 for a in self.frags)

    @property
    def resident(self):
        return self.first.resident

    @property
    def compressed(self):
        return bool(self.first.flags & 0x00FF)

    @property
    def encrypted(self):
        return bool(self.first.flags & 0x4000)

    def runs(self):
        out = []
        for a in sorted(self.frags, key=lambda x: x.svcn):
            out.extend(a.runs)
        return out

    @property
    def runs_ok(self):
        return all(a.runs_ok for a in self.frags)


class Entry:
    __slots__ = ("recno", "seq", "inuse", "isdir", "names", "si", "streams",
                 "torn", "broken", "lsn", "label", "volflags", "extra",
                 "iroot", "ialloc", "from_index", "ibmp", "reparse")

    def __init__(self, recno):
        self.recno = recno
        self.seq = 0
        self.inuse = False
        self.isdir = False
        self.names = []       # (parent, parent_seq, name, namespace, times)
        self.si = None        # (ctime, mtime, atime, fileattrs)
        self.streams = {}
        self.torn = False
        self.broken = False
        self.lsn = 0
        self.label = None
        self.volflags = None
        self.extra = False
        self.iroot = None
        self.ialloc = None
        self.from_index = False
        self.ibmp = None
        self.reparse = None

    def best_name(self):
        best = None
        for n in self.names:
            if n[3] == 2 and best is not None:
                continue
            if best is None or best[3] == 2:
                best = n
        return best

    def add_attrs(self, attrs):
        for a in attrs:
            try:
                if a.type == 0x10 and a.resident and len(a.value) >= 36:
                    v = a.value
                    self.si = (u64(v, 0), u64(v, 8), u64(v, 24), u32(v, 32))
                elif a.type == 0x30 and a.resident and len(a.value) >= 0x42 and \
                        len(a.value) >= 0x42 + 2 * a.value[0x40]:      # Name vollstaendig vorhanden
                    v = a.value
                    pref = u64(v, 0)
                    nl, ns = v[0x40], v[0x41]
                    name = v[0x42:0x42 + 2 * nl].decode("utf-16-le", "replace")
                    self.names.append((pref & 0xFFFFFFFFFFFF, pref >> 48, name, ns,
                                       (u64(v, 8), u64(v, 0x10), u64(v, 0x20))))
                elif a.type == 0x80:
                    self.streams.setdefault(a.name, Stream(a.name)).add(a)
                elif a.type == 0x90 and a.name == "$I30" and a.resident:
                    self.iroot = a.value
                elif a.type == 0xC0 and a.resident and len(a.value) >= 4:
                    self.reparse = u32(a.value, 0)
                elif a.type == 0xB0 and a.name == "$I30" and a.resident:
                    self.ibmp = a.value
                elif a.type == 0xA0 and a.name == "$I30":
                    if self.ialloc is None:
                        self.ialloc = Stream("$I30")
                    self.ialloc.add(a)
                elif a.type == 0x60 and a.resident:
                    self.label = a.value.decode("utf-16-le", "replace")
                elif a.type == 0x70 and a.resident and len(a.value) >= 12:
                    self.volflags = u16(a.value, 0x0A)
            except (struct.error, IndexError):
                self.broken = True


# --------------------------------------------------------------------------
# Volume: Bootsektor, MFT finden, Eintraege laden
# --------------------------------------------------------------------------

class Finding:
    def __init__(self, level, code, text, fix=None):
        self.level = level    # "FEHLER", "WARNUNG", "INFO"
        self.code = code
        self.text = text
        self.fix = fix        # Beschreibung der Reparatur oder None


class Volume:
    def __init__(self, img, part, log, deep=False):
        self.img, self.part, self.log = img, part, log
        self.findings = []
        self.entries = {}
        self.boot = None
        self.boot_source = None
        self.primary_ok = False
        self.backup_ok = False
        self.backup_off = None
        self.mft_extents = []
        self.mft_vext = []          # (vcn, lcn, anzahl) nach VCN sortiert
        self.rec0_source = None
        self.mirror_bad = []
        self.deep_recs = set()
        self.crosslinked = set()
        self._open(deep)

    def F(self, level, code, text, fix=None):
        self.findings.append(Finding(level, code, text, fix))

    # ---- Bootsektor ----
    def _open(self, deep):
        img, p, log = self.img, self.part, self.log
        prim = parse_boot(img.read(p.off, 512))
        cands = []
        if prim:
            cands.append(p.off + prim["total_sectors"] * prim["bps"])
        for bps in (512, 4096):
            if p.size >= bps:
                cands.append(p.off + p.size - bps)
        back = None
        for c in cands:
            back = parse_boot(img.read(c, 512))
            if back:
                self.backup_off = c
                break
        self.primary_ok, self.backup_ok = bool(prim), bool(back)
        if prim:
            self.boot, self.boot_source = prim, "primaer"
            if not back:
                self.backup_off = cands[0] if cands else None
                self.F("WARNUNG", "BOOT_BACKUP", "Backup-Bootsektor fehlt oder ist beschaedigt.",
                       "Backup-Bootsektor aus dem primaeren neu schreiben")
            elif (back["total_sectors"], back["mft_lcn"], back["cs"]) != (prim["total_sectors"], prim["mft_lcn"], prim["cs"]):
                self.F("WARNUNG", "BOOT_MISMATCH", "Primaerer und Backup-Bootsektor unterscheiden sich.",
                       "Backup-Bootsektor aus dem primaeren neu schreiben")
        elif back:
            self.boot, self.boot_source = back, "backup"
            self.F("FEHLER", "BOOT_PRIMARY", "Primaerer Bootsektor ist beschaedigt, Backup wird verwendet.",
                   "Primaeren Bootsektor aus dem Backup wiederherstellen")
        else:
            self.F("FEHLER", "BOOT_BOTH", "Beide Bootsektoren sind beschaedigt. Parameter werden aus der MFT rekonstruiert.",
                   "Neuen Bootsektor aus den rekonstruierten Werten schreiben")
            self._reconstruct_boot()
        if self.boot and not self.boot["sig_ok"]:
            self.F("WARNUNG", "BOOT_SIG", "Bootsektor ohne gueltige Signatur 55AA.")
        b = self.boot
        self.cs, self.rec_size = b["cs"], b["rec_size"]
        log(f"  Clustergroesse {self.cs} Byte, MFT-Eintrag {self.rec_size} Byte, "
            f"{b['clusters']} Cluster (Bootsektor: {self.boot_source})")
        self._load_mft(deep)

    def _reconstruct_boot(self):
        """Ohne Bootsektor: Eintrag 0 ($MFT) suchen und Parameter ableiten."""
        img, p, log = self.img, self.part, self.log
        hint = getattr(p, "hint", None)
        if hint and hint.get("start") == p.off:
            # Bootsektoren UND Eintrag 0 fehlen: Werte stammen aus einem MFT-Bruchstueck (an Indexbloecken geprueft)
            cs = hint["cs"]
            clusters = max(1, p.size // cs)
            self.boot = {"bps": 512, "spc": cs // 512, "cs": cs, "total_sectors": clusters * (cs // 512),
                         "clusters": clusters, "mft_lcn": hint["mft_lcn"], "mirr_lcn": hint["mft_lcn"],
                         "rec_size": hint["rec_size"], "idx_size": 4096, "serial": 0, "sig_ok": True,
                         "mirr_unknown": True, "mft_guess": hint["mft_clusters"], "mft_none": hint.get("mft_none", False)}
            self.boot_source = "aus MFT-Bruchstueck berechnet"
            for f in self.findings:
                if f.code == "BOOT_BOTH":
                    f.fix = None            # ohne Eintrag 0 nicht sicher reparierbar - nur retten
            log(f"  Aus MFT-Bruchstueck berechnet: Clustergroesse {cs}, MFT bei Cluster {hint['mft_lcn']}.")
            return
        log("  Kein Bootsektor - pruefe zuerst die typischen Stellen der Dateitabelle (MFT) ...")
        starts = [p.off]
        if p.off == 0:
            starts += [lba * 512 for lba in (2048, 63, 4096, 128, 256, 32768, 40, 34)]
        for start in starts:
            for cs in (4096,) + tuple(c for c in CLUSTER_SIZES if c != 4096):
                log.check()
                for lcn in (786432, 4, 16, 2, 32, 524288, 262144, 1048576, 8, 3, 6):
                    off = start + lcn * cs
                    if off + 1024 > img.size:
                        continue
                    raw = img.read(off, 1024)
                    if raw[:4] == b"FILE" and raw[0x2C:0x30] == bytes(4) and self._check_rec0(off, raw):
                        log(f"  Dateitabelle an typischer Stelle gefunden (Byte {off}).")
                        return
        log("  Nicht an den typischen Stellen - durchsuche die Platte von vorn (kann bei grossen Platten dauern).")
        if img.is_device:
            log("  WARNUNG: Ihr lest direkt von der Festplatte. Bei defekten Platten ist ein ddrescue-Image "
                "deutlich schneller und schonender.")
        end = p.off + p.size
        pos = p.off
        while pos < end:
            data = img.read(pos, CHUNK + 4096)
            i = data.find(b"FILE")
            while i != -1 and i < CHUNK:
                off = pos + i
                if (off - p.off) % 512 == 0 and data[i + 0x2C:i + 0x30] == bytes(4) and u16(data, i + 4) >= 0x30:
                    if self._check_rec0(off, img.read(off, 1024)):
                        log.end_progress()
                        return
                i = data.find(b"FILE", i + 1)
            pos += CHUNK
            log.rate("mft", "  Suche Dateitabelle ...", pos - p.off, p.size)
        log.end_progress()
        raise RuntimeError("Weder Bootsektor noch MFT gefunden - hier ist eine Rettung per Dateisignaturen "
                           "(z. B. photorec) noetig.")

    def _check_rec0(self, off, raw):
        r = parse_record(raw)
        if r and r["recno"] == 0:
            e = Entry(0)
            e.add_attrs(r["attrs"])
            nm = e.best_name()
            st = e.streams.get("")
            if nm and nm[2] == "$MFT" and st and not st.resident and st.runs():
                return self._try_params(off, r, st)
        return False

    def _try_params(self, off, r, st):
        """Aus einem gefundenen $MFT-Eintrag Volume-Parameter ableiten (siehe params_from_rec0)."""
        img, p = self.img, self.part
        prm = params_from_rec0(img, off, None, prefer_start=p.off, part_size=p.size)
        if not prm:
            return False
        if prm["start"] != p.off:
            self.log(f"  Hinweis: Partition beginnt tatsaechlich bei Byte {prm['start']}.")
            self.part = Partition(prm["start"], (prm["total_sectors"] + 1) * 512, p.desc)
        self.boot = {"bps": 512, "spc": prm["spc"], "cs": prm["cs"], "total_sectors": prm["total_sectors"],
                     "clusters": prm["clusters"], "mft_lcn": prm["mft_lcn"], "mirr_lcn": prm["mirr_lcn"],
                     "rec_size": prm["rec_size"], "idx_size": 4096, "serial": 0, "sig_ok": True,
                     "mirr_unknown": prm.get("mirr_unknown", False)}
        self.boot_source = "rekonstruiert"
        self.backup_off = self.part.off + prm["total_sectors"] * 512
        self.log(f"  Rekonstruiert: Clustergroesse {prm['cs']}, MFT bei Cluster {prm['mft_lcn']}, "
                 f"Spiegel bei {prm['mirr_lcn']}.")
        return True

    def lcn_off(self, lcn):
        return self.part.off + lcn * self.cs

    # ---- MFT laden ----
    def _read_rec_at(self, off):
        return parse_record(self.img.read(off, self.rec_size))

    def cluster_bitmap(self):
        """$Bitmap (welche Cluster belegt sind) - nur wenn vollstaendig und fehlerfrei lesbar, sonst None."""
        if hasattr(self, "_cbmp"):
            return self._cbmp
        self._cbmp = None
        e6 = self.entries.get(6)
        if e6 is not None and "" in e6.streams and 6 not in getattr(self, "deep_recs", set()):
            st = e6.streams[""]
            try:
                rd = StreamReader(self, st)
                bmp = b"".join(rd.chunks())
                if not rd.bad and not rd.invalid and st.runs_ok and len(bmp) * 8 >= self.boot["clusters"]:
                    self._cbmp = bmp
            except Exception:
                pass
        return self._cbmp

    def cluster_owner(self, lcn):
        """Welche BESTEHENDE Datei belegt Cluster lcn? (Eintrag oder None) - Index wird einmal aufgebaut."""
        if not hasattr(self, "_own_starts"):
            spans = []
            for rn, x in self.entries.items():
                if not x.inuse or x.isdir:
                    continue
                for stx in x.streams.values():
                    if stx.resident:
                        continue
                    for _, n, l in stx.runs():
                        if l is not None and n:
                            spans.append((l, l + n, rn))
            spans.sort()
            self._own_spans = spans
            self._own_starts = [a for a, _, _ in spans]
        i = bisect.bisect_right(self._own_starts, lcn) - 1
        if i >= 0:
            a, b, rn = self._own_spans[i]
            if a <= lcn < b:
                return self.entries.get(rn)
        return None

    def _data_runs(self, st):
        """(lcn, anzahl) der Cluster, die wirklich Dateiinhalt tragen: ohne Luecken (sparse) und ohne
        Cluster hinter der echten Groesse (vorab reserviert / Rest einer Kompressionseinheit)."""
        nv = -(-st.size // self.cs)
        return [(l, min(n, nv - v)) for v, n, l in st.runs() if l is not None and v < nv]

    def _newer_deleted_overlaps(self, e):
        """Bereiche [a, b) von e, die auch eine andere geloeschte Datei benutzt hat, deren Zeitstempel
        (max. aus Erstellt/Geaendert) neuer ist als die von e: Liste (a, b, recno), zusammengefasst."""
        if not hasattr(self, "_del_ovl"):
            spans = []
            for rn, x in self.entries.items():
                if x.inuse or x.isdir:
                    continue
                stx = x.streams.get("")
                if stx is not None and not stx.resident and not stx.head_missing:
                    spans.extend((l, l + n, rn) for l, n in self._data_runs(stx) if n > 0)
            spans.sort()
            ovl, active = {}, []                 # Sweep: nur echte Ueberschneidungen werden gesammelt
            for a, b, rn in spans:
                while active and active[0][0] <= a:
                    heapq.heappop(active)
                for eb, _, orn in active:
                    if orn != rn:
                        m = min(b, eb)
                        ovl.setdefault(rn, []).append((a, m, orn))
                        ovl.setdefault(orn, []).append((a, m, rn))
                heapq.heappush(active, (b, a, rn))
            self._del_ovl = ovl

        def wt(x):
            return max(x.si[0], x.si[1]) if x.si else None
        mine = wt(e)
        if mine is None:
            return []
        hits = sorted((a, b, rn) for a, b, rn in self._del_ovl.get(e.recno, ())
                      if wt(self.entries[rn]) is not None and wt(self.entries[rn]) > mine)
        out = []
        for a, b, rn in hits:
            if out and a <= out[-1][1]:
                out[-1] = (out[-1][0], max(out[-1][1], b), out[-1][2])
            else:
                out.append((a, b, rn))
        return out

    def deleted_file_state(self, e):
        """(zustand, text) fuer eine geloeschte Datei anhand der Belegungstabelle."""
        st = e.streams.get("")
        if st is not None and st.size == 0 and not st.head_missing:
            return "leer", "Datei war leer (0 Byte) - es gibt keinen Inhalt zu retten"
        if st is None or (not st.resident and not st.runs()):
            return "unbekannt", "kein Inhalt bekannt"
        if st.resident:
            return "intakt", "Inhalt steht im MFT-Eintrag selbst - unversehrt"
        if st.head_missing:
            return "unbekannt", "Anfang der Datei-Verwaltung fehlt - Groesse und Lage des Anfangs unbekannt"
        bmp = self.cluster_bitmap()
        runs = self._data_runs(st)               # nur Cluster innerhalb der echten Dateigroesse
        if bmp is None:
            return "unbekannt", "Belegungstabelle nicht sicher lesbar"
        if any(l + n > self.boot["clusters"] for l, n in runs):
            return "unbekannt", "Clusterverweise ausserhalb des Datentraegers - Eintrag beschaedigt"
        total = sum(n for _, n in runs)
        used = sum(bits_set(bmp, l, n) for l, n in runs)
        # Cluster, die jetzt frei sind, aber danach von einer NEUEREN (inzwischen ebenfalls geloeschten)
        # Datei benutzt wurden: dort steht deren Inhalt, auch wenn $Bitmap "frei" sagt.
        later, later_rn = 0, None
        for a, b, rn in self._newer_deleted_overlaps(e):
            free = (b - a) - bits_set(bmp, a, b - a)
            if free > 0:
                later += free
                later_rn = later_rn if later_rn is not None else rn
        state, why = deleted_state(used + later, total)
        if later and not used:
            ln = self.entries[later_rn].best_name()
            why = (f"{why.split(' - ')[0]} - danach von der ebenfalls geloeschten, neueren Datei "
                   f"'{ln[2] if ln else later_rn}' benutzt (Zeitstempel); dort steht deren Inhalt")
        elif used:
            owner = None
            for l, n in runs:                    # ersten neu belegten Cluster suchen und seinen Besitzer
                if bits_set(bmp, l, n):
                    for c in range(l, l + n):
                        if (bmp[c >> 3] >> (c & 7)) & 1:
                            owner = self.cluster_owner(c)
                            break
                    break
            mine = e.best_name()
            if owner is not None and owner.best_name():
                oname = owner.best_name()[2]
                if mine and oname.lower() == mine[2].lower() and used + later >= total:
                    why = (f"{why.split(' - ')[0]} - von einer neueren Version derselben Datei ('{oname}'); "
                           "der Inhalt ist dann deren Stand, nicht der alte")
                    state = "neuer_stand"
                else:
                    why = f"{why.split(' - ')[0]} - jetzt von der Datei '{oname}' benutzt"
            else:
                why = f"{why.split(' - ')[0]} - von Verwaltungsdaten oder einer nicht gefundenen Datei"
        return state, why

    def index_size(self, e):
        """Groesse der Ordner-Indexbloecke: massgeblich ist $INDEX_ROOT (Byte 8), nicht der Bootsektor."""
        if e.iroot and len(e.iroot) >= 12:
            v = u32(e.iroot, 8)
            if v in (512, 1024, 2048, 4096, 8192, 16384, 32768, 65536):
                return v
        return self.boot["idx_size"]

    def _load_mft(self, deep):
        log, b = self.log, self.boot
        mft_off, mirr_off = self.lcn_off(b["mft_lcn"]), self.lcn_off(b["mirr_lcn"])
        n_mirror = max(4, self.cs // self.rec_size)
        r0 = self._read_rec_at(mft_off)
        m0 = self._read_rec_at(mirr_off)

        def good(r):
            return r and not r["torn"] and not r["broken"]

        # Spiegel vergleichen
        for i in range(min(n_mirror, 4)):
            a = self.img.read(mft_off + i * self.rec_size, self.rec_size)
            m = self.img.read(mirr_off + i * self.rec_size, self.rec_size)
            ra, rm = parse_record(a), parse_record(m)
            if a != m:
                self.mirror_bad.append((i, good(ra), good(rm)))
        if self.mirror_bad:
            txt = ", ".join(str(i) for i, _, _ in self.mirror_bad)
            self.F("WARNUNG", "MFT_MIRROR", f"MFT und $MFTMirr stimmen bei Eintrag {txt} nicht ueberein.",
                   "Defekte Seite aus der intakten Kopie wiederherstellen")

        rec0 = None
        if good(r0):
            rec0, self.rec0_source = r0, "MFT"
        elif good(m0):
            rec0, self.rec0_source = m0, "MFTMirr"
            self.F("FEHLER", "MFT_REC0", "MFT-Eintrag 0 ($MFT) ist beschaedigt, Kopie aus $MFTMirr wird verwendet.",
                   "Eintraege 0-3 aus $MFTMirr zurueckschreiben")
        elif r0:
            rec0, self.rec0_source = r0, "MFT (beschaedigt)"
            self.F("FEHLER", "MFT_REC0", "MFT-Eintrag 0 ist beschaedigt und $MFTMirr unbrauchbar.")
        if rec0:
            e0 = Entry(0)
            e0.add_attrs(rec0["attrs"])
            st = e0.streams.get("")
            if st and not st.resident:
                self.mft_vext = [(v, l, n) for v, n, l in st.runs() if l is not None]
        if not self.mft_vext:
            self.F("FEHLER", "MFT_RUNS", "Lage der MFT unbekannt - Tiefensuche wird automatisch verwendet.")
            self.mft_vext = [(0, b["mft_lcn"], b.get("mft_guess") or max(1, 64 * 1024 * 1024 // self.cs))]
            if b.get("mft_none"):          # Lage des MFT-Anfangs unbekannt: alle Eintraege kommen aus der Tiefensuche
                self.mft_vext = []
            deep = True

        bad_runs = [x for x in self.mft_vext if x[1] + x[2] > b["clusters"] + 16]
        if bad_runs:
            self.F("FEHLER", "MFT_RUNS_RANGE", "Teile der MFT zeigen ausserhalb des Volumes; sie werden ignoriert.")
            self.mft_vext = [x for x in self.mft_vext if x not in bad_runs]
        self.mft_vext.sort()
        self.mft_extents = [(l, n) for _, l, n in self.mft_vext]

        raw_recs = {}
        self._read_extents(self.mft_vext, raw_recs)
        # Erweiterungseintraege von $MFT (bei sehr fragmentierter MFT): Stuecke mit ihrer VCN einordnen
        extra = []
        have = {v for v, _, _ in self.mft_vext}
        for rn, r in raw_recs.items():
            if rn != 0 and r["base_raw"] and r["base"] == 0:
                for a in r["attrs"]:
                    if a.type == 0x80 and a.name == "" and not a.resident:
                        extra += [(v, l, n) for v, n, l in a.runs if l is not None and v not in have
                                  and l + n <= b["clusters"] + 16]
        if extra:
            extra = sorted(set(extra))
            self.mft_vext = sorted(self.mft_vext + extra)
            self.mft_extents = [(l, n) for _, l, n in self.mft_vext]
            self._read_extents(extra, raw_recs)

        self._deep = deep
        if deep:
            self._deep_scan(raw_recs)

        self._build_entries(raw_recs)

    def _read_extents(self, extents, raw_recs):
        """extents: (vcn, lcn, anzahl). Eintragsnummer = Position in der MFT (aus der VCN), nie ein Zaehler."""
        log = self.log
        total = sum(n for _, _, n in extents) * self.cs // self.rec_size
        done = 0
        bad_mft_bytes = 0
        for vcn, lcn, n in extents:
            recno = vcn * self.cs // self.rec_size
            off = self.lcn_off(lcn)
            size = n * self.cs
            pos = 0
            while pos < size:
                block = self.img.read(off + pos, min(CHUNK, size - pos))
                for i in range(0, len(block) - self.rec_size + 1, self.rec_size):
                    raw = block[i:i + self.rec_size]
                    r = parse_record(raw)
                    if r is not None:
                        rn = r["recno"] if r["recno"] is not None else recno
                        if rn != recno and r["recno"] is not None:
                            r["misplaced"] = True
                        self._keep(raw_recs, recno, r)
                    elif raw[:4] == b"BAAD":
                        self._bad_count = getattr(self, "_bad_count", 0) + 1
                    recno += 1
                    done += 1
                pos += CHUNK
                log.progress(f"Lese Dateitabelle (MFT): {done} / {total} Eintraege")
            bad_mft_bytes += self.img.bad_bytes(off, size)       # nach dem Lesen: auch frische Lesefehler
        log.end_progress()
        if bad_mft_bytes:
            self.F("WARNUNG", "MFT_BADSECT", f"{human(bad_mft_bytes)} der MFT liegen in nicht lesbaren Bereichen "
                                             "(Mapdatei oder Lesefehler). Tiefensuche empfohlen.")

    @staticmethod
    def _better(new, old):
        if old is None:
            return True
        oq = (not old["broken"], not old["torn"], old["flags"] & 1, old["lsn"])
        nq = (not new["broken"], not new["torn"], new["flags"] & 1, new["lsn"])
        return nq > oq

    def _keep(self, raw_recs, recno, r):
        r.pop("buf", None)          # 1 KB je Eintrag - bei Millionen Dateien sonst Gigabytes RAM
        if self._better(r, raw_recs.get(recno)):
            raw_recs[recno] = r

    def _deep_scan(self, raw_recs):
        """Ganze Partition nach FILE-Eintraegen absuchen (findet auch verlorene MFT-Teile)."""
        img, p, log = self.img, self.part, self.log
        log("  Tiefensuche: durchsuche die gesamte Partition nach MFT-Eintraegen ...")
        before = len(raw_recs)
        pos = p.off
        end = p.off + p.size
        found = 0
        while pos < end:
            data = img.read(pos, min(CHUNK, end - pos) + self.rec_size)
            i = data.find(b"FILE")
            while i != -1 and i < CHUNK:
                off = pos + i
                if (off - p.off) % 512 == 0:
                    if i + 0x30 <= len(data) and data[i + 4:i + 6] == b"\x30\x00":
                        known = raw_recs.get(_U32(data, i + 0x2C)[0])
                        if known is not None and not (known["broken"] or known["torn"]):
                            i = data.find(b"FILE", i + 1)     # heil geladen: wuerde ohnehin verworfen
                            continue
                    raw = data[i:i + self.rec_size]
                    if len(raw) < self.rec_size:
                        raw = img.read(off, self.rec_size)
                    r = parse_record(raw)
                    if r and r["recno"] is not None and r["attrs"]:
                        found += 1
                        before_r = raw_recs.get(r["recno"])
                        # Fundstuecke ausserhalb der MFT fuellen nur Luecken oder ersetzen kaputte Eintraege -
                        # und nie durch einen aelteren Stand (Folgenummer kleiner)
                        if before_r is not None and (not (before_r["broken"] or before_r["torn"])
                                                     or r["seq"] < before_r["seq"]):
                            i = data.find(b"FILE", i + 1)
                            continue
                        self._keep(raw_recs, r["recno"], r)
                        if raw_recs.get(r["recno"]) is not before_r:
                            self.deep_recs.add(r["recno"])
                i = data.find(b"FILE", i + 1)
            pos += CHUNK
            log.rate("deep", f"  Gruendliche Suche ({found} Eintraege) ...", pos - p.off, p.size)
        log.end_progress()
        log(f"  Tiefensuche fertig: {len(raw_recs) - before} zusaetzliche Eintraege gefunden.")

    def _build_entries(self, raw_recs):
        ents = self.entries
        torn = broken = 0
        exts = []
        n = len(raw_recs)
        for k, (rn, r) in enumerate(raw_recs.items()):
            if k % 5000 == 0:
                self.log.progress(f"Werte Dateieintraege aus: {k} / {n}")
            if r["base_raw"] and r["base"] != rn:
                exts.append((rn, r))
                continue
            e = ents.get(rn) or Entry(rn)
            e.seq, e.lsn = r["seq"], r["lsn"]
            e.inuse = bool(r["flags"] & 1)
            e.isdir = bool(r["flags"] & 2)
            e.torn, e.broken = r["torn"], r["broken"]
            e.add_attrs(r["attrs"])
            ents[rn] = e
            if e.inuse:
                torn += r["torn"]
                broken += r["broken"]
        orphan_ext = 0
        for rn, r in exts:
            base = ents.get(r["base"])
            if base is None:
                orphan_ext += 1
                continue
            if bool(r["flags"] & 1) != base.inuse:
                continue
            base.extra = True
            base.add_attrs(r["attrs"])
        self.torn_count, self.broken_count = torn, broken
        if torn:
            self.F("FEHLER", "REC_TORN", f"{torn} MFT-Eintraege sind unvollstaendig geschrieben (Fixup-Fehler).",
                   "Update-Sequence der Eintraege korrigieren")
        if broken:
            self.F("FEHLER", "REC_BROKEN", f"{broken} MFT-Eintraege haben eine beschaedigte Attributstruktur; "
                                           "es wird gerettet, was lesbar ist.")
        if getattr(self, "_bad_count", 0):
            self.F("WARNUNG", "REC_BAAD", f"{self._bad_count} Eintraege sind von Windows als defekt ('BAAD') markiert.")
        if orphan_ext:
            self.F("WARNUNG", "REC_EXT", f"{orphan_ext} Erweiterungseintraege ohne Haupteintrag.")

    # ---- Namen aus Ordner-Indizes ----
    @staticmethod
    def _index_entries(buf, pos, end):
        while pos + 16 <= end:
            ref = u64(buf, pos)
            ln, kl, fl = u16(buf, pos + 8), u16(buf, pos + 10), u16(buf, pos + 12)
            if fl & 2 or ln < 16:
                break
            if kl >= 0x42 and pos + 16 + kl <= end:
                yield ref, buf[pos + 16: pos + 16 + kl]
            pos += ln

    def _dir_index(self, e):
        out = []
        try:
            if e.iroot and len(e.iroot) >= 0x20:
                v = e.iroot
                out += list(self._index_entries(v, 0x10 + u32(v, 0x10), min(len(v), 0x10 + u32(v, 0x14))))
            if e.ialloc is not None and e.ialloc.size < 256 * 1024 * 1024:
                data = b"".join(StreamReader(self, e.ialloc).chunks())
                isz = self.index_size(e)
                for o in range(0, len(data) - isz + 1, isz):
                    blk = data[o:o + isz]
                    if blk[:4] != b"INDX":
                        continue
                    b, torn, broken = apply_fixup(blk)
                    if broken:
                        continue
                    st = 0x18 + u32(b, 0x18)
                    en = min(len(b), 0x18 + u32(b, 0x1C))
                    out += list(self._index_entries(b, st, en))
        except (struct.error, IndexError, ValueError):
            pass
        return out

    def recover_names(self):
        """Fehlende/kaputte Eintraege ueber die Indizes ihrer Elternordner benennen."""
        ents = self.entries
        fixed = lost = 0
        # Nur Ordner lesen, deren Kinder verloren sein koennten:
        # Ordner, auf die ein kaputter/fehlender Eintrag zeigt, plus alle Eltern verwaister Eintraege.
        missing_parent = set()
        broken_any = False
        for e in ents.values():
            if e.recno < SYSTEM_RECORDS:
                continue
            if e.torn or e.broken or (e.inuse and not e.names):
                broken_any = True
            nm = e.best_name()
            if nm and nm[0] not in ents:
                missing_parent.add(nm[0])
        # Luecken nur unterhalb des hoechsten benutzten Eintrags zaehlen (dahinter ist die MFT einfach leer)
        top = max((rn for rn, e in ents.items() if e.inuse), default=0)
        holes = max(0, top - SYSTEM_RECORDS) - sum(1 for rn in ents if SYSTEM_RECORDS <= rn < top)
        if not broken_any and not missing_parent and not getattr(self, "_bad_count", 0) and holes == 0 \
                and not any(f.code in ("MFT_BADSECT", "MFT_RUNS", "ROOT") for f in self.findings):
            return          # nichts kaputt -> Ordner-Verzeichnisse muessen nicht gelesen werden
        dirs = [e for e in ents.values() if e.inuse and e.isdir]
        for k, e in enumerate(dirs):
            if k % 200 == 0:
                self.log.progress(f"Suche Namen verlorener Eintraege in Ordner-Verzeichnissen: {k} / {len(dirs)}")
            for ref, fn in self._dir_index(e):
                child = ref & 0xFFFFFFFFFFFF
                if child < SYSTEM_RECORDS or child == e.recno:
                    continue
                c = ents.get(child)
                if c is not None and c.names and c.inuse:
                    continue
                if c is not None and c.seq and (ref >> 48) and c.seq != (ref >> 48):
                    continue        # veralteter Verweis: Eintrag wurde inzwischen wiederverwendet
                if c is not None and not c.inuse and c.names:
                    continue        # Datei wurde geloescht, Verzeichnis noch nicht aktualisiert (normal bei 'dirty')
                nl, ns = fn[0x40], fn[0x41]
                if len(fn) < 0x42 + 2 * nl:
                    continue        # Name abgeschnitten - lieber keinen als einen falschen
                name = bytes(fn[0x42:0x42 + 2 * nl]).decode("utf-16-le", "replace")
                pref = u64(fn, 0)
                isdir = bool(u32(fn, 0x38) & 0x10000000)
                if c is None or not c.inuse:
                    c = Entry(child)
                    c.inuse, c.isdir, c.from_index = True, isdir, True
                    c.seq = ref >> 48
                    ents[child] = c
                    if not isdir:
                        lost += 1
                if any(n[2] == name for n in c.names):
                    continue
                c.names.append((pref & 0xFFFFFFFFFFFF, pref >> 48, name, ns,
                                (u64(fn, 8), u64(fn, 0x10), u64(fn, 0x20))))
                if isdir:
                    c.isdir = True
                fixed += 1
        if fixed:
            self.F("INFO", "IDX_NAMES", f"{fixed} Namen beschaedigter Eintraege aus Ordner-Verzeichnissen ermittelt "
                                        "(nur gelesen, an der Quelle wurde nichts geaendert).")
        if lost:
            self.F("WARNUNG", "IDX_LOST", f"{lost} Dateien sind nur noch dem Namen nach bekannt (MFT-Eintrag verloren); "
                                          "ihr Inhalt kann so nicht gerettet werden - ggf. photorec nutzen.")

    # ---- Eindeutige Konsistenzpruefungen (keine Vermutungen) ----
    def integrity_checks(self):
        ents, log = self.entries, self.log
        clusters = self.boot["clusters"]
        trusted = [e for e in ents.values() if e.inuse and e.recno != 8 and e.recno not in self.deep_recs
                   and not e.from_index]
        # 1) Doppelt belegte Cluster: alle echten Laufbereiche sammeln
        spans = []
        for k, e in enumerate(trusted):
            if k % 20000 == 0:
                log.progress(f"Pruefe Belegung der Datenbereiche: {k} / {len(trusted)}")
            streams = list(e.streams.values()) + ([e.ialloc] if e.ialloc is not None else [])
            for st in streams:
                if st.resident:
                    continue
                for v, n, lcn in st.runs():
                    if lcn is not None and n > 0 and 0 <= lcn and lcn + n <= clusters:
                        spans.append((lcn, lcn + n, e.recno))
        log.progress("Suche doppelt belegte Cluster ...")
        spans.sort()
        cross, shared = set(), 0
        end, owner = -1, None
        for a, b, rn in spans:
            if a < end and owner != rn:
                cross.add(rn)
                cross.add(owner)
                shared += min(b, end) - a
            if b > end:
                end, owner = b, rn
        if cross:
            self.crosslinked = cross
            self.F("FEHLER", "CROSSLINK", f"{len(cross)} Dateien teilen sich Speicherbereiche ({shared} Cluster) - "
                                         "mindestens eine davon hat falschen Inhalt.")
        # 2) Belegte Cluster in der Belegungstabelle als frei markiert (nur bei sauber getrenntem Laufwerk)
        e3, e6 = ents.get(3), ents.get(6)
        dirty = e3 is not None and e3.volflags is not None and e3.volflags & 1
        if e6 is not None and "" in e6.streams and not dirty and 6 not in self.deep_recs:
            st = e6.streams[""]
            rd = StreamReader(self, st)
            log.progress("Lese Belegungstabelle ($Bitmap) ...")
            bmp = b"".join(rd.chunks())
            if not rd.bad and not rd.invalid and st.runs_ok and len(bmp) * 8 >= clusters:
                free_used, files_hit = 0, set()
                for k, (a, b, rn) in enumerate(spans):
                    if k % 50000 == 0:
                        log.progress(f"Vergleiche mit Belegungstabelle: {k} / {len(spans)}")
                    c = a
                    while c < b:
                        if c % 8 == 0 and b - c >= 8:
                            byte_end = (b // 8)
                            chunk = bmp[c // 8:byte_end]
                            if chunk.count(255) == len(chunk):
                                c = byte_end * 8
                                continue
                            for j, by in enumerate(chunk):
                                if by != 255:
                                    nz = 8 - bin(by).count("1")
                                    free_used += nz
                                    files_hit.add(rn)
                            c = byte_end * 8
                            continue
                        if not (bmp[c // 8] >> (c % 8)) & 1:
                            free_used += 1
                            files_hit.add(rn)
                        c += 1
                if free_used:
                    self.F("FEHLER", "BITMAP_FREE", f"{free_used} belegte Cluster ({len(files_hit)} Dateien) sind in der "
                                                    "Belegungstabelle als frei markiert - Windows koennte sie ueberschreiben.")
        # 3) Benutzte Ordner-Verzeichnisblöcke (laut Verzeichnis-Belegung) mit falscher Kennung/Pruefwerten
        dirs = [e for e in trusted if e.isdir and e.ialloc is not None and e.ibmp is not None]
        if len(dirs) <= 30000 or getattr(self, "_deep", False):
            bad_blocks, bad_dirs = 0, 0
            for k, e in enumerate(dirs):
                isz = self.index_size(e)
                if k % 200 == 0:
                    log.progress(f"Pruefe Ordner-Verzeichnisse: {k} / {len(dirs)}")
                if e.ialloc.size > 64 * 1024 * 1024:
                    continue
                rd = StreamReader(self, e.ialloc)
                data = b"".join(rd.chunks())
                if rd.bad or rd.invalid:
                    continue
                hit = False
                for i in range(len(data) // isz):
                    if i // 8 >= len(e.ibmp) or not (e.ibmp[i // 8] >> (i % 8)) & 1:
                        continue
                    blk = data[i * isz:(i + 1) * isz]
                    if blk[:4] != b"INDX":
                        bad_blocks += 1
                        hit = True
                        continue
                    _, torn, broken = apply_fixup(blk)
                    if torn or broken:
                        bad_blocks += 1
                        hit = True
                bad_dirs += hit
            if bad_blocks:
                self.F("FEHLER", "IDX_BROKEN", f"{bad_blocks} benutzte Verzeichnisbloecke in {bad_dirs} Ordnern sind "
                                               "beschaedigt (Windows zeigt dort Dateien evtl. nicht an).")
        # 4) $UpCase und $AttrDef: Merkmale, die bei jeder Windows-Version gleich sind
        def data_of(rn):
            e = ents.get(rn)
            if e is None or "" not in e.streams or rn in self.deep_recs:
                return None
            rd = StreamReader(self, e.streams[""])
            d = b"".join(rd.chunks())
            return None if (rd.bad or rd.invalid) else d
        up = data_of(10)
        if up is not None:
            ok = len(up) == 131072 and all(u16(up, 2 * c) == c - 32 for c in range(ord("a"), ord("z") + 1))
            if not ok:
                self.F("FEHLER", "UPCASE_BAD", "Die Gross-/Kleinschreibungstabelle ($UpCase) ist beschaedigt - "
                                               "Windows kann Dateinamen dann nicht richtig vergleichen.")
        ad = data_of(4)
        if ad is not None:
            ok = len(ad) >= 0xA0 and ad[:42] == "$STANDARD_INFORMATION".encode("utf-16-le") and u32(ad, 0x80) == 0x10
            if not ok:
                self.F("FEHLER", "ATTRDEF_BAD", "Die Attribut-Definitionen ($AttrDef) sind beschaedigt - Windows kann "
                                                "das Laufwerk dann evtl. nicht oeffnen.")

    # ---- Analyse ----
    def analyse(self):
        self.recover_names()
        ents = self.entries
        e3 = ents.get(3)
        if e3 and e3.volflags is not None and e3.volflags & 0x0001:
            self.F("WARNUNG", "VOL_DIRTY", "Volume ist als 'dirty' (nicht sauber getrennt) markiert.")
        e2 = ents.get(2)
        if e2 and "" in e2.streams:
            st = e2.streams[""]
            if not st.resident and st.runs():
                l = st.runs()[0][2]
                head = self.img.read(self.lcn_off(l), 4) if l is not None else b"\xff\xff\xff\xff"
                if head == b"\xff\xff\xff\xff":
                    pass        # leer / bereits zurueckgesetzt
                elif head in (b"RSTR", b"CHKD"):
                    pass        # Journal vorhanden = normal, kein Befund
                else:
                    self.F("FEHLER", "LOGFILE_BAD", "$LogFile ist beschaedigt.", "$LogFile zuruecksetzen (wie ntfsfix)")
        sys_missing = [i for i in range(12) if i not in ents or not ents[i].inuse]
        self.sys_missing = sys_missing
        if sys_missing:
            self.F("FEHLER", "SYS_MISSING", "Systemeintraege fehlen oder sind beschaedigt: " +
                   ", ".join(str(i) for i in sys_missing))
        root = ents.get(ROOT_REC)
        if not root or not root.isdir:
            self.F("FEHLER", "ROOT", "Stammverzeichnis (Eintrag 5) fehlt oder ist beschaedigt. "
                                     "Dateien werden trotzdem ueber ihre Ordnerverweise zugeordnet.")
        files = dirs = deleted = orphans = comp = enc = ads = badruns = 0
        nall = len(ents)
        for k, (rn, e) in enumerate(ents.items()):
            if k % 10000 == 0:
                self.log.progress(f"Pruefe Dateien und Ordner auf Fehler: {k} / {nall}")
            if rn < SYSTEM_RECORDS:
                continue
            if not e.inuse:
                if e.names:
                    deleted += 1
                continue
            if e.isdir:
                dirs += 1
            else:
                files += 1
            nm = e.best_name()
            if nm:
                par = ents.get(nm[0])
                if nm[0] not in (ROOT_REC, EXTEND_REC) and (not par or not par.inuse or not par.isdir or (par.seq and nm[1] and par.seq != nm[1])):
                    orphans += 1
            for sname, st in e.streams.items():
                if sname:
                    ads += 1
                if st.compressed:
                    comp += 1
                if st.encrypted:
                    enc += 1
                if not st.runs_ok or any(l is not None and (l < 0 or l + n > self.boot["clusters"]) for v, n, l in st.runs()):
                    badruns += 1
        self.integrity_checks()
        try:
            d = diagnose(self, self.log)
            self.diag = d
            if d["gap"] is not None and d["used"] and d["gap"] > max(1 << 30, d["used"] * 0.2):
                self.F("WARNUNG", "UNASSIGNED", f"{human(d['gap'])} belegter Platz gehoeren zu keiner gefundenen Datei "
                                                f"(belegt {human(d['used'])}, zugeordnet {human(d['used'] - d['gap'])}). "
                                                "Gruendliche Suche versuchen.")
            wof = d["reparse"].get(REPARSE_NAMES[0x80000017], 0)
            if wof:
                self.F("WARNUNG", "WOF", f"{wof} Dateien sind von Windows komprimiert (CompactOS/WOF) - ihr Inhalt "
                                         "steckt in einem Zusatz-Datenstrom.")
            cloud = sum(n for k, n in d["reparse"].items() if "Cloud" in k)
            if cloud:
                self.F("INFO", "CLOUD", f"{cloud} Dateien sind OneDrive-/Cloud-Platzhalter - ihr Inhalt liegt evtl. nur in der Cloud.")
        except Exception as ex_:
            self.log(f"  (Diagnose nicht moeglich: {ex_})")
        self.stats = dict(files=files, dirs=dirs, deleted=deleted, orphans=orphans,
                          compressed=comp, encrypted=enc, ads=ads, badruns=badruns)
        if orphans:
            self.F("WARNUNG", "ORPHANS", f"{orphans} Dateien/Ordner haben keinen gueltigen uebergeordneten Ordner. "
                                         "Sie landen beim Retten in '_verwaist'.")
        if badruns:
            self.F("FEHLER", "BAD_RUNS", f"{badruns} Datenstroeme haben ungueltige Clusterverweise; "
                                         "betroffene Teile werden als Nullen geschrieben.")
        if enc:
            self.F("INFO", "EFS", f"{enc} Dateien sind EFS-verschluesselt und werden nur verschluesselt gesichert.")
        return self.findings


# --------------------------------------------------------------------------
# Datenstroeme lesen
# --------------------------------------------------------------------------

class StreamReader:
    def __init__(self, vol, st):
        self.vol, self.st = vol, st
        self.bad = 0          # Bytes aus unlesbaren Bereichen
        self.invalid = 0      # Bytes mit ungueltigen Verweisen
        self.decomp_err = 0

    def _read_clusters(self, lcn, count):
        v = self.vol
        if lcn is None:
            return bytes(count * v.cs)
        if lcn < 0 or lcn + count > v.boot["clusters"] + 1:
            self.invalid += count * v.cs
            return bytes(count * v.cs)
        off = v.lcn_off(lcn)
        n = count * v.cs
        data = v.img.read(off, n)
        self.bad += v.img.bad_bytes(off, n)      # erst NACH dem Lesen: zaehlt auch eben entdeckte Lesefehler
        return data

    def chunks(self):
        st, v = self.st, self.vol
        size = st.size
        if st.resident:
            yield st.first.value[:size]
            return
        runs = st.runs()
        if st.compressed and st.first.cu:
            yield from self._compressed(runs, size)
            return
        init = min(st.first.init, size)
        written = 0
        cs = v.cs
        for vcn, length, lcn in runs:
            start = vcn * cs
            if start > written:          # Luecke in der Runliste
                gap = min(start, size) - written
                while gap > 0:
                    k = min(gap, CHUNK)
                    yield bytes(k)
                    written += k
                    gap -= k
            if written >= size:
                break
            done = 0
            if start < written:          # ueberlappender Lauf (beschaedigte Runliste): nicht doppelt schreiben
                skip = -(-(written - start) // cs)
                self.invalid += min(skip, length) * cs
                if skip >= length:
                    continue
                done = skip
            while done < length and written < size:
                take = min(length - done, max(1, CHUNK // cs))
                want = min(take * cs, size - written)
                if lcn is None or written >= init:
                    data = bytes(want)
                else:
                    data = self._read_clusters(lcn + done, take)[:want]
                    if written + want > init:
                        keep = init - written
                        data = data[:keep] + bytes(want - keep)
                yield data
                written += want
                done += take
        while written < size:
            k = min(size - written, CHUNK)
            yield bytes(k)
            written += k

    def _compressed(self, runs, size):
        init = min(self.st.first.init, size)
        cs = self.vol.cs
        unit = 1 << self.st.first.cu
        ubytes = unit * cs
        # vcn -> (lcn oder None) als Segmente
        starts = [r[0] for r in runs]
        written = 0
        u = 0
        while written < size:
            v0, v1 = u * unit, (u + 1) * unit
            segs = []
            vcn = v0
            while vcn < v1:
                i = bisect.bisect_right(starts, vcn) - 1
                if i < 0 or vcn >= runs[i][0] + runs[i][1]:
                    nxt = next((s for s in starts if s > vcn), v1)
                    cnt = min(nxt, v1) - vcn
                    segs.append((None, cnt))
                else:
                    rv, rl, rlcn = runs[i]
                    cnt = min(rv + rl, v1) - vcn
                    segs.append((None if rlcn is None else rlcn + (vcn - rv), cnt))
                vcn += cnt
            alloc = [(l, c) for l, c in segs if l is not None]
            if not alloc:
                data = bytes(ubytes)
            elif sum(c for _, c in alloc) == unit:
                data = b"".join(self._read_clusters(l, c) for l, c in alloc)
            else:
                comp = b"".join(self._read_clusters(l, c) for l, c in alloc)
                try:
                    data = lznt1_decompress(comp, ubytes)
                except (ValueError, IndexError, struct.error):
                    self.decomp_err += 1
                    data = bytes(ubytes)
            take = min(ubytes, size - written)
            data = data[:take]
            if written + take > init:            # hinter der gueltigen Laenge stehen per Definition Nullen
                keep = max(0, init - written)
                data = data[:keep] + bytes(take - keep)
            yield data
            written += take
            u += 1


# --------------------------------------------------------------------------
# Vorschau: Datei-Anfang lesen (nur lesend) und Typ erkennen
# --------------------------------------------------------------------------

FILE_SIGS = [
    (b"\x89PNG\r\n\x1a\n", "PNG-Bild"), (b"\xff\xd8\xff", "JPEG-Bild"), (b"GIF8", "GIF-Bild"),
    (b"BM", "BMP-Bild"), (b"%PDF", "PDF-Dokument"), (b"PK\x03\x04", "ZIP-Archiv / Office-Dokument (docx, xlsx, pptx)"),
    (b"\xd0\xcf\x11\xe0", "altes Office-Dokument (doc, xls, ppt)"), (b"Rar!", "RAR-Archiv"),
    (b"7z\xbc\xaf", "7-Zip-Archiv"), (b"\x1f\x8b", "GZIP-Archiv"), (b"ID3", "MP3-Audio"),
    (b"OggS", "OGG-Audio/Video"), (b"fLaC", "FLAC-Audio"), (b"RIFF", "RIFF (WAV/AVI/WebP)"),
    (b"\x1aE\xdf\xa3", "MKV/WebM-Video"), (b"MZ", "Windows-Programm (exe/dll)"),
    (b"SQLite format 3", "SQLite-Datenbank"), (b"II*\x00", "TIFF-Bild"), (b"MM\x00*", "TIFF-Bild"),
]
TEXT_EXT = {".txt", ".csv", ".log", ".ini", ".cfg", ".conf", ".xml", ".json", ".html", ".htm", ".md", ".py",
            ".js", ".css", ".bat", ".cmd", ".ps1", ".sh", ".c", ".h", ".cpp", ".java", ".yml", ".yaml", ".sql",
            ".reg", ".inf", ".nfo", ".srt", ".tex", ".rtf", ".lua", ".cs", ".php"}


def file_type(head, name=""):
    if len(head) >= 12 and head[4:8] == b"ftyp":
        return "MP4/MOV-Video oder HEIC-Bild"
    for sig, t in FILE_SIGS:
        if head.startswith(sig):
            return t
    if head and head.count(0) == len(head):
        return "nur Nullen - Inhalt fehlt oder ist ueberschrieben"
    ext = os.path.splitext(name)[1].lower()
    if ext in TEXT_EXT:
        return "Textdatei"
    try:
        head[:4096].decode("utf-8")
        return "Textdatei"
    except UnicodeDecodeError:
        pass
    return "unbekannter Typ"


# Dateiendung -> akzeptierte Anfaenge (fuer die Pruefung geloeschter Dateien). Nur eindeutige Faelle - ein
# falsches "passt nicht" (rot) ist schlimmer als keins, im Zweifel die Endung weglassen.
HEAD_SIG = {".jpg": (b"\xff\xd8\xff",), ".jpeg": (b"\xff\xd8\xff",), ".png": (b"\x89PNG",), ".gif": (b"GIF8",),
            ".pdf": (b"%PDF",), ".zip": (b"PK",), ".docx": (b"PK",), ".xlsx": (b"PK",), ".pptx": (b"PK",),
            ".odt": (b"PK",), ".ods": (b"PK",), ".7z": (b"7z\xbc\xaf",), ".rar": (b"Rar!",),
            ".doc": (b"\xd0\xcf\x11\xe0", b"{\\rtf", b"<", b"PK"), ".xls": (b"\xd0\xcf\x11\xe0", b"{\\rtf", b"<", b"PK"),
            ".ppt": (b"\xd0\xcf\x11\xe0", b"{\\rtf", b"<", b"PK"), ".mp3": (b"ID3",), ".flac": (b"fLaC",),
            ".gz": (b"\x1f\x8b",), ".exe": (b"MZ",), ".dll": (b"MZ",)}
HEAD_CHECK_MAX = 20000          # hoechstens so viele Lesezugriffe (je 1 Cluster/Block) pro Dateiliste
TXT_FREE = "Bereich noch frei - Inhalt wahrscheinlich noch da"
TXT_PLAUSIBLE = "Bereich frei, Anfang gelesen und plausibel - Inhalt wahrscheinlich noch da"
HEAD_WHY = {"nullen": "Anfang enthaelt nur Nullen - Inhalt sehr wahrscheinlich geloescht (SSD/TRIM) oder ueberschrieben",
            "fremd": "Anfang passt nicht zur Dateiendung - dort steht vermutlich inzwischen anderer Inhalt"}


def head_verdict(head, name):
    """Gelesener Anfang einer geloeschten Datei: 'nullen', 'fremd' oder '' (plausibel bzw. nicht pruefbar)."""
    if not head:
        return ""
    if head.count(0) == len(head):
        return "nullen"
    ext = os.path.splitext(name)[1].lower()
    sig = HEAD_SIG.get(ext)
    if sig is None:
        return ""
    h = head[3:] if head.startswith(b"\xef\xbb\xbf") else head          # UTF-8-BOM, Leerraum vor HTML/RTF
    if head.startswith(sig) or h.lstrip(b" \t\r\n").startswith(sig):
        return ""
    if ext == ".mp3" and len(head) > 1 and head[0] == 0xFF and head[1] & 0xE0 == 0xE0:
        return ""                                                         # MP3 ohne ID3: gleich ein Frame
    if ext == ".pdf" and b"%PDF" in head[:1024]:
        return ""                                                         # PDF darf Vorspann haben
    return "fremd"


def head_result(state, note, verdict):
    """Neuer (zustand, hinweis) nach der Pruefung des Anfangs."""
    if verdict:
        return verdict, "; ".join(x for x in (note.replace(TXT_FREE, "Bereich noch frei"), HEAD_WHY[verdict]) if x)
    return state, (note.replace(TXT_FREE, TXT_PLAUSIBLE) if state == "intakt" else note)


def salvage_zip(data):
    """Rettet alle unbeschaedigten Eintraege eines ZIP/Office-Archivs in ein neues Archiv.
    Arbeitet ueber die lokalen Kopfdaten - braucht das Inhaltsverzeichnis am Ende nicht.
    Jeder Eintrag wird nur uebernommen, wenn seine CRC-Pruefsumme stimmt (eindeutig).
    Rueckgabe: (neue_bytes, gerettete_namen, beschaedigte_namen)."""
    import zipfile
    import io
    out = io.BytesIO()
    saved, bad, seen = [], [], set()
    pos = 0
    central = {}
    try:   # Inhaltsverzeichnis, falls noch lesbar: massgebliche Pruefsummen/Groessen
        for zi in zipfile.ZipFile(io.BytesIO(data)).infolist():
            central[zi.filename] = (zi.CRC, zi.file_size)
    except Exception:
        central = {}
    with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as zo:
        while True:
            i = data.find(b"PK\x03\x04", pos)
            if i < 0 or i + 30 > len(data):
                break
            flags, method = u16(data, i + 6), u16(data, i + 8)
            crc, csize, usize = u32(data, i + 14), u32(data, i + 18), u32(data, i + 22)
            nlen, xlen = u16(data, i + 26), u16(data, i + 28)
            name = data[i + 30:i + 30 + nlen].decode("utf-8" if flags & 0x800 else "cp437", "replace")
            start = i + 30 + nlen + xlen
            if flags & 8 and csize == 0:         # Groesse steht erst hinter den Daten
                j = data.find(b"PK\x07\x08", start)
                if j < 0:
                    bad.append(name)
                    pos = i + 4
                    continue
                crc, csize, usize = u32(data, j + 4), u32(data, j + 8), u32(data, j + 12)
            raw = data[start:start + csize]
            pos = max(i + 4, start + csize)
            if not name or name in seen:
                continue
            if name in central and (central[name][0] != crc or central[name][1] != usize):
                bad.append(name + " (Kopfdaten passen nicht zum Verzeichnis)")
                continue
            if usize == 0 and crc == 0 and not name.endswith("/"):
                nxt = data[start + csize:start + csize + 4]
                if nxt and nxt not in (b"PK\x03\x04", b"PK\x01\x02", b"PK\x05\x06", b"PK\x07\x08"):
                    bad.append(name + " (Kopfdaten zerstoert)")
                    continue
            if flags & 1:
                bad.append(name + " (verschluesselt - nicht pruefbar)")
                continue
            if 0xFFFFFFFF in (csize, usize):
                bad.append(name + " (ZIP64 - zu gross fuer diese Pruefung)")
                continue
            try:
                if method == 0:
                    content = raw
                elif method == 8:
                    content = zlib.decompressobj(-15).decompress(raw, usize + 1)     # nie mehr als angegeben
                else:
                    bad.append(name + " (Verfahren nicht unterstuetzt)")
                    continue
                if (zlib.crc32(content) & 0xFFFFFFFF) != crc or len(content) != usize:
                    raise ValueError("Pruefsumme")
            except Exception:
                bad.append(name)
                continue
            seen.add(name)
            name_ok = all(ord(ch) >= 32 and ch != "\ufffd" for ch in name) and (not central or name in central)
            if not name_ok:   # Inhalt geprueft heil, aber Name beschaedigt -> deutlich markiert ablegen
                clean = "".join(ch if ord(ch) >= 32 and ch != "\ufffd" else "_" for ch in name).strip("/") or "datei"
                name = f"_name_beschaedigt/{len(saved) + 1:03d}_{clean.replace('/', '_')}"
            if name.endswith("/") and not content:
                zo.writestr(zipfile.ZipInfo(name), b"")
            else:
                zo.writestr(name, content)
            saved.append(name)
    return out.getvalue(), saved, bad


def read_head(vol, entry, limit):
    """Liest hoechstens 'limit' Bytes vom Anfang des Hauptdatenstroms (nur lesend)."""
    st = entry.streams.get("")
    if st is None:
        return b"", None
    rd = StreamReader(vol, st)
    out = bytearray()
    for ch in rd.chunks():
        out += ch
        if len(out) >= limit:
            break
    return bytes(out[:limit]), rd


# --------------------------------------------------------------------------
# Dateien retten
# --------------------------------------------------------------------------

BAD_CHARS = set('/\x00')


WIN_RESERVED = {"CON", "PRN", "AUX", "NUL"} | {f"COM{i}" for i in range(1, 10)} | {f"LPT{i}" for i in range(1, 10)}


def safe_name(name, windows_safe):
    out = []
    for ch in name:
        if ch in BAD_CHARS or ord(ch) < 32 or (windows_safe and ch in '<>:"\\|?*'):
            out.append("_")
        else:
            out.append(ch)
    s = "".join(out).strip() or "_unbenannt"
    if windows_safe:
        s = s.rstrip(". ") or "_unbenannt"
        if s.split(".")[0].upper() in WIN_RESERVED:
            s = "_" + s
    if s in (".", ".."):
        s = "_" + s
    while len(s.encode("utf-8")) > 240:
        s = s[:-1]
    return s


class Extractor:
    def __init__(self, vol, outdir, log, deleted=False, ads=False, system=False, windows_safe=True):
        self.vol, self.out, self.log = vol, outdir, log
        self.deleted, self.ads, self.system, self.ws = deleted, ads, system, windows_safe
        self.dirpath = {ROOT_REC: ""}
        self.used = set()
        self.rows = []
        self._relcache = {}
        self._extracache = {}
        self.write_time = 0.0
        self.fail_reasons = {}
        self.disk_full = False

    def _is_system(self, e):
        if e.recno < SYSTEM_RECORDS:
            return True
        seen = set()
        cur = e
        while cur:
            nm = cur.best_name()
            if not nm or nm[0] in seen:
                return False
            if nm[0] == EXTEND_REC:
                return True
            if nm[0] == ROOT_REC:
                return nm[2].startswith("$") and cur.recno < 64
            seen.add(nm[0])
            cur = self.vol.entries.get(nm[0])
        return False

    def _unique(self, rel, recno):
        key = rel.lower() if self.ws else rel
        if key not in self.used:
            self.used.add(key)
            return rel
        base, ext = os.path.splitext(rel)
        k = 1
        while True:
            cand = f"{base}~{recno}{'_' + str(k) if k > 1 else ''}{ext}"
            key = cand.lower() if self.ws else cand
            if key not in self.used:
                self.used.add(key)
                return cand
            k += 1

    def resolve_dir(self, recno, want_deleted):
        """Relativer Pfad fuer einen Ordner (mit Schleifen- und Luecken-Erkennung).
        Getrennter Zwischenspeicher je nach 'geloeschte mit beruecksichtigen' (Ergebnis haengt davon ab)."""
        if not hasattr(self, "_dirpath_del"):
            self._dirpath_del = {ROOT_REC: ""}
        dirpath = self._dirpath_del if want_deleted else self.dirpath
        if recno in dirpath:
            return dirpath[recno]
        own = self.vol.entries.get(recno)
        if want_deleted and (own is None or own.inuse):
            return self.resolve_dir(recno, False)      # bestehender Ordner: immer derselbe (normale) Pfad
        ents = self.vol.entries
        chain = []
        cur = recno
        seen = set()
        prefix = None
        while True:
            if cur in dirpath:
                prefix = dirpath[cur]
                break
            ce = ents.get(cur)
            if dirpath is not self.dirpath and cur != recno and ce is not None and ce.inuse and ce.isdir:
                prefix = self.resolve_dir(cur, False)    # bestehender Elternordner: normaler Pfad
                break
            if cur in seen:
                prefix = os.path.join("_verwaist", "_schleife")
                break
            seen.add(cur)
            e = ents.get(cur)
            if cur == ROOT_REC:
                prefix = ""
                break
            if e is None or not e.names:
                prefix = os.path.join("_verwaist", f"ordner_{cur}")
                break
            if (not e.inuse) and not want_deleted:
                prefix = os.path.join("_verwaist", f"ordner_{cur}")
                break
            chain.append(e)
            nm = e.best_name()
            cur = nm[0]
            if cur == ROOT_REC:
                prefix = ""
                break
            pe = ents.get(cur)
            if pe is not None and self._parent_reused(pe, nm[1], e.inuse):
                prefix = os.path.join("_verwaist", f"ordner_{cur}_frueher")
                break
        path = prefix
        for e in reversed(chain):
            if e.recno in dirpath:
                path = dirpath[e.recno]
                continue
            nm = e.best_name()
            rel = os.path.join(path, safe_name(nm[2], self.ws))
            rel = self._unique(rel, e.recno)
            dirpath[e.recno] = rel
            path = rel
        if recno not in dirpath:
            dirpath[recno] = path
        return dirpath[recno]

    @staticmethod
    def _parent_reused(pe, ref_seq, child_inuse):
        """True, wenn der Eltern-Eintrag inzwischen einem ANDEREN Ordner gehoert (Sequenznummer passt nicht).
        Beim Loeschen erhoeht NTFS die Sequenznummer um 1 - ein mitgeloeschter Ordner ist also seq+1."""
        if not pe.seq or not ref_seq:
            return False
        if pe.inuse:
            return pe.seq != ref_seq
        return pe.seq not in (ref_seq, (ref_seq + 1) & 0xFFFF)

    def name_path(self, e, nm):
        par = nm[0]
        pe = self.vol.entries.get(par)
        if par == ROOT_REC:
            parent = self.resolve_dir(ROOT_REC, False)
        elif pe is None or not pe.isdir:
            parent = os.path.join("_verwaist", f"ordner_{par}")
        elif self._parent_reused(pe, nm[1], e.inuse):
            parent = os.path.join("_verwaist", f"ordner_{par}_frueher")
        else:
            parent = self.resolve_dir(par, not e.inuse)
        return self._unique(os.path.join(parent, safe_name(nm[2], self.ws)), e.recno)

    def file_path(self, e):
        nm = e.best_name()
        if e.isdir:
            return self.resolve_dir(e.recno, not e.inuse)
        return self.name_path(e, nm)

    def extra_rel(self, e, nm):
        """Zielpfad eines weiteren Namens (Hardlink) - einmal festgelegt, danach immer gleich."""
        key = (e.recno, nm[0], nm[2])
        if key not in self._extracache:
            r = self.name_path(e, nm)
            self._extracache[key] = os.path.join("_geloescht", r) if not e.inuse else r
        return self._extracache[key]

    def extra_names(self, e):
        """Weitere Namen derselben Datei (Hardlinks) - ohne DOS-Kurznamen und Doppelte."""
        best = e.best_name()
        seen = {(best[0], best[2].lower())}
        out = []
        for nm in e.names:
            if nm[3] == 2 or (nm[0], nm[2].lower()) in seen:
                continue
            seen.add((nm[0], nm[2].lower()))
            out.append(nm)
        return out

    def candidates(self):
        ents = self.vol.entries
        todo = []
        for k, rn in enumerate(sorted(ents)):
            if k % 20000 == 0:
                self.log.progress(f"Eintraege auswaehlen: {k} / {len(ents)}")
            e = ents[rn]
            if not e.names:
                continue
            if e.inuse is False and not self.deleted:
                continue
            if not self.system and self._is_system(e):
                continue
            todo.append(e)
        return todo

    def rel_of(self, e):
        """Zielpfad (relativ) eines Eintrags - ohne etwas zu schreiben."""
        if e.recno in self._relcache:
            return self._relcache[e.recno]
        try:
            rel = self.file_path(e)
        except Exception:
            rel = os.path.join("_verwaist", f"datei_{e.recno}")
        if not e.inuse:
            rel = os.path.join("_geloescht", rel)
        self._relcache[e.recno] = rel
        return rel

    def listing(self):
        """Alle gefundenen Eintraege fuer Anzeige/Auswahl: Liste von dicts. Schreibt nichts."""
        todo = self.candidates()
        for k, e in enumerate(todo):
            if k % 5000 == 0:
                self.log.progress(f"Ordnerpfade bestimmen: {k} / {len(todo)}")
            if e.isdir and e.inuse:
                self.resolve_dir(e.recno, False)
        out = []
        for k, e in enumerate(todo):
            if k % 5000 == 0:
                self.log.progress(f"Dateiliste erstellen: {k} / {len(todo)}")
            st = e.streams.get("")
            notes = []
            if e.torn or e.broken:
                notes.append("MFT-Eintrag beschaedigt")
            if e.from_index:
                notes.append("nur Name bekannt")
            if st is not None and not st.resident:
                bad = sum(self.vol.img.bad_bytes(self.vol.lcn_off(l), n * self.vol.cs)
                          for v, n, l in st.runs() if l is not None) if self.vol.img.bad else 0
                if bad:
                    notes.append(f"{human(bad)} unlesbar")
            if st is not None and st.encrypted:
                notes.append("verschluesselt")
            if e.recno in self.vol.crosslinked:
                notes.append("teilt Speicher mit anderer Datei")
            t = self._times(e)
            state = ""
            if not e.isdir:
                if notes and any(x for x in notes if "unlesbar" in x or "beschaedigt" in x or "teilt Speicher" in x):
                    state = "kaputt"
                elif not e.inuse:
                    state, why = self.vol.deleted_file_state(e)
                    if why:
                        notes.append(why)
                else:
                    state = "ok"
                for nm2 in self.extra_names(e):
                    rel2 = self.extra_rel(e, nm2)
                    out.append({"rec": e.recno, "rel": rel2, "isdir": False,
                                "size": 0 if st is None else st.size, "deleted": not e.inuse,
                                "mtime": t[1] if t else None, "state": state,
                                "note": "; ".join(notes + [f"zweiter Name von {self.rel_of(e)}"])})
            out.append({"rec": e.recno, "rel": self.rel_of(e), "isdir": e.isdir,
                        "size": 0 if e.isdir or st is None else st.size,
                        "deleted": not e.inuse, "mtime": t[1] if t else None,
                        "note": "; ".join(notes), "state": state})
        self._check_deleted_heads(out)
        return out

    def _check_deleted_heads(self, rows):
        """Liest bei geloeschten Dateien mit freiem Bereich den ersten Cluster: nur Nullen (TRIM) oder ein
        Anfang, der nicht zur Dateiendung passt, heisst 'Inhalt nicht mehr da'. Begrenzt, nach Lage sortiert,
        abbrechbar. Zeilen mit derselben MFT-Nr (Hardlinks) bekommen dasselbe Ergebnis."""
        vol, todo = self.vol, {}
        for it in rows:
            if it.get("state") not in ("intakt", "teilweise") or not it["deleted"] or it["isdir"]:
                continue
            e = vol.entries.get(it["rec"])
            st = e.streams.get("") if e is not None else None
            if st is None or st.resident or st.compressed or st.encrypted or st.size <= 0:
                continue
            runs = vol._data_runs(st)
            first = next((l for v, n, l in st.runs() if v == 0 and l is not None), None)
            if first is None or not runs or runs[0][0] != first or bits_set(vol.cluster_bitmap(), first, 1):
                continue                          # erster Cluster fehlt (Luecke) oder ist neu belegt
            todo.setdefault(it["rec"], (first, min(vol.cs, st.size), []))[2].append(it)
        order = sorted(todo.values(), key=lambda x: x[0])
        for k, (lcn, n, its) in enumerate(order):
            if k % 500 == 0:
                self.log.progress(f"Geloeschte Dateien pruefen (Anfang lesen): {k} / {len(order)}")
            self.log.check()
            if k >= HEAD_CHECK_MAX:
                for it in its:
                    it["note"] += " (Inhalt nicht gelesen)"
                continue
            off = vol.lcn_off(lcn)
            head = vol.img.read(off, n)
            if vol.img.bad and vol.img.bad_bytes(off, n):
                continue
            verdict = head_verdict(head, its[0]["rel"])
            for it in its:
                it["state"], it["note"] = head_result(it["state"], it["note"], verdict)

    def run(self, only=None):
        """only: Menge relativer Pfade (Dateien oder Ordner); None = alles."""
        vol, log = self.vol, self.log
        todo = self.candidates()
        for k, e in enumerate(todo):
            if k % 5000 == 0:
                log.progress(f"Zielpfade bestimmen: {k} / {len(todo)}")
            self.rel_of(e)
        if only:
            pref = [os.path.normpath(p) for p in only]

            def wanted(e):
                rels = [self.rel_of(e)]
                if not e.isdir:
                    rels += [self.extra_rel(e, nm) for nm in self.extra_names(e)]
                for r in map(os.path.normpath, rels):
                    if any(r == p or r.startswith(p + os.sep) or p.startswith(r + os.sep) for p in pref):
                        return True
                return False
            todo = [e for e in todo if wanted(e)]
        # Dateien in der Reihenfolge ihres Speicherorts lesen: auf Festplatten (HDD) spart das
        # unzaehlige Kopfspruenge. Ordner zuerst, dann kleine Dateien ohne eigenen Bereich, dann nach Cluster.
        def phys(e):
            if e.isdir:
                return (0, 0)
            st = e.streams.get("")
            if st is None or st.resident:
                return (1, e.recno)
            first = next((l for v, n, l in st.runs() if l is not None), None)
            return (2, first if first is not None else 0)
        if getattr(self, "phys_order", True):
            todo.sort(key=phys)
        total_bytes = sum(e.streams[""].size for e in todo if not e.isdir and "" in e.streams)
        free = shutil.disk_usage(self.out).free
        log(f"  {len(todo)} Eintraege, ca. {human(total_bytes)} zu schreiben, frei im Ziel: {human(free)}")
        if total_bytes > free:
            log("  WARNUNG: Im Zielordner ist nicht genug Platz! Es wird geschrieben, bis der Platz ausgeht.")
        # Ordner zuerst
        for e in todo:
            if e.isdir and e.inuse:
                self.resolve_dir(e.recno, False)
        done_bytes = 0
        stats = {"ok": 0, "unvollstaendig": 0, "fehler": 0, "verloren": 0, "ordner": 0}
        t0 = time.time()
        for idx, e in enumerate(todo):
            if self.disk_full:
                log("  ABBRUCH: Das Ziel ist voll - weitere Dateien wuerden alle scheitern.")
                break
            rel = self.rel_of(e)
            full = long_path(os.path.join(self.out, rel))
            times = self._times(e)
            if e.isdir:
                try:
                    os.makedirs(full, exist_ok=True)
                except OSError as ex_:
                    import errno
                    if ex_.errno == errno.ENOSPC:
                        self.disk_full = True
                        self.fail_reasons["Ziel voll"] = self.fail_reasons.get("Ziel voll", 0) + 1
                    continue
                self.rows.append((e.recno, rel + "/", "Ordner", 0, "ok", ""))
                stats["ordner"] += 1
                continue
            try:
                os.makedirs(os.path.dirname(full) or self.out, exist_ok=True)
            except OSError as ex_:
                import errno
                why = "Ziel voll" if ex_.errno == errno.ENOSPC else f"Ordner nicht anlegbar: {ex_.strerror}"
                self.fail_reasons[why] = self.fail_reasons.get(why, 0) + 1
                self.disk_full = self.disk_full or ex_.errno == errno.ENOSPC
                self.rows.append((e.recno, rel, "Datei", 0, "fehler", why))
                continue
            self._cur_label = rel
            if time.time() - log._last >= 0.3:
                self._cur_label = f"Sichere Datei {idx + 1} von {len(todo)}: {rel}"
                log.progress(self._cur_label)
            streams = [("", e.streams.get(""))]
            if self.ads:
                streams += [(n, s) for n, s in e.streams.items() if n]
            for sname, st in streams:
                target = full if not sname else f"{full}__ADS_{safe_name(sname, self.ws)}"
                status, note, size = self._write_stream(e, st, target)
                if status == "ok" and e.torn:
                    status, note = "unvollstaendig", "MFT-Eintrag zerrissen; Inhalt pruefen"
                if not e.inuse:
                    note = ("geloescht; Inhalt evtl. ueberschrieben. " + note).strip()
                stats[status if status in stats else "fehler"] += 1
                self.rows.append((e.recno, rel + (f":{sname}" if sname else ""), "Datei", size, status, note))
                done_bytes += size
                if times:
                    try:
                        os.utime(target, (times[0], times[1]))
                    except OSError:
                        pass
                if not sname and status != "fehler":
                    for nm2 in self.extra_names(e):      # weitere Namen derselben Datei (Hardlinks)
                        rel2 = self.extra_rel(e, nm2)
                        full2 = long_path(os.path.join(self.out, rel2))
                        try:
                            os.makedirs(os.path.dirname(full2) or self.out, exist_ok=True)
                            os.link(target, full2)
                        except OSError:
                            try:
                                shutil.copy2(target, full2)
                            except OSError:
                                continue
                        self.rows.append((e.recno, rel2, "Datei", size, status,
                                          f"zweiter Name derselben Datei (Hardlink) - siehe {rel}"))
            if time.time() - log._last >= 0.3:
                el = time.time() - t0
                rate = done_bytes / el if el > 0 else 0
                log.progress(f"Sichere Datei {idx + 1} von {len(todo)}  ({human(done_bytes)} / {human(total_bytes)}, "
                             f"{human(rate)}/s):  {rel}")
        log.end_progress()
        el = time.time() - t0
        self.speed = (done_bytes, el, vol.img.read_time, self.write_time, len(todo))
        self.total_bytes = total_bytes
        # Ordnerzeiten am Ende setzen
        for e in todo:
            dp = self.dirpath if e.inuse else getattr(self, "_dirpath_del", {})
            if e.isdir and e.recno in dp:
                t = self._times(e)
                p = os.path.join(self.out, ("" if e.inuse else "_geloescht"), dp[e.recno])
                if t and os.path.isdir(p):
                    try:
                        os.utime(p, (t[0], t[1]))
                    except OSError:
                        pass
        return stats

    def _times(self, e):
        src = e.si or (e.best_name()[4] if e.best_name() else None)
        if not src:
            return None
        if e.si:
            m, a = ntfs_time(e.si[1]), ntfs_time(e.si[2])
        else:
            m, a = ntfs_time(src[1]), ntfs_time(src[2])
        if m is None:
            return None
        return (a or m, m)

    def _write_stream(self, e, st, target):
        if st is None and e.from_index:
            return ("verloren", "nur Name aus Ordner-Index bekannt, Inhalt nicht auffindbar", 0)
        if st is None:
            open(target, "wb").close()
            return ("ok" if not e.broken else "unvollstaendig",
                    "" if not e.broken else "kein Datenattribut lesbar", 0)
        rd = StreamReader(self.vol, st)
        size = 0
        total = st.size
        only_zero = not e.inuse and not st.resident and total > 0
        label = getattr(self, "_cur_label", "")
        try:
            with open(target, "wb", buffering=1024 * 1024) as f:
                for chunk in rd.chunks():
                    tw = time.perf_counter()
                    f.write(chunk)
                    self.write_time += time.perf_counter() - tw
                    size += len(chunk)
                    if only_zero and chunk.count(0) != len(chunk):
                        only_zero = False
                    if total > CHUNK:
                        self.log.rate(("file", target), f"{label}  -  diese Datei:", size, total)
            self.log._rate.pop(("file", target), None)
        except OSError as ex:
            self.log._rate.pop(("file", target), None)
            import errno
            why = {errno.ENOSPC: "Ziel voll", errno.EFBIG: "Datei zu gross fuer das Ziel-Dateisystem (FAT32?)",
                   errno.ENAMETOOLONG: "Name/Pfad zu lang"}.get(ex.errno, str(ex))
            self.fail_reasons[why] = self.fail_reasons.get(why, 0) + 1
            if ex.errno == errno.ENOSPC:
                self.disk_full = True
            return ("fehler", f"Schreibfehler: {why}", size)
        notes = []
        if rd.bad:
            notes.append(f"{human(rd.bad)} aus unlesbaren Sektoren (Nullen)")
        if rd.invalid:
            notes.append(f"{human(rd.invalid)} mit ungueltigen Clusterverweisen (Nullen)")
        if rd.decomp_err:
            notes.append(f"{rd.decomp_err} komprimierte Bloecke nicht entpackbar")
        if not st.runs_ok:
            notes.append("Runliste beschaedigt, Datei evtl. abgeschnitten")
        if st.head_missing:
            notes.append("Anfang der Datei-Verwaltung fehlt (Erweiterungseintrag verloren) - Groesse/Inhalt unbekannt")
        if e.reparse == 0x80000017:
            notes.append("Windows-komprimiert (CompactOS/WOF) - Inhalt steckt gepackt im Datenstrom WofCompressedData")
        if st.encrypted:
            notes.append("EFS-verschluesselt (Rohdaten)")
        if e.recno in self.vol.crosslinked:
            notes.append("teilt Speicher mit anderer Datei - Inhalt pruefen")
        if only_zero:
            notes.append("Inhalt besteht nur aus Nullen - bei SSDs hat TRIM den Inhalt geloeschter Dateien bereits "
                         "endgueltig entfernt (nicht wiederherstellbar)")
        status = "unvollstaendig" if (only_zero or rd.bad or rd.invalid or rd.decomp_err or not st.runs_ok or st.head_missing
                                      or e.reparse == 0x80000017) else "ok"
        return status, "; ".join(notes), size

    def write_list(self, path):
        with open(path, "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f, delimiter=";")
            w.writerow(["MFT-Nr", "Pfad", "Art", "Groesse", "Status", "Hinweis"])
            w.writerows(self.rows)


# --------------------------------------------------------------------------
# Reparatur (nur auf einer Kopie)
# --------------------------------------------------------------------------

def make_boot_sector(b, part_off, serial=None):
    s = bytearray(512)
    s[0:3] = b"\xEB\x52\x90"
    s[3:11] = b"NTFS    "
    struct.pack_into("<H", s, 0x0B, b["bps"])
    spc = b["spc"]
    s[0x0D] = spc if spc <= 128 else 256 - (spc.bit_length() - 1)
    s[0x15] = 0xF8
    struct.pack_into("<H", s, 0x18, 63)
    struct.pack_into("<H", s, 0x1A, 255)
    struct.pack_into("<I", s, 0x1C, (part_off // b["bps"]) & 0xFFFFFFFF)   # >2 TB: Windows schreibt nur den unteren Teil
    struct.pack_into("<I", s, 0x24, 0x00800080)
    struct.pack_into("<Q", s, 0x28, b["total_sectors"])
    struct.pack_into("<Q", s, 0x30, b["mft_lcn"])
    struct.pack_into("<Q", s, 0x38, b["mirr_lcn"])

    def enc(size):
        if size >= b["cs"]:
            return size // b["cs"]
        return 256 - (size.bit_length() - 1)
    s[0x40] = enc(b["rec_size"])
    s[0x44] = enc(b["idx_size"])
    struct.pack_into("<Q", s, 0x48, serial or int.from_bytes(os.urandom(8), "little"))
    s[510:512] = b"\x55\xaa"
    return bytes(s)


def sparse_copy(src, dst, log):
    img = Image(src)
    size = img.size
    zero = bytes(CHUNK)
    done = 0
    with open(dst, "wb") as fo:
        while done < size:
            d = img.read(done, min(CHUNK, size - done))
            if d == zero[:len(d)]:
                fo.seek(len(d), 1)
            else:
                fo.write(d)
            done += len(d)
            log.progress(f"  Kopiere ... {human(done)} / {human(size)}")
        fo.truncate(size)
    img.close()
    log.end_progress()


# --------------------------------------------------------------------------
# Rueckgaengig-Datei: sichert vor jedem Schreiben die Originalbytes
# --------------------------------------------------------------------------

import hashlib
import json

LAST_UNDO = None
UNDO_MAGIC = b"NTFSRUNDO1\n"


class UndoLog:
    """Datei-Format: Magic, JSON-Kopfzeile, dann Eintraege (offset u64, laenge u32, sha1-neu 20B, Originaldaten)."""

    def __init__(self, path, target, size):
        self.path = path
        self.f = open(path, "wb")
        head = {"ziel": os.path.abspath(target) if not is_device_path(target) else target,
                "groesse": size, "zeit": time.strftime("%Y-%m-%d %H:%M:%S"), "version": VERSION}
        self.f.write(UNDO_MAGIC + json.dumps(head).encode() + b"\n")
        self.count = 0
        self.bytes = 0

    def record(self, off, old, new):
        self.f.write(struct.pack("<QI", off, len(old)) + hashlib.sha1(new).digest() + old)
        self.f.flush()
        os.fsync(self.f.fileno())          # erst gesichert, dann geschrieben
        self.count += 1
        self.bytes += len(old)

    def close(self):
        self.f.close()


def undo_path_for(target):
    stamp = time.strftime("%Y%m%d-%H%M%S")
    if is_device_path(target):
        name = os.path.basename(target.replace("\\", "/").rstrip("/")) or "festplatte"
        return os.path.abspath(f"{name}.rueckgaengig-{stamp}.ntfsundo")
    return f"{target}.rueckgaengig-{stamp}.ntfsundo"


def read_undo(path):
    with open(path, "rb") as f:
        if f.read(len(UNDO_MAGIC)) != UNDO_MAGIC:
            raise RuntimeError("Das ist keine Rueckgaengig-Datei dieses Tools.")
        head = json.loads(f.readline())
        recs = []
        while True:
            h = f.read(32)
            if len(h) < 32:
                break
            off, ln = struct.unpack("<QI", h[:12])
            recs.append((off, h[12:32], f.read(ln)))
    return head, recs


def do_undo(target, undo_file, log, force=False, allow_device=False):
    """Spielt die gesicherten Originalbytes zurueck (in umgekehrter Reihenfolge)."""
    head, recs = read_undo(undo_file)
    if is_device_path(target) and not allow_device:
        raise RuntimeError("Ziel ist eine Festplatte - nur mit ausdruecklicher Freigabe.")
    img = Image(target, writable=True)
    try:
        log(f"Rueckgaengig-Datei vom {head['zeit']}: {len(recs)} Aenderungen fuer {head['ziel']}")
        if img.size != head["groesse"]:
            log(f"  WARNUNG: Groesse passt nicht ({img.size} statt {head['groesse']} Byte) - falsches Ziel?")
            if not force:
                raise RuntimeError("Ziel passt nicht zur Rueckgaengig-Datei.")
        # Bei mehrfach geaenderten Stellen stimmt nur der letzte Stand - das ist normal
        last = {}
        for i, (off, sha, old) in enumerate(recs):
            last[(off, len(old))] = i
        real = [off for i, (off, sha, old) in enumerate(recs)
                if last[(off, len(old))] == i and hashlib.sha1(img.read(off, len(old))).digest() != sha]
        if real:
            log(f"  WARNUNG: {len(real)} Stellen wurden seit der Reparatur nochmals veraendert.")
            if not force:
                raise RuntimeError(f"{len(real)} Stellen wurden seit der Reparatur veraendert (z. B. durch Windows "
                                   "oder ein anderes Tool). Zurueckspielen nur mit 'Trotzdem' / --erzwingen.")
        for off, sha, old in reversed(recs):
            img.write(off, old)
        img.f.flush()
        os.fsync(img.f.fileno())
        log(f"  {len(recs)} Stellen ({human(sum(len(o) for _, _, o in recs))}) auf den Stand vor der Reparatur zurueckgesetzt.")
    finally:
        img.close()


# --------------------------------------------------------------------------
# Partitionstabelle pruefen und reparieren
# --------------------------------------------------------------------------

NTFS_TYPES = (0x07, 0x17, 0x27)


def gpt_read(img, lba, sector=512):
    """GPT-Header an LBA lesen und pruefen. Liefert dict oder None."""
    h = img.read(lba * sector, sector)
    if h[:8] != b"EFI PART":
        return None
    hs = u32(h, 0x0C)
    if hs < 92 or hs > sector:
        return None
    hh = bytearray(h[:hs])
    hh[0x10:0x14] = bytes(4)
    if zlib.crc32(bytes(hh)) & 0xFFFFFFFF != u32(h, 0x10):
        return None
    ent_lba, n, esz = u64(h, 0x48), u32(h, 0x50), u32(h, 0x54)
    if esz < 128 or esz > 4096 or esz & (esz - 1) or n == 0 or n > 16384 or n * esz > 4 << 20 \
            or ent_lba * sector >= img.size:
        return None
    ents = img.read(ent_lba * sector, n * esz)
    if zlib.crc32(ents) & 0xFFFFFFFF != u32(h, 0x58):
        return None
    return {"hdr": h[:hs], "ents": ents, "my": u64(h, 0x18), "alt": u64(h, 0x20),
            "ent_lba": ent_lba, "n": n, "esz": esz}


def gpt_build(src, my_lba, alt_lba, ent_lba):
    h = bytearray(src["hdr"])
    struct.pack_into("<Q", h, 0x18, my_lba)
    struct.pack_into("<Q", h, 0x20, alt_lba)
    struct.pack_into("<Q", h, 0x48, ent_lba)
    struct.pack_into("<I", h, 0x58, zlib.crc32(src["ents"]) & 0xFFFFFFFF)
    h[0x10:0x14] = bytes(4)
    struct.pack_into("<I", h, 0x10, zlib.crc32(bytes(h)) & 0xFFFFFFFF)
    return bytes(h) + bytes(512 - len(h))


def check_ptable(img, vol):
    """Findet Probleme der Partitionstabelle, die Windows 'RAW' oder 'keine Partition' anzeigen lassen."""
    part = vol.part
    out = []
    if part.off == 0:
        return out              # Partitions-Image ohne Tabelle: nichts zu tun
    if mbr_sector_size(img) == 4096:
        # 4096-Byte-Sektoren: Eintrag nur pruefen; automatisches Umschreiben ist hier bewusst gesperrt
        listed = False
        b0 = img.read(0, 512)
        for i in range(4):
            e = b0[446 + 16 * i: 462 + 16 * i]
            if e[4] and e[4] != 0xEE and u32(e, 8) * 4096 == part.off:
                listed = True
        g4 = gpt_read(img, 1, 4096)
        if g4:
            esz = g4["esz"]
            for i in range(g4["n"]):
                e = g4["ents"][i * esz:(i + 1) * esz]
                if e[:16] != bytes(16) and u64(e, 0x20) * 4096 == part.off:
                    listed = True
        if not listed:
            out.append(("FEHLER", "PT_ENTRY_MISSING",
                        f"Die NTFS-Partition (Byte {part.off}) fehlt in der Partitionstabelle. Die Platte zaehlt in "
                        "4096-Byte-Sektoren - die Tabelle bitte mit TestDisk reparieren ([Analyse] -> [Quick Search]).",
                        None))
        return out
    sect = img.size // 512
    p_start = part.off // 512
    p_count = vol.boot["total_sectors"] * vol.boot["bps"] // 512 + vol.boot["bps"] // 512
    p_count = min(p_count, sect - p_start)
    vol.pt_target = (p_start, p_count)
    mbr = img.read(0, 512)
    if mbr[510:512] != b"\x55\xaa":
        out.append(("FEHLER", "PT_MISSING",
                    f"Keine Partitionstabelle vorhanden - NTFS-Partition bei Sektor {p_start} wird von Windows nicht erkannt.",
                    "Neue MBR-Partitionstabelle mit dieser NTFS-Partition anlegen"))
        return out
    types = [mbr[446 + 16 * i + 4] for i in range(4)]
    if 0xEE in types:
        prim = gpt_read(img, 1)
        back = gpt_read(img, sect - 1)
        if not prim and back:
            out.append(("FEHLER", "GPT_PRIMARY", "Primaere GPT ist beschaedigt, Sicherungskopie am Plattenende intakt.",
                        "Primaere GPT aus der Sicherungskopie wiederherstellen"))
        elif prim and not back:
            out.append(("WARNUNG", "GPT_BACKUP", "Sicherungs-GPT am Plattenende fehlt oder ist beschaedigt.",
                        "Sicherungs-GPT aus der primaeren neu schreiben"))
        elif not prim and not back:
            out.append(("FEHLER", "GPT_BOTH", "Beide GPT-Kopien sind beschaedigt.",
                        "Durch MBR-Partitionstabelle mit der NTFS-Partition ersetzen"))
        g = prim or back
        if g:
            found = False
            for i in range(g["n"]):
                e = g["ents"][i * g["esz"]:(i + 1) * g["esz"]]
                if e[:16] != bytes(16) and u64(e, 0x20) == p_start:
                    found = True
                    if u64(e, 0x28) < p_start + p_count - 2:
                        out.append(("WARNUNG", "GPT_ENTRY_SHORT",
                                    f"Der GPT-Eintrag der NTFS-Partition endet bei Sektor {u64(e, 0x28)}, das Dateisystem "
                                    f"reicht aber bis {p_start + p_count - 2}. Windows sieht dann nur einen Teil. "
                                    "Nicht automatisch geaendert - mit TestDisk pruefen.", None))
                    if e[:16] not in (BASIC_DATA_GUID,) and not GPT_SYSTEM.get(bytes(e[:16])):
                        out.append(("WARNUNG", "GPT_ENTRY_TYPE",
                                    "Der GPT-Eintrag der NTFS-Partition hat keinen Windows-Datentyp. "
                                    "Windows zeigt sie evtl. nicht an. Nicht automatisch geaendert.", None))
            if not found:
                out.append(("FEHLER", "GPT_ENTRY", f"In der GPT fehlt der Eintrag fuer die NTFS-Partition bei Sektor {p_start}.",
                            "Eintrag fuer die NTFS-Partition in der GPT ergaenzen"))
        return out
    hit = None
    for i in range(4):
        e = mbr[446 + 16 * i: 462 + 16 * i]
        st, cnt = u32(e, 8), u32(e, 12)
        if st and st <= p_start < st + cnt or st == p_start:
            hit = (i, e[4], st, cnt)
    if hit is None:
        if all(types):
            out.append(("FEHLER", "PT_FULL", "Partition fehlt in der Tabelle und alle 4 MBR-Eintraege sind belegt.",
                        None))
        else:
            out.append(("FEHLER", "PT_ENTRY_MISSING",
                        f"Die NTFS-Partition bei Sektor {p_start} fehlt in der Partitionstabelle.",
                        "Partitionseintrag ergaenzen"))
    else:
        i, typ, st, cnt = hit
        probs = []
        if typ not in NTFS_TYPES:
            probs.append(f"Typ 0x{typ:02X} statt 0x07")
        if st != p_start:
            probs.append(f"Start {st} statt {p_start}")
        if cnt < p_count - 1 or cnt > sect - st:
            probs.append(f"Groesse {cnt} statt {p_count} Sektoren")
        if probs:
            out.append(("FEHLER", "PT_ENTRY_WRONG", f"Partitionseintrag {i + 1} ist falsch: " + ", ".join(probs) + ".",
                        "Partitionseintrag korrigieren"))
    return out


def add_ptable_findings(img, vol):
    for level, code, text, fix in check_ptable(img, vol):
        vol.F(level, code, text, fix)


class Repairer:
    """Fuehrt Reparaturen an einem beschreibbaren Image (Kopie!) aus."""

    def __init__(self, img, vol, log):
        self.img, self.vol, self.log = img, vol, log
        self.done = []

    def plan(self):
        if self.vol.boot.get("mirr_unknown"):     # Lage von $MFTMirr unbekannt: nichts schreiben, was sie braucht
            return []
        codes = {f.code for f in self.vol.findings if f.fix}
        steps = []
        if "PT_MISSING" in codes:
            steps.append(("pt_new", "Neue MBR-Partitionstabelle mit der NTFS-Partition anlegen", True))
        if "PT_ENTRY_MISSING" in codes:
            steps.append(("pt_add", "Fehlenden Partitionseintrag ergaenzen", True))
        if "PT_ENTRY_WRONG" in codes:
            steps.append(("pt_fix", "Falschen Partitionseintrag korrigieren", True))
        if "GPT_PRIMARY" in codes:
            steps.append(("gpt_primary", "Primaere GPT aus der Sicherungskopie wiederherstellen", True))
        if "GPT_BACKUP" in codes:
            steps.append(("gpt_backup", "Sicherungs-GPT neu schreiben", True))
        if "GPT_ENTRY" in codes:
            steps.append(("gpt_entry", "Eintrag fuer die NTFS-Partition in der GPT ergaenzen", True))
        if "GPT_BOTH" in codes:
            steps.append(("pt_new", "GPT durch neue MBR-Tabelle mit der NTFS-Partition ersetzen", True))
        if "BOOT_PRIMARY" in codes:
            steps.append(("boot_primary", "Primaeren Bootsektor aus dem Backup wiederherstellen", True))
        if "BOOT_BACKUP" in codes or "BOOT_MISMATCH" in codes:
            steps.append(("boot_backup", "Backup-Bootsektor aus dem primaeren neu schreiben", True))
        if "BOOT_BOTH" in codes:
            steps.append(("boot_new", "Neuen Bootsektor (primaer + Backup) aus rekonstruierten Werten schreiben", True))
        if "MFT_MIRROR" in codes or "MFT_REC0" in codes:
            steps.append(("mirror", "MFT und $MFTMirr abgleichen (intakte Kopie gewinnt)", True))
        if "REC_TORN" in codes:
            steps.append(("torn", "Zerrissene MFT-Eintraege korrigieren (Update-Sequence neu schreiben)", True))
        if "LOGFILE" in codes or "LOGFILE_BAD" in codes:
            steps.append(("logfile", "$LogFile zuruecksetzen (wie ntfsfix, noetig fuer Mount unter Linux)",
                          "LOGFILE_BAD" in codes))
        steps.append(("dirty", "Volume als 'dirty' markieren, damit Windows-chkdsk den Rest (Ordner-Indizes, "
                               "Bitmaps) beim naechsten Anschliessen prueft", False))
        return steps

    def run(self, selected):
        for key in selected:
            getattr(self, "_" + key)()
        os.fsync(self.img.f.fileno())
        return self.done

    def _in_gpt_backup(self, off):
        mbr = self.img.read(0, 512)
        if 0xEE not in [mbr[446 + 16 * i + 4] for i in range(4)]:
            return False
        return off >= self.img.size - 33 * 512

    # ---- Partitionstabelle ----
    def _mbr_entry(self, start, count):
        return bytes([0x00, 0xFE, 0xFF, 0xFF, 0x07, 0xFE, 0xFF, 0xFF]) + struct.pack("<II", start, min(count, 0xFFFFFFFF))

    def _pt_new(self):
        start, count = self.vol.pt_target
        sect = self.img.size // 512
        if sect > 0xFFFFFFFF or start + count > 0xFFFFFFFF:
            return self._gpt_new(start, count, sect)
        mbr = bytearray(512)
        struct.pack_into("<I", mbr, 0x1B8, int.from_bytes(os.urandom(4), "little"))
        mbr[446:462] = self._mbr_entry(start, count)
        mbr[510:512] = b"\x55\xaa"
        self.img.write(0, bytes(mbr))
        self.done.append(f"Neue MBR-Partitionstabelle geschrieben (NTFS ab Sektor {start}, {count} Sektoren).")

    def _gpt_new(self, start, count, sect):
        """Neue GPT (fuer Platten ueber 2 TB) mit einer NTFS-Partition."""
        if start < 34 or start + count > sect - 33:
            self.done.append("Kein Platz fuer eine GPT um die Partition herum - nicht geaendert.")
            return
        ents = bytearray(128 * 128)
        ents[0:16] = BASIC_DATA_GUID
        ents[16:32] = os.urandom(16)
        struct.pack_into("<QQQ", ents, 0x20, start, start + count - 1, 0)
        name = "Basic data partition".encode("utf-16-le")
        ents[0x38:0x38 + len(name)] = name
        h = bytearray(92)
        h[0:8] = b"EFI PART"
        struct.pack_into("<II", h, 8, 0x10000, 92)
        struct.pack_into("<QQQQ", h, 0x18, 1, sect - 1, 34, sect - 34)
        h[0x38:0x48] = os.urandom(16)
        struct.pack_into("<QIII", h, 0x48, 2, 128, 128, 0)
        g = {"hdr": bytes(h), "ents": bytes(ents)}
        mbr = bytearray(512)
        mbr[446:462] = bytes([0, 0, 2, 0, 0xEE, 0xFF, 0xFF, 0xFF]) + struct.pack("<II", 1, min(sect - 1, 0xFFFFFFFF))
        mbr[510:512] = b"\x55\xaa"
        self.img.write(0, bytes(mbr))
        self.img.write(512, gpt_build(g, 1, sect - 1, 2))
        self.img.write(1024, g["ents"])
        self.img.write((sect - 33) * 512, g["ents"])
        self.img.write((sect - 1) * 512, gpt_build(g, sect - 1, 1, sect - 33))
        self.done.append(f"Neue GPT-Partitionstabelle geschrieben (Platte > 2 TB, NTFS ab Sektor {start}).")

    def _pt_add(self):
        start, count = self.vol.pt_target
        mbr = bytearray(self.img.read(0, 512))
        for i in range(4):
            if mbr[446 + 16 * i + 4] == 0:
                mbr[446 + 16 * i: 462 + 16 * i] = self._mbr_entry(start, count)
                self.img.write(0, bytes(mbr))
                self.done.append(f"Partitionseintrag {i + 1} ergaenzt (NTFS ab Sektor {start}).")
                return
        self.done.append("Kein freier Eintrag in der Partitionstabelle - nicht geaendert.")

    def _pt_fix(self):
        start, count = self.vol.pt_target
        mbr = bytearray(self.img.read(0, 512))
        for i in range(4):
            e = mbr[446 + 16 * i: 462 + 16 * i]
            st, cnt = u32(e, 8), u32(e, 12)
            if st and st <= start < st + cnt or st == start:
                boot_flag = e[0]
                mbr[446 + 16 * i: 462 + 16 * i] = self._mbr_entry(start, count)
                mbr[446 + 16 * i] = boot_flag
                self.img.write(0, bytes(mbr))
                self.done.append(f"Partitionseintrag {i + 1} korrigiert (Typ 0x07, Start {start}, {count} Sektoren).")
                return

    def _gpt_primary(self):
        sect = self.img.size // 512
        back = gpt_read(self.img, sect - 1)
        if back is None:
            self.done.append("Sicherungs-GPT inzwischen nicht mehr gueltig - nichts geaendert.")
            return
        if 2 * 512 + len(back["ents"]) > u64(back["hdr"], 0x28) * 512:
            self.done.append("GPT-Eintraege passen nicht vor den ersten nutzbaren Sektor - nichts geaendert.")
            return
        self.img.write(2 * 512, back["ents"])
        self.img.write(512, gpt_build(back, 1, sect - 1, 2))
        self.done.append("Primaere GPT aus der Sicherungskopie wiederhergestellt.")

    def _gpt_backup(self):
        sect = self.img.size // 512
        prim = gpt_read(self.img, 1)
        if prim is None:
            self.done.append("Primaere GPT inzwischen nicht mehr gueltig - nichts geaendert.")
            return
        ent_sect = (len(prim["ents"]) + 511) // 512
        ent_lba = sect - 1 - ent_sect
        self.img.write(ent_lba * 512, prim["ents"])
        self.img.write((sect - 1) * 512, gpt_build(prim, sect - 1, 1, ent_lba))
        self.done.append("Sicherungs-GPT am Plattenende neu geschrieben.")

    def _gpt_entry(self):
        sect = self.img.size // 512
        g = gpt_read(self.img, 1) or gpt_read(self.img, sect - 1)
        if g is None:
            self.done.append("Keine gueltige GPT mehr vorhanden - nichts geaendert.")
            return
        start, count = self.vol.pt_target
        ents = bytearray(g["ents"])
        for i in range(g["n"]):
            o = i * g["esz"]
            if ents[o:o + 16] == bytes(16):
                ents[o:o + 16] = BASIC_DATA_GUID
                ents[o + 16:o + 32] = os.urandom(16)
                struct.pack_into("<QQQ", ents, o + 0x20, start, start + count - 1, 0)
                name = "Basic data partition".encode("utf-16-le")
                ents[o + 0x38:o + 0x38 + 72] = name + bytes(72 - len(name))
                break
        else:
            self.done.append("Kein freier GPT-Eintrag - nicht geaendert.")
            return
        g = dict(g, ents=bytes(ents))
        ent_sect = (len(ents) + 511) // 512
        self.img.write(2 * 512, g["ents"])
        self.img.write(512, gpt_build(g, 1, sect - 1, 2))
        self.img.write((sect - 1 - ent_sect) * 512, g["ents"])
        self.img.write((sect - 1) * 512, gpt_build(g, sect - 1, 1, sect - 1 - ent_sect))
        self.done.append(f"GPT-Eintrag fuer die NTFS-Partition ergaenzt (ab Sektor {start}).")

    def _boot_primary(self):
        v = self.vol
        data = self.img.read(v.backup_off, 512)
        self.img.write(v.part.off, data)
        self.done.append("Primaerer Bootsektor aus Backup wiederhergestellt.")

    def _boot_backup(self):
        v = self.vol
        off = v.part.off + v.boot["total_sectors"] * v.boot["bps"]
        if off + 512 > self.img.size:
            self.done.append("Backup-Bootsektor: Position liegt ausserhalb des Images, uebersprungen.")
            return
        if self._in_gpt_backup(off):
            self.done.append("Backup-Bootsektor wuerde die GPT-Sicherung ueberschreiben, uebersprungen.")
            return
        self.img.write(off, self.img.read(v.part.off, 512))
        self.done.append("Backup-Bootsektor neu geschrieben.")

    def _boot_new(self):
        v = self.vol
        bs = make_boot_sector(v.boot, v.part.off)
        self.img.write(v.part.off, bs)
        off = v.part.off + v.boot["total_sectors"] * v.boot["bps"]
        if off + 512 <= self.img.size and not self._in_gpt_backup(off):
            self.img.write(off, bs)
        self.done.append("Neuer Bootsektor geschrieben (Clustergroesse "
                         f"{v.boot['cs']}, MFT bei Cluster {v.boot['mft_lcn']}).")

    def _mirror(self):
        v = self.vol
        rs = v.rec_size
        mft, mirr = v.lcn_off(v.boot["mft_lcn"]), v.lcn_off(v.boot["mirr_lcn"])
        for i in range(4):
            a = self.img.read(mft + i * rs, rs)
            m = self.img.read(mirr + i * rs, rs)
            if a == m:
                continue
            ra, rm = parse_record(a), parse_record(m)
            ga = ra and not ra["torn"] and not ra["broken"]
            gm = rm and not rm["torn"] and not rm["broken"]
            if ga and (not gm or ra["lsn"] >= rm["lsn"]):
                self.img.write(mirr + i * rs, a)
                self.done.append(f"$MFTMirr Eintrag {i} aus MFT aktualisiert.")
            elif gm:
                self.img.write(mft + i * rs, m)
                self.done.append(f"MFT Eintrag {i} aus $MFTMirr wiederhergestellt.")
            else:
                self.done.append(f"Eintrag {i}: beide Kopien defekt, nicht repariert.")

    def _torn(self):
        v = self.vol
        rs = v.rec_size
        n = 0
        for vcn, lcn, cnt in v.mft_vext:
            off = v.lcn_off(lcn)
            recno = vcn * v.cs // rs
            total = cnt * v.cs // rs
            blk, blk_at = b"", -1
            per = max(1, CHUNK // rs)
            for i in range(total):
                if i // per != blk_at:                  # blockweise lesen statt Eintrag fuer Eintrag
                    blk_at = i // per
                    blk = self.img.read(off + blk_at * per * rs, min(per, total - blk_at * per) * rs)
                raw = blk[(i % per) * rs:(i % per + 1) * rs]
                if raw[:4] == b"FILE":
                    buf, torn, broken = apply_fixup(raw)
                    if torn and not broken and u16(buf, 0x16) & 1:
                        data = protect_record(buf)
                        self.img.write(off + i * rs, data)
                        if recno < 4:
                            self.img.write(v.lcn_off(v.boot["mirr_lcn"]) + recno * rs, data)
                        n += 1
                recno += 1
        self.done.append(f"{n} zerrissene MFT-Eintraege korrigiert.")

    def _logfile(self):
        v = self.vol
        e = v.entries.get(2)
        if not e or "" not in e.streams or e.streams[""].resident:
            self.done.append("$LogFile nicht gefunden, uebersprungen.")
            return
        total = 0
        for vcn, n, lcn in e.streams[""].runs():
            if lcn is None or lcn + n > v.boot["clusters"]:
                continue
            off, size = v.lcn_off(lcn), n * v.cs
            pos = 0
            while pos < size:
                k = min(CHUNK, size - pos)
                self.img.write(off + pos, b"\xff" * k)
                pos += k
            total += size
        self.done.append(f"$LogFile zurueckgesetzt ({human(total)}).")

    def _dirty(self):
        v = self.vol
        rs = v.rec_size
        recno = 3
        off = self._rec_offset(recno)
        if off is None:
            self.done.append("$Volume nicht gefunden, Markierung uebersprungen.")
            return
        raw = self.img.read(off, rs)
        buf, torn, broken = apply_fixup(raw)
        if buf[:4] != b"FILE" or broken:
            self.done.append("$Volume beschaedigt, Markierung uebersprungen.")
            return
        a = u16(buf, 0x14)
        while a + 16 <= rs:
            t = u32(buf, a)
            if t == 0xFFFFFFFF:
                break
            ln = u32(buf, a + 4)
            if ln < 16:
                break
            if t == 0x70 and buf[a + 8] == 0:
                voff = u16(buf, a + 0x14)
                fl = u16(buf, a + voff + 0x0A) | 0x0001
                struct.pack_into("<H", buf, a + voff + 0x0A, fl)
                data = protect_record(buf)
                self.img.write(off, data)
                self.img.write(self.vol.lcn_off(self.vol.boot["mirr_lcn"]) + recno * rs, data)
                self.done.append("Volume als 'dirty' markiert (Windows prueft es beim naechsten Anschliessen).")
                return
            a += ln
        self.done.append("Volume-Informationen nicht gefunden.")

    def _rec_offset(self, recno):
        v = self.vol
        for vcn, lcn, cnt in v.mft_vext:
            first = vcn * v.cs // v.rec_size
            n = cnt * v.cs // v.rec_size
            if first <= recno < first + n:
                return v.lcn_off(lcn) + (recno - first) * v.rec_size
        return None


# --------------------------------------------------------------------------
# Ablaeufe
# --------------------------------------------------------------------------

def print_findings(vol, log):
    log("")
    log("=== Ergebnis der Analyse ===")
    e3 = vol.entries.get(3)
    if e3 and e3.label:
        log(f"  Volume-Name: {e3.label}")
    s = getattr(vol, "stats", {})
    if s:
        log(f"  Dateien: {s['files']}   Ordner: {s['dirs']}   geloeschte Eintraege: {s['deleted']}")
        log(f"  komprimiert: {s['compressed']}   verschluesselt: {s['encrypted']}   alternative Datenstroeme: {s['ads']}")
    if not vol.findings:
        log("  Keine Fehler gefunden.")
    for f in vol.findings:
        fix = f"  -> reparierbar: {f.fix}" if f.fix else ""
        log(f"  [{f.level}] {f.text}{fix}")
    log("")


def open_volume(img, part, log, deep):
    log(f"Partition: {part}")
    vol = Volume(img, part, log, deep=deep)
    vol.analyse()
    return vol


FRIENDLY_TEXT = {
    "PT_MISSING": "Die Partitionstabelle fehlt - darum zeigt Windows keine Partition bzw. 'RAW'.",
    "PT_ENTRY_MISSING": "Die Partition fehlt in der Partitionstabelle.",
    "PT_ENTRY_WRONG": "Der Partitionseintrag ist falsch (Typ, Start oder Groesse).",
    "PT_FULL": "Die Partition fehlt und in der Tabelle ist kein Platz mehr frei.",
    "GPT_PRIMARY": "Die GPT-Partitionstabelle ist beschaedigt (Sicherungskopie ist intakt).",
    "GPT_BACKUP": "Die Sicherungskopie der GPT fehlt.",
    "GPT_BOTH": "Beide Kopien der GPT-Partitionstabelle sind beschaedigt.",
    "GPT_ENTRY": "Die NTFS-Partition fehlt in der GPT-Tabelle.",
    "BOOT_PRIMARY": "Der Bootsektor ist beschaedigt (Sicherungskopie ist intakt) - typische RAW-Ursache.",
    "BOOT_BACKUP": "Die Sicherungskopie des Bootsektors fehlt.",
    "BOOT_MISMATCH": "Bootsektor und Sicherungskopie stimmen nicht ueberein.",
    "BOOT_BOTH": "Beide Bootsektoren sind zerstoert - Werte wurden aus der MFT rekonstruiert.",
    "BOOT_SIG": "Dem Bootsektor fehlt die Signatur.",
    "MFT_MIRROR": "Die Dateitabelle (MFT) und ihre Spiegelkopie stimmen nicht ueberein.",
    "MFT_REC0": "Der Anfang der Dateitabelle (MFT) ist beschaedigt.",
    "MFT_RUNS": "Die Lage der Dateitabelle ist unbekannt - es wurde die ganze Partition durchsucht.",
    "MFT_RUNS_RANGE": "Teile der Dateitabelle zeigen ins Leere.",
    "MFT_BADSECT": "Teile der Dateitabelle liegen auf unlesbaren Sektoren.",
    "REC_TORN": "Einige Dateieintraege wurden nicht fertig geschrieben (z. B. Stromausfall).",
    "REC_BROKEN": "Einige Dateieintraege sind beschaedigt - es wird gerettet, was lesbar ist.",
    "REC_BAAD": "Windows hat einige Dateieintraege als defekt markiert.",
    "REC_EXT": "Einige Zusatzeintraege gehoeren zu keiner Datei mehr.",
    "LOGFILE": "Das Journal ($LogFile) ist vorhanden - das ist normal.",
    "LOGFILE_BAD": "Das Journal ($LogFile) ist beschaedigt.",
    "VOL_DIRTY": "Das Laufwerk ist als 'nicht sauber getrennt' markiert (Fachbegriff: 'dirty') - haeufig durch Windows-Schnellstart "
                 "oder weil es gerade benutzt wird. Fuer das Sichern unproblematisch.",
    "SYS_MISSING": "Interne Systemeintraege von NTFS fehlen.",
    "ROOT": "Das Hauptverzeichnis ist beschaedigt - Dateien werden trotzdem ihren Ordnern zugeordnet.",
    "ORPHANS": "Einige Dateien haben ihren Ordner verloren (landen in '_verwaist').",
    "BAD_RUNS": "Einige Dateien zeigen auf ungueltige Bereiche.",
    "IDX_NAMES": "Fuer einige beschaedigte Eintraege konnten die Namen aus den Ordner-Verzeichnissen ermittelt werden "
                 "(nur fuer Anzeige und Sicherung - an der Quelle wurde nichts geaendert).",
    "IDX_LOST": "Einige Dateien stehen noch in Ordner-Verzeichnissen, ihr Dateieintrag fehlt aber - "
                "der Inhalt ist so nicht rettbar (ggf. PhotoRec).",
    "EFS": "Einige Dateien sind verschluesselt (EFS).",
    "UNASSIGNED": "Viel belegter Platz gehoert zu keiner gefundenen Datei - es fehlen vermutlich Dateieintraege. "
                  "'Erneut analysieren mit gruendlicher Suche' probieren.",
    "WOF": "Viele Dateien sind von Windows komprimiert (CompactOS/WOF). Ihr Inhalt steckt in einem Zusatz-Datenstrom.",
    "CLOUD": "Einige Dateien sind OneDrive-/Cloud-Platzhalter - der Inhalt liegt evtl. nur in der Cloud.",
    "CROSSLINK": "Mehrere Dateien zeigen auf denselben Speicherbereich - mindestens eine davon hat falschen Inhalt. "
                 "Betroffene Dateien sind in der Dateiliste markiert.",
    "BITMAP_FREE": "Belegte Bereiche sind in der Belegungstabelle als frei markiert - Windows koennte dort beim "
                   "naechsten Schreiben eure Dateien ueberschreiben. Nicht mehr unter Windows benutzen, erst sichern.",
    "IDX_BROKEN": "Einige Ordner-Verzeichnisse sind beschaedigt - Windows und TestDisk zeigen dort Dateien evtl. "
                  "nicht an. Dieses Tool findet sie trotzdem.",
    "UPCASE_BAD": "Die Gross-/Kleinschreibungstabelle ($UpCase) ist beschaedigt.",
    "ATTRDEF_BAD": "Die Attribut-Definitionen ($AttrDef) sind beschaedigt - Windows kann das Laufwerk evtl. nicht oeffnen.",
    "GPT_ENTRY_SHORT": "Der GPT-Eintrag ist kuerzer als das Dateisystem - Windows sieht nur einen Teil.",
    "GPT_ENTRY_TYPE": "Der GPT-Eintrag hat keinen Windows-Datentyp - Windows zeigt die Partition evtl. nicht an.",
}


SHORT_TEXT = {
    "PT_MISSING": "Partitionstabelle fehlt",
    "PT_ENTRY_MISSING": "Partition fehlt in der Tabelle",
    "PT_ENTRY_WRONG": "Partitionseintrag falsch",
    "PT_FULL": "Partitionstabelle voll",
    "GPT_PRIMARY": "GPT-Tabelle beschaedigt",
    "GPT_BACKUP": "GPT-Sicherung fehlt",
    "GPT_BOTH": "Beide GPT-Kopien beschaedigt",
    "GPT_ENTRY_SHORT": "GPT-Eintrag zu kurz",
    "GPT_ENTRY_TYPE": "GPT-Eintrag mit falschem Typ",
    "GPT_ENTRY": "Partition fehlt in der GPT",
    "BOOT_PRIMARY": "Bootsektor beschaedigt",
    "BOOT_BACKUP": "Bootsektor-Sicherung fehlt",
    "BOOT_MISMATCH": "Bootsektor und Sicherung verschieden",
    "BOOT_BOTH": "Beide Bootsektoren zerstoert",
    "BOOT_SIG": "Bootsektor ohne Signatur",
    "MFT_MIRROR": "MFT und Spiegel verschieden",
    "MFT_REC0": "Anfang der MFT beschaedigt",
    "MFT_RUNS": "Lage der MFT unbekannt",
    "MFT_RUNS_RANGE": "MFT zeigt ins Leere",
    "MFT_BADSECT": "MFT auf unlesbaren Sektoren",
    "REC_TORN": "Halb geschriebene Eintraege",
    "REC_BROKEN": "Beschaedigte Eintraege",
    "REC_BAAD": "Von Windows als defekt markiert",
    "REC_EXT": "Verwaiste Zusatzeintraege",
    "LOGFILE": "Journal vorhanden",
    "LOGFILE_BAD": "Journal beschaedigt",
    "VOL_DIRTY": "Nicht sauber getrennt (dirty)",
    "SYS_MISSING": "Systemeintraege fehlen",
    "ROOT": "Hauptverzeichnis beschaedigt",
    "ORPHANS": "Dateien ohne Ordner",
    "BAD_RUNS": "Ungueltige Datenbereiche",
    "IDX_NAMES": "Namen aus Ordner-Verzeichnissen ermittelt",
    "IDX_LOST": "Dateien ohne Dateieintrag",
    "EFS": "Verschluesselte Dateien",
    "UNASSIGNED": "Belegter Platz ohne Datei",
    "WOF": "Windows-komprimierte Dateien",
    "CLOUD": "Cloud-Platzhalter",
    "CROSSLINK": "Doppelt belegte Bereiche",
    "BITMAP_FREE": "Belegte Bereiche als frei markiert",
    "IDX_BROKEN": "Ordner-Verzeichnisse beschaedigt",
    "UPCASE_BAD": "$UpCase beschaedigt",
    "ATTRDEF_BAD": "$AttrDef beschaedigt",
}


def testdisk_plan(vol):
    """Konkrete TestDisk-Anleitung fuer genau diese Platte. Zeilen mit Markern:
    '# ' Ueberschrift, '1. ' Schritt, '> ' Erwartung/Pruefen, '! ' Warnung, '- ' Erklaerung, '' Leerzeile."""
    img, p, b = vol.img, vol.part, vol.boot
    codes = {f.code for f in vol.findings}
    src = img.path
    try:
        mbr = img.read(0, 512)
    except ValueError:                     # Quelle nach der Analyse schon geschlossen -> kurz neu oeffnen (nur lesend)
        _t = Image(src)
        mbr = _t.read(0, 512)
        _t.close()
    if p.off == 0:
        ttype, tname, ptype = "None", "None (kein Partitionstabelle - das Image ist die Partition selbst)", "NTFS"
    elif 0xEE in [mbr[446 + 16 * i + 4] for i in range(4)]:
        ttype, tname, ptype = "EFI GPT", "EFI GPT", "MS Data"
    elif mbr[510:512] != b"\x55\xaa":
        ttype, tname, ptype = "Intel", "keine (TestDisk: 'Intel' waehlen - legt eine MBR-Tabelle an)", "HPFS - NTFS"
    else:
        ttype, tname, ptype = "Intel", "Intel (MBR)", "HPFS - NTFS"
    import re as _re
    m = _re.search(r"Partition (\d+)", p.desc or "")
    pnr = m.group(1) if m and not p.lost else ""
    start = p.off // 512
    end = start + p.size // 512 - 1
    e3 = vol.entries.get(3)
    label = (e3.label if e3 and e3.label else "") or p.label
    tops = sorted(nm[2] for e in vol.entries.values() if e.inuse and e.recno >= SYSTEM_RECORDS
                  for nm in [e.best_name()] if nm and nm[0] == ROOT_REC and not nm[2].startswith("$"))[:6]
    line_id = (f"{pnr} P " if pnr else "") + f"{ptype}  {start}  {end}" + (f"  [{label}]" if label else "")
    PT = {"PT_MISSING", "PT_ENTRY_MISSING", "PT_ENTRY_WRONG", "GPT_PRIMARY", "GPT_BOTH", "GPT_ENTRY"}
    BOOT = {"BOOT_PRIMARY", "BOOT_BOTH", "BOOT_BACKUP", "BOOT_MISMATCH", "MFT_REC0", "MFT_MIRROR"}
    found = {f.code: f for f in vol.findings}

    def said(code):
        return f"Gefunden: {FRIENDLY_TEXT.get(code, found[code].text)}"

    L = []
    L.append("# Eure Platte")
    L.append(f"- {src}  ·  Tabelle: {tname}  ·  " + (f"Partition {pnr}" if pnr else "Partition") +
             f": Sektor {start} bis {end}, {human(p.size)}"
             + (f", Name '{label}'" if label else "") + ("  (VERLOREN - nicht in der Tabelle)" if p.lost else ""))
    L.append("")
    fix_pt = bool(codes & PT) or p.lost
    fix_boot = bool(codes & BOOT)
    cannot = []
    for code, alt in (
            ("ROOT", "TestDisk repariert das Hauptverzeichnis nicht. Dateien mit diesem Tool sichern (Reiter 'Dateien'), "
                     "danach ggf. chkdsk an einer Kopie."),
            ("ORPHANS", "TestDisk zeigt solche Dateien in [List] nicht. Dieses Tool findet sie - beim Sichern im Ordner '_verwaist'."),
            ("IDX_NAMES", "Nichts zu tun - die Namen sind bekannt, die Dateien lassen sich mit diesem Tool normal sichern."),
            ("SYS_MISSING", "TestDisk kann fehlende Systemeintraege nicht neu anlegen. Dateien mit diesem Tool sichern."),
            ("MFT_RUNS", "TestDisk sieht diese Dateien nicht. Dieses Tool mit 'Gruendlicher Suche' verwenden."),
            ("MFT_BADSECT", "Kein TestDisk-Fall. Fehlende Sektoren mit ddrescue erneut lesen, dann neu analysieren."),
            ("REC_TORN", "TestDisk repariert das nicht - dieses Tool: Reparieren (mit Rueckgaengig-Sicherung)."),
            ("REC_BROKEN", "TestDisk repariert das nicht - die lesbaren Teile sichert dieses Tool."),
            ("LOGFILE_BAD", "TestDisk repariert das nicht - dieses Tool: Reparieren, oder ntfsfix."),
            ("IDX_LOST", "Weder TestDisk noch dieses Tool kennen den Inhalt - nur PhotoRec (findet Dateien ohne Namen)."),
            ("BAD_RUNS", "Kein TestDisk-Fall - betroffene Teile fehlen; die Dateien sind in der Liste als 'unvollstaendig' markiert."),
            ("VOL_DIRTY", "Kein TestDisk-Fall. Unter Windows einmal einbinden und sauber auswerfen - oder einfach so lassen; "
                          "fuer das Sichern egal."),
            ("EFS", "Kein TestDisk-Fall - verschluesselte Dateien brauchen den Windows-Schluessel des Benutzers."),
            ("CROSSLINK", "Kein TestDisk-Fall."), ("BITMAP_FREE", "Kein TestDisk-Fall."),
            ("IDX_BROKEN", "Kein TestDisk-Fall."), ("UPCASE_BAD", "Kein TestDisk-Fall."),
            ("ATTRDEF_BAD", "Kein TestDisk-Fall.")):
        if code in found:
            cannot.append((code, alt))
    # ---------- Block 1: TestDisk kann ----------
    can = [SHORT_TEXT.get(c, c) + " || " + FRIENDLY_TEXT.get(c, found[c].text) for c in sorted(codes & (PT | BOOT))]
    if p.lost and not codes & PT:
        can.append("Partition fehlt in der Tabelle || Die Partition steht nicht in der Partitionstabelle.")
    L.append("# TestDisk kann")
    for t in can:
        L.append("+ " + t)
    copy_note = ""
    if codes & {"ROOT", "ORPHANS", "SYS_MISSING", "MFT_RUNS"}:
        copy_note = " - Achtung: Dateien aus beschaedigten Ordnern zeigt TestDisk evtl. nicht an."
    L.append("+ Dateien kopieren/sichern || Ueber [List] - aendert nichts an der Platte." + copy_note.replace(" - Achtung:", " Achtung:"))
    if not can:
        L.append("- Reparieren muss TestDisk hier nichts" + (" - die gefundenen Punkte sind kein Fall fuer TestDisk."
                 if cannot else " - keine Probleme gefunden."))
    L.append("")
    # ---------- Block 2: TestDisk kann nicht ----------
    if cannot:
        L.append("# TestDisk kann nicht")
        for code, alt in cannot:
            L.append("x " + SHORT_TEXT.get(code, code) + " || " + FRIENDLY_TEXT.get(code, found[code].text))
        L.append("- Was ihr stattdessen tun koennt: siehe 'Stattdessen tun'.")
        L.append("")
    # ---------- Block 3: So geht's genau ----------
    L.append("# So geht's genau")
    if can:
        L.append("! TestDisk hat KEIN Rueckgaengig. Vor jedem [Write]: Dateien sichern oder mit einer Image-Kopie arbeiten.")
    L.append("## TestDisk starten")
    L.append(f"1. Terminal oeffnen und eingeben:   sudo testdisk {src}")
    L.append("2. Frage nach der Protokolldatei: [ No Log ].")
    L.append(f"3. Die Zeile mit {src} ({human(img.size)}) markieren -> [ Proceed ].")
    L.append(f"4. Partitionstabellen-Typ: [ {ttype} ] -> Enter.")
    if fix_pt:
        L.append("## Partition wieder eintragen")
        L.append("1. Hauptmenue [ Analyse ] -> [ Quick Search ].")
        L.append(f"2. In der Liste diese Zeile suchen:   {line_id}")
        L.append("> Start-Sektor und Name muessen passen. Taste P zeigt die Dateien zur Kontrolle (q = zurueck)"
                 + (f" - ihr solltet z. B. {', '.join(tops[:3])} sehen." if tops else "."))
        L.append("3. Zeile markieren, mit Pfeil links/rechts auf 'P' stellen -> Enter -> [ Write ] -> Y.")
        L.append("4. Steht die Zeile nicht in der Liste: [ Deeper Search ] und dann ab Schritt 2.")
        L.append("> Erledigt: Platte neu anschliessen - Windows zeigt das Laufwerk " + (f"'{label}' " if label else "") + "wieder.")
    if fix_boot:
        L.append("## Bootsektor / Dateitabelle reparieren")
        L.append(f"1. Hauptmenue [ Advanced ] -> Zeile   {line_id}   -> [ Boot ].")
        if "BOOT_PRIMARY" in codes:
            L.append("> TestDisk muss zeigen: 'Boot sector: Bad', 'Backup boot sector: OK'.")
            L.append("2. [ Backup BS ] -> Y.")
        elif "BOOT_BOTH" in codes:
            L.append("> TestDisk muss zeigen: beide 'Bad'.")
            L.append("2. [ Rebuild BS ].")
            L.append(f"> Diese Werte muss TestDisk vorschlagen: Cluster Size {b['cs']}, MFT cluster {b['mft_lcn']}, "
                     f"MFTMirr cluster {b['mirr_lcn']}, Sectors {b['total_sectors']}. Weicht etwas ab: abbrechen.")
            L.append("3. [ List ] -> die Ordner muessen erscheinen" + (f" (z. B. {', '.join(tops[:3])})" if tops else "")
                     + " -> q -> [ Write ] -> Y.")
        elif codes & {"BOOT_BACKUP", "BOOT_MISMATCH"}:
            L.append("> TestDisk muss zeigen: 'Backup boot sector: Bad' oder 'Sectors are not identical'.")
            L.append(f"2. [ Rebuild BS ] -> pruefen: Cluster Size {b['cs']}, MFT cluster {b['mft_lcn']} -> [ Write ] -> Y.")
        if codes & {"MFT_REC0", "MFT_MIRROR"}:
            L.append("3. Im selben Menue [ Repair MFT ] -> Y.")
        L.append("> Erledigt, wenn [ Boot ] zeigt: 'Boot sector: OK', 'Backup boot sector: OK', 'Sectors are identical'.")
    L.append("## Dateien mit TestDisk kopieren (optional - aendert nichts an der Platte)")
    L.append(f"1. Hauptmenue [ Advanced ] -> Zeile   {line_id}   markieren -> unten [ List ].")
    if tops:
        L.append(f"> Ihr seht die Ordner des Laufwerks, z. B.: {', '.join(tops)}.")
    L.append("2. Ordner mit Pfeiltasten waehlen: Enter = hinein, Pfeil links = zurueck.")
    L.append("3. Markieren: ':' markiert die aktuelle Zeile, 'a' markiert alles im Ordner.")
    L.append("4. Grosses 'C' kopiert alles Markierte (kleines 'c' nur die aktuelle Zeile).")
    L.append("5. Zielordner auf einer ANDEREN Platte auswaehlen und dort nochmals 'C' druecken.")
    L.append("> Rot angezeigte Eintraege sind geloeschte Dateien - auch die lassen sich so kopieren.")
    return _renumber(L)


def _renumber(lines):
    """Schritte je Abschnitt fortlaufend nummerieren (1., 2., 3. ...)."""
    import re as _re
    out, n = [], 0
    for l in lines:
        if l.startswith("#"):
            n = 0
        m = _re.match(r"\d+\. (.*)", l)
        if m:
            n += 1
            l = f"{n}. {m.group(1)}"
        out.append(l)
    return out


def alternatives(vol, mapfile=None):
    """Ausfuehrbare Alternativen fuer Befunde, die TestDisk nicht loest.
    Liste von dicts: title, steps (Liste), action ('files'|'deep'|'repair'|None), button."""
    codes = {f.code for f in vol.findings}
    src = vol.img.path
    label = ""
    e3 = vol.entries.get(3)
    if e3 and e3.label:
        label = e3.label
    lab = f"'{label}'" if label else "die NTFS-Partition"
    out = []
    if codes & {"ROOT", "ORPHANS", "SYS_MISSING", "REC_BROKEN", "BAD_RUNS"}:
        out.append({"title": "Dateien trotz beschaedigter Ordner/Eintraege sichern",
                    "steps": ["Reiter '3 Dateien' oeffnen (Knopf rechts).",
                              "'Alles sichern ...' klicken und einen Zielordner auf einer ANDEREN Platte waehlen.",
                              "Danach im Zielordner '_verwaist' ansehen - dort liegen Dateien, deren Ordner verloren ging.",
                              "'_dateiliste.csv' zeigt fuer jede Datei, ob sie vollstaendig ist.",
                              "Zweiter Weg: mit TestDisk kopieren (Reiter 'TestDisk', Abschnitt 'Dateien mit TestDisk "
                              "kopieren') - zeigt Dateien aus beschaedigten Ordnern aber evtl. nicht."],
                    "action": "files", "button": "Dateien oeffnen"})
    if "MFT_RUNS" in codes or "MFT_BADSECT" in codes and not mapfile:
        out.append({"title": "Teile der Dateitabelle fehlen - gruendlich suchen",
                    "steps": ["Knopf rechts startet die Analyse erneut mit 'Gruendlicher Suche'.",
                              "Das durchsucht die ganze Partition nach Dateieintraegen und dauert entsprechend.",
                              "Danach erneut im Reiter '3 Dateien' sichern."],
                    "action": "deep", "button": "Gruendliche Suche starten"})
    if "MFT_BADSECT" in codes:
        mp = mapfile or "platte.map"
        out.append({"title": "Unlesbare Sektoren in der Dateitabelle - mit ddrescue nachlesen",
                    "steps": [f"Image und Mapdatei bereithalten (Mapdatei: {mp}).",
                              f"Terminal:   sudo ddrescue -d -r3 /dev/sdX {src} {mp}",
                              "(/dev/sdX = die Original-Festplatte; liest nur die fehlenden Stellen erneut.)",
                              "Danach hier erneut analysieren."],
                    "action": None, "button": None})
    if codes & {"REC_TORN", "LOGFILE_BAD"}:
        out.append({"title": "Halb geschriebene Eintraege / Journal reparieren",
                    "steps": ["Knopf rechts oeffnet 'Reparieren'.",
                              "Vorgeschlagene Schritte angehakt lassen, REPARIEREN eintippen.",
                              "Vorher wird automatisch eine Rueckgaengig-Datei angelegt."],
                    "action": "repair", "button": "Reparieren ..."})
    if "IDX_LOST" in codes:
        out.append({"title": "Dateien ohne Dateieintrag - mit PhotoRec suchen (ohne Namen)",
                    "steps": [f"Terminal:   sudo photorec {src}",
                              f"Partition {lab} auswaehlen -> [ Search ].",
                              "Dateisystem-Typ: [ Other ] (fuer NTFS).",
                              "[ Free ] = nur freier Bereich (schneller)  oder  [ Whole ] = ganze Partition.",
                              "Zielordner auf einer ANDEREN Platte waehlen -> Taste C.",
                              "Hinweis: PhotoRec findet Dateien nach Inhalt - ohne Originalnamen und Ordner."],
                    "action": None, "button": None})
    if "VOL_DIRTY" in codes:
        out.append({"title": "Markierung 'nicht sauber getrennt' (dirty) entfernen - optional",
                    "steps": ["Fuer das Sichern nicht noetig. Wenn ihr es trotzdem loswerden wollt:",
                              f"Platte an einen Windows-PC anschliessen; Laufwerk {lab} erscheint im Explorer.",
                              "Rechtsklick auf das Laufwerk -> Eigenschaften -> Tools -> 'Pruefen'.",
                              "Danach ueber 'Hardware sicher entfernen' auswerfen.",
                              "Kommt es immer wieder: Windows-Schnellstart abschalten (Systemsteuerung -> Energieoptionen "
                              "-> 'Auswaehlen, was beim Druecken des Netzschalters geschehen soll' -> Haken bei "
                              "'Schnellstart aktivieren' entfernen)."],
                    "action": None, "button": None})
    if codes & {"CROSSLINK", "BITMAP_FREE", "IDX_BROKEN", "UPCASE_BAD", "ATTRDEF_BAD"}:
        if not codes & {"ROOT", "ORPHANS", "SYS_MISSING", "REC_BROKEN", "BAD_RUNS"}:
            out.insert(0, {"title": "Zuerst alle Dateien sichern",
                           "steps": ["Reiter '3 Dateien' oeffnen (Knopf rechts) -> 'Alles sichern ...' -> Zielordner auf "
                                     "einer ANDEREN Platte.",
                                     "Dieses Tool braucht weder Belegungstabelle noch Ordner-Verzeichnisse - es findet "
                                     "die Dateien trotzdem."]
                           + (["Dateien mit Hinweis 'teilt Speicher mit anderer Datei' danach pruefen - eine davon "
                               "hat falschen Inhalt."] if "CROSSLINK" in codes else []),
                           "action": "files", "button": "Dateien oeffnen"})
        out.append({"title": "Danach: Dateisystem von Windows pruefen lassen (an einer Kopie)",
                    "steps": ["Erst wenn die Dateien gesichert sind.",
                              "Image auf eine andere Platte kopieren bzw. ein ddrescue-Image der Platte erstellen.",
                              "Die Kopie unter Windows anschliessen, Eingabeaufforderung als Administrator:",
                              "chkdsk X: /f      (X = Laufwerksbuchstabe der Kopie)",
                              "chkdsk behebt doppelte Belegung, Belegungstabelle, Verzeichnisse und Systemdateien."],
                    "action": None, "button": None})
    if "EFS" in codes:
        out.append({"title": "Verschluesselte Dateien (EFS) lesbar machen",
                    "steps": ["Die Dateien werden verschluesselt gesichert.",
                              "Lesbar nur mit dem EFS-Zertifikat des urspruenglichen Windows-Benutzers.",
                              "Am alten Windows: certmgr.msc -> Eigene Zertifikate -> Zertifikat mit privatem Schluessel exportieren."],
                    "action": None, "button": None})
    return out

REPARSE_NAMES = {0x80000017: "Windows-komprimiert (WOF/CompactOS)", 0x80000013: "Deduplizierung",
                 0xA000000C: "Symbolischer Link", 0xA0000003: "Verzeichnis-Verbindung (Junction)",
                 0x9000001A: "OneDrive/Cloud-Platzhalter", 0x9000101A: "OneDrive/Cloud-Platzhalter",
                 0x9000201A: "OneDrive/Cloud-Platzhalter", 0x9000301A: "OneDrive/Cloud-Platzhalter",
                 0x9000701A: "OneDrive/Cloud-Platzhalter", 0x80000023: "AppExecLink (Store-App)"}


def diagnose(vol, log):
    """Vergleicht belegten Platz mit dem, was Dateien zugeordnet werden kann, und zaehlt Sonderformen."""
    ents, cs = vol.entries, vol.cs
    files = [e for e in ents.values() if e.inuse and not e.isdir and e.recno >= SYSTEM_RECORDS]
    alloc_files = 0
    logical = 0
    named = {}
    zero = nodata = noname = 0
    rep = {}
    for e in files:
        if not e.names:
            noname += 1
        st = e.streams.get("")
        if st is None:
            nodata += 1
        else:
            logical += st.size
            if st.size == 0:
                zero += 1
        for sn, s2 in e.streams.items():
            if not s2.resident:
                alloc_files += sum(n for v, n, l in s2.runs() if l is not None) * cs
            if sn:
                k = "WofCompressedData (komprimierter Inhalt)" if sn == "WofCompressedData" else (
                    "Zone.Identifier (Download-Markierung)" if sn == "Zone.Identifier" else "andere Zusatz-Datenstroeme")
                c = named.setdefault(k, [0, 0])
                c[0] += 1
                c[1] += s2.size
        if e.reparse is not None:
            nm = REPARSE_NAMES.get(e.reparse, f"Reparse-Tag 0x{e.reparse:08X}")
            rep[nm] = rep.get(nm, 0) + 1
    used = None
    e6 = ents.get(6)
    if e6 is not None and "" in e6.streams:
        bmp = b"".join(StreamReader(vol, e6.streams[""]).chunks())[: (vol.boot["clusters"] + 7) // 8]
        used = sum(bin(b).count("1") for b in bmp) * cs if len(bmp) < 400_000_000 else None
    sysb = 0
    for rn in range(SYSTEM_RECORDS):
        e = ents.get(rn)
        if e and rn != 8:
            for s2 in e.streams.values():
                if not s2.resident:
                    sysb += sum(n for v, n, l in s2.runs() if l is not None) * cs
    mft_recs = sum(n for _, n in vol.mft_extents) * cs // vol.rec_size
    log("=== Diagnose: Belegung und Sonderformen ===")
    log(f"  Dateitabelle: {len(vol.mft_extents)} Bereiche, {mft_recs} Eintraege gelesen, "
        f"{sum(1 for e in ents.values() if e.inuse)} davon benutzt")
    log(f"  Dateien: {len(files)}  ·  ohne Namen: {noname}  ·  ohne Datenstrom: {nodata}  ·  mit Groesse 0: {zero}")
    log(f"  Summe der Dateigroessen: {human(logical)}  ·  davon wirklich belegt: {human(alloc_files)}")
    for k, (n, b) in named.items():
        log(f"  {k}: {n} Dateien, {human(b)}")
    for k, n in sorted(rep.items(), key=lambda x: -x[1]):
        log(f"  Besondere Dateien - {k}: {n}")
    gap = None
    if used is not None:
        known = alloc_files + sysb
        gap = used - known
        log(f"  Belegt laut Belegungstabelle: {human(used)}  ·  Dateien + Systemdateien zugeordnet: {human(known)}"
            f"  ·  nicht zugeordnet: {human(max(0, gap))}")
    return {"used": used, "alloc_files": alloc_files, "logical": logical, "sys": sysb, "gap": gap,
            "named": named, "reparse": rep, "zero": zero, "nodata": nodata, "noname": noname, "files": len(files)}



def testdisk_advice(vol, log):
    """Terminal-Ausgabe der Anleitung."""
    log("=== Was TestDisk tun kann ===")
    for l in testdisk_plan(vol):
        if l.startswith("## "):
            log("")
            log("   " + l[3:] + ":")
        elif l[:2] in ("+ ", "x "):
            head, _, expl = l[2:].partition(" || ")
            log(("     [JA]   " if l[0] == "+" else "     [NEIN] ") + head)
            if expl:
                log("            " + expl)
        elif l.startswith("# "):
            log("")
            log("  " + l[2:].upper())
        elif l.startswith("! "):
            log("  ACHTUNG: " + l[2:])
        elif l.startswith("> "):
            log("       -> " + l[2:])
        elif l.startswith("- "):
            log("     " + l[2:])
        elif l:
            log("    " + l)
    alts = alternatives(vol)
    if alts:
        log("")
        log("  STATTDESSEN TUN")
        for a in alts:
            log("")
            log("   " + a["title"] + ":")
            for i, st in enumerate(a["steps"], 1):
                log(f"    {i}. {st}")
    log("")


def do_analyse(img, part, log, deep):
    vol = open_volume(img, part, log, deep)
    add_ptable_findings(img, vol)
    vol._ptable_missing = any(f.code in ("PT_MISSING", "PT_ENTRY_MISSING", "GPT_BOTH", "GPT_ENTRY") for f in vol.findings)
    print_findings(vol, log)
    testdisk_advice(vol, log)
    if any(not e.inuse for e in vol.entries.values()):
        log.progress("Lese Belegungstabelle (fuer den Zustand geloeschter Dateien) ...")
        vol.cluster_bitmap()               # jetzt lesen, solange die Quelle offen ist
        log.end_progress()
    return vol


def do_extract(img, part, log, outdir, deep, deleted, ads, system, windows_safe=True, only=None, vol=None):
    check_target(img, outdir)
    os.makedirs(outdir, exist_ok=True)
    if img.is_device is False and os.path.abspath(outdir).startswith(os.path.abspath(img.path) + os.sep):
        raise RuntimeError("Zielordner darf nicht im Image liegen.")
    if vol is None:
        vol = open_volume(img, part, log, deep)
        print_findings(vol, log)
    else:
        vol = copy.copy(vol)            # eigenes Image fuer diesen Lauf - nie das gemeinsame Objekt umbiegen
        vol.img = img
    warn, need, free, fs = preflight(vol, outdir, deleted, only)
    log(f"Ziel: {outdir}  (Dateisystem: {fs or 'unbekannt'}, frei {human(free)}, benoetigt ca. {human(need)})")
    for w in warn:
        log("  WARNUNG: " + w)
    log(f"Rette Dateien nach: {outdir}" + (f"  (Auswahl: {len(only)} Eintraege)" if only else ""))
    log("  Die Quelle wird dabei nur gelesen; geschrieben wird ausschliesslich in den Zielordner.")
    ex = Extractor(vol, outdir, log, deleted=deleted, ads=ads, system=system, windows_safe=windows_safe)
    stats = ex.run(only=only)
    try:
        ex.write_list(os.path.join(outdir, "_dateiliste.csv"))
    except OSError as e_:
        log(f"  Die Dateiliste konnte nicht gespeichert werden ({e_.strerror}).")
    log("")
    log("=== Rettung abgeschlossen ===")
    log(f"  Ordner: {stats['ordner']}   Dateien vollstaendig: {stats['ok']}   "
        f"unvollstaendig: {stats['unvollstaendig']}   nur Name: {stats['verloren']}   Fehler: {stats['fehler']}")
    if img.read_errors or img.skipped_bytes:
        log(f"  Lesefehler an der Quelle: {human(img.zeroed_bytes)} unlesbar"
            + (f", weitere {human(img.skipped_bytes)} hinter Fehlerserien uebersprungen (nicht versucht)"
               if img.skipped_bytes else "")
            + " - betroffene Dateien stehen als 'unvollstaendig' in der Dateiliste (dort Nullen).")
        if img.skipped_bytes:
            log("  Fuer den letzten Rest: mit ddrescue ein Image ziehen und daraus retten "
                "(oder 'retten ... --alles-lesen', das liest auch in Fehlerserien jeden Block).")
    log(f"  Liste aller Dateien mit Status: {os.path.join(outdir, '_dateiliste.csv')}")
    # Nachkontrolle: liegt jede als gesichert gemeldete Datei wirklich mit richtiger Groesse im Ziel?
    missing, wrong = [], []
    for r in ex.rows:
        if r[2] != "Datei" or r[4] not in ("ok", "unvollstaendig"):
            continue
        fp = long_path(os.path.join(outdir, r[1].split(":", 1)[0] if ":" in r[1] and not IS_WIN else r[1]))
        try:
            if os.path.getsize(fp) != r[3]:
                wrong.append(r[1])
        except OSError:
            missing.append(r[1])
    if missing or wrong:
        log(f"  NACHKONTROLLE: {len(missing)} gesicherte Dateien fehlen im Ziel, {len(wrong)} haben eine falsche Groesse!")
        for x in (missing + wrong)[:10]:
            log(f"     z. B. {x}")
        log("  Moegliche Ursachen: Virenscanner hat sie entfernt, Ziel wurde getrennt, Pfad/Name vom Ziel nicht akzeptiert.")
    else:
        log("  Nachkontrolle: alle gesicherten Dateien liegen mit richtiger Groesse im Ziel.")
    stats["check"] = (len(missing), len(wrong), missing[:20] + wrong[:20])
    tb = getattr(ex, "total_bytes", 0)
    wb = sum(r[3] for r in ex.rows if r[4] in ("ok", "unvollstaendig") and "Hardlink" not in r[5])
    log(f"  Gesichert: {human(wb)} von {human(tb)}" + (f"  ({wb / tb * 100:.0f} %)" if tb else ""))
    for why, n_ in sorted(ex.fail_reasons.items(), key=lambda x: -x[1]):
        log(f"  FEHLER beim Schreiben: {n_} x {why}")
    stats["bytes"] = (wb, tb)
    stats["fail_reasons"] = dict(ex.fail_reasons)
    done_b, el, rt, wt, n = getattr(ex, "speed", (0, 0, 0, 0, 0))
    if el > 1:
        log(f"  Geschwindigkeit: {human(done_b / el)}/s, {n / el:.0f} Dateien/s  "
            f"(Lesen von der Quelle {rt / el * 100:.0f} % der Zeit, Schreiben ins Ziel {wt / el * 100:.0f} %)")
        if rt > 2 * wt and rt / el > 0.5:
            log("  Engpass: die QUELLE. Bei einer Festplatte mit Lesefehlern hilft ein ddrescue-Image; "
                "bei USB 2.0 einen USB-3-Anschluss verwenden.")
        elif wt > 2 * rt and wt / el > 0.5:
            log("  Engpass: das ZIEL. Schnelleres Ziellaufwerk nehmen (intern/USB 3); unter Linux ist ein NTFS-Ziel "
                "bei vielen kleinen Dateien langsam - ext4 oder exFAT ist schneller.")
    stats["speed"] = (done_b, el, rt, wt)
    try:
        with open(os.path.join(outdir, "_bericht.txt"), "w", encoding="utf-8") as f:
            f.write("\n".join(log.lines) + "\n")
    except OSError as e_:
        log(f"  Der Bericht konnte nicht gespeichert werden ({e_.strerror}).")
    return stats


def do_repair(source, mapfile, part_index, log, copy_to, deep, steps_choice, confirm, allow_device=False, part_off=None,
              undo_path=None, thorough=False):
    if is_device_path(source) and copy_to is None and not allow_device:
        raise RuntimeError("Quelle ist eine Festplatte. Direktes Schreiben nur mit ausdruecklicher Freigabe "
                           "(im Menue Geraetenamen eintippen, auf der Kommandozeile --festplatte).")
    target = source
    if copy_to is not None and not str(copy_to).strip():
        raise RuntimeError("Kopie gewaehlt, aber kein Speicherort angegeben - es wurde nichts geschrieben.")
    if copy_to:
        if os.path.abspath(copy_to) == os.path.abspath(source):
            raise RuntimeError("Kopie und Quelle sind dieselbe Datei.")
        if is_device_path(copy_to):
            raise RuntimeError("Die Kopie muss eine Datei sein, keine Festplatte - es wurde nichts geschrieben.")
        if os.path.exists(copy_to):
            raise RuntimeError(f"{copy_to} gibt es schon - bitte einen neuen Dateinamen waehlen.")
        _t = Image(source)
        need = _t.size
        _t.close()
        free = shutil.disk_usage(os.path.dirname(os.path.abspath(copy_to)) or ".").free
        if free < need:
            raise RuntimeError(f"Zu wenig Platz fuer die Kopie ({human(free)} frei, {human(need)} noetig).")
        log(f"Erstelle Arbeitskopie: {copy_to}")
        try:
            sparse_copy(source, copy_to, log)
        except (OSError, Cancelled) as ex:
            try:
                os.remove(copy_to)
            except OSError:
                pass
            raise RuntimeError(f"Kopie fehlgeschlagen ({ex}) - unvollstaendige Kopie entfernt, nichts repariert.")
        target = copy_to
    img = Image(target, mapfile, writable=True)
    parts = find_all_partitions(img, log, thorough=thorough) or [Partition(0, img.size, "ganzes Image")]
    if part_off is not None:
        part = next((q for q in parts if q.off == part_off), None)
        if part is None and not thorough:          # Partition stammt aus der gruendlichen Suche
            parts = find_all_partitions(img, log, thorough=True) or parts
            part = next((q for q in parts if q.off == part_off), None)
        if part is None:
            img.close()
            raise RuntimeError("Die gewaehlte Partition wurde beim erneuten Suchen nicht gefunden - nichts geschrieben.")
    else:
        try:
            part = pick_partition(parts, part_index + 1 if part_index is not None else None)
        except RuntimeError:
            img.close()
            raise
    if part.fs and part.fs not in ("exFAT", "FAT32", "FAT12/16", "ext2/3/4"):
        img.close()
        raise RuntimeError(f"{part.fs}: Reparatur mit diesem Tool nicht moeglich - nichts geschrieben.")
    if part.fs in ("exFAT", "FAT32", "FAT12/16", "ext2/3/4"):
        try:
            do_repair_other(img, part, log, confirm, target, undo_path)
        finally:
            img.close()
        return
    vol = open_volume(img, part, log, deep)
    add_ptable_findings(img, vol)
    print_findings(vol, log)
    rep = Repairer(img, vol, log)
    steps = rep.plan()
    unfixable = [f for f in vol.findings if f.level == "FEHLER" and not f.fix]
    if unfixable:
        log("Nicht automatisch reparierbar (diese Daten bitte mit 'Dateien retten' sichern):")
        for f in unfixable:
            log("  - " + f.text)
        log("")
    if steps_choice is None:
        chosen = [k for k, _, default in steps if default]
    else:
        chosen = steps_choice(steps)
    if not chosen:
        log("Keine Reparatur ausgewaehlt.")
        return
    if not confirm(target, [d for k, d, _ in steps if k in chosen]):
        log("Abgebrochen, nichts geschrieben.")
        return
    upath = undo_path or undo_path_for(target)
    if os.path.isdir(upath):
        upath = os.path.join(upath, os.path.basename(undo_path_for(target)))
    os.makedirs(os.path.dirname(os.path.abspath(upath)) or ".", exist_ok=True)
    try:
        img.undo = UndoLog(upath, target, img.size)
    except OSError as ex:
        raise RuntimeError(f"Rueckgaengig-Datei konnte nicht angelegt werden ({ex}) - es wurde nichts geschrieben.")
    global LAST_UNDO
    LAST_UNDO = upath
    log(f"  Rueckgaengig-Datei: {upath}")
    try:
        done = rep.run(chosen)
    except Exception:
        log(f"  Reparatur unterbrochen. Bereits geaenderte Stellen lassen sich mit {upath} zuruecksetzen.")
        raise
    finally:
        img.undo.close()
    log("=== Reparatur ausgefuehrt ===")
    for d in done:
        log("  " + d)
    log(f"  Sicherung fuer Rueckgaengig: {upath}")
    log(f"  ({img.undo.count} Stellen, {human(img.undo.bytes)}) - damit laesst sich alles genau zuruecksetzen.")
    img.close()
    log("")
    log("Pruefe das reparierte Image erneut ...")
    img2 = Image(target, mapfile)
    p2 = find_partitions(img2, log)
    real = vol.part
    p2 = next((p for p in p2 if p.off == real.off), real)
    vol2 = open_volume(img2, p2, log, deep)
    print_findings(vol2, log)
    log("Tipp: Zum Testen lesend einhaengen:  sudo mount -o ro,loop,offset=%d %s /mnt/test" % (real.off, target))
    img2.close()


# --------------------------------------------------------------------------
# Interaktives Menue
# --------------------------------------------------------------------------

def ask(prompt, default=None):
    d = f" [{default}]" if default not in (None, "") else ""
    try:
        v = input(f"{prompt}{d}: ").strip()
    except EOFError:
        sys.exit(0)
    return v or (default if default is not None else "")


def yes(prompt, default=False):
    v = ask(prompt + (" (J/n)" if default else " (j/N)"), "").lower()
    if not v:
        return default
    return v in ("j", "ja", "y", "yes")


def choose_partition(img, log):
    parts = find_all_partitions(img, log)
    if foreign_only(parts):
        print("\n" + foreign_text(parts))
        if not yes("Trotzdem nach Resten eines frueheren NTFS suchen (ganzes Medium, dauert)?", False):
            raise RuntimeError("Kein NTFS - nichts zu tun.")
        p = Partition(0, img.size, "ganzes Medium")
        p.state = "Tiefensuche"
        return p, True
    while True:
        usable = [p for p in parts if not p.fs]
        print("\nGefundene Partitionen:")
        for i, p in enumerate(parts):
            print(f"  {i + 1}) {p}")
        n = len(parts)
        print(f"  {n + 1}) Gruendlich nach verlorenen Partitionen suchen (jede MB-Grenze, abbrechbar)")
        print(f"  {n + 2}) Keine davon - ganze Platte nach Dateitabellen durchsuchen (dauert, abbrechbar)")
        if any(p.lost for p in parts):
            print("  Hinweis: 'VERLOREN' = nicht in der Partitionstabelle. Beim Reparieren wird sie wieder eingetragen.")
        good = [p for p in usable if "NTFS" in p.state and "kein NTFS" not in p.state and "veraltet" not in p.state]
        dflt = str(parts.index(max(good, key=lambda p: p.size)) + 1) if good else (
            str(parts.index(usable[0]) + 1) if usable else str(n + 2))
        v = ask("Auswahl", dflt)
        if v.isdigit() and 1 <= int(v) <= n:
            p = parts[int(v) - 1]
            return p, "kein NTFS" in p.state
        if v == str(n + 1):
            try:
                parts = find_all_partitions(img, log, thorough=True)
            except KeyboardInterrupt:
                print("\nAbgebrochen.")
            continue
        if v == str(n + 2):
            try:
                found = scan_all_mft(img, log)
                parts += [q for q in found if not any(q.off == x.off for x in parts)]
                parts.sort(key=lambda q: q.off)
            except KeyboardInterrupt:
                print("\nAbgebrochen.")
            continue


def analyse_now(src, mapfile, log, deep_wish):
    img = Image(src, mapfile or None)
    part, deep_needed = choose_partition(img, log)
    deep = deep_needed or deep_wish
    print("\nAnalysiere ...")
    vol = do_analyse(img, part, log, deep)
    img.close()
    return vol, vol.part, deep


def interactive():
    log = Log()
    print("=" * 64)
    print(f"  NTFS-Rettung {VERSION}  -  Analyse, Dateirettung, Reparatur")
    print("=" * 64)
    print("Zuerst wird nur gelesen und analysiert. Geschrieben wird erst,")
    print("wenn ihr eine Reparatur waehlt und ausdruecklich bestaetigt.\n")
    while True:
        print("RAID-Verbund: raid:auto:PLATTE1,PLATTE2,...  (ohne RAID-Kopf: raid:raten:...)")
        src = ask("Pfad zum Image oder zur Festplatte (z. B. platte.img oder /dev/sdb)")
        if src and path_exists(src):
            break
        print("  Nicht gefunden.")
    print("\nddrescue-Mapdatei: nicht noetig, aber empfohlen, wenn es Lesefehler gab. ddrescue fuellt unlesbare")
    print("Stellen mit Nullen - ohne Mapdatei sehen betroffene Dateien 'vollstaendig' aus, obwohl Teile fehlen.")
    print("Mit Mapdatei werden genau diese Dateien als 'unvollstaendig' markiert.")
    mapfile = ask("ddrescue-Mapdatei (Enter = keine)", "")
    if mapfile and not os.path.exists(mapfile):
        print("  Mapdatei nicht gefunden, wird ignoriert.")
        mapfile = ""
    is_dev = is_device_path(src)
    try:
        vol, part, deep = analyse_now(src, mapfile, log, False)
    except RuntimeError as ex:
        print(f"\nFEHLER: {ex}")
        return
    while True:
        rep_steps = Repairer(None, vol, log).plan()
        fixable = [d for k, d, dflt in rep_steps if dflt]
        print("\nWas wollt ihr tun?")
        print("  1) TestDisk-Anleitung fuer diese Fehler anzeigen")
        print(f"  2) Fehler mit diesem Tool reparieren ({len(fixable)} vorgeschlagene Schritte)")
        print("  3) Alle Dateien retten (Quelle bleibt unveraendert)")
        print("  4) Erneut analysieren mit Tiefensuche (findet mehr, dauert laenger)")
        print("  5) Beenden")
        print("  6) Gefundene Dateien anzeigen und einzelne exportieren (nur lesen)")
        print("  7) Fruehere Reparatur rueckgaengig machen")
        print("  8) Rohdateisuche: Dateien an ihrem Inhalt finden (ohne Namen; fuer Geloeschtes/Zerstoertes)")
        print("  9) Image der Quelle erstellen (empfohlen bei defekten Platten; danach mit dem Image arbeiten)")
        c = ask("Auswahl", "3" if not fixable else "2")
        try:
            if c == "7":
                uf = ask("Rueckgaengig-Datei (.ntfsundo)", LAST_UNDO or "")
                if uf and os.path.exists(uf):
                    head, recs = read_undo(uf)
                    print(f"  Vom {head['zeit']}, {len(recs)} Aenderungen, Ziel: {head['ziel']}")
                    if is_dev and ask(f"Festplatte! Zur Freigabe '{src}' eintippen") != src:
                        continue
                    if ask("Zum Zuruecksetzen ZURUECK eintippen") == "ZURUECK":
                        do_undo(src, uf, log, allow_device=is_dev)
                        vol, part, deep = analyse_now(src, mapfile, log, deep)
                continue
            if c == "6":
                dele = yes("Geloeschte Dateien mit anzeigen?", False)
                lsrc = Image(src, mapfile or None)       # die Analyse hat ihre Quelle schon geschlossen
                try:
                    lvol = copy.copy(vol)
                    lvol.img = lsrc
                    ex = Extractor(lvol, ".", Log(quiet=True), deleted=dele)
                    items = sorted(ex.listing(), key=lambda x: x["rel"].lower())
                finally:
                    lsrc.close()
                for it in items:
                    kind = "<Ordner>" if it["isdir"] else human(it["size"])
                    note = f"  ({it['note']})" if it["note"] else ""
                    print(f"{kind:>12}  {it['rel']}{' [geloescht]' if it['deleted'] else ''}{note}")
                print(f"\n{sum(not i['isdir'] for i in items)} Dateien, {sum(i['isdir'] for i in items)} Ordner.")
                sel = ask("Pfade zum Exportieren (mehrere mit ; trennen, Enter = keine)", "")
                if sel:
                    only = [x.strip() for x in sel.split(";") if x.strip()]
                    out = ask("Zielordner (auf einer ANDEREN Platte)", os.path.abspath("export"))
                    img = Image(src, mapfile or None)
                    do_extract(img, part, log, out, deep, dele, False, False, True, only=only, vol=vol)
                    img.close()
            elif c == "1":
                testdisk_advice(vol, log)
            elif c == "2":
                repair_menu(src, mapfile, log, part, deep, is_dev)
                vol, part, deep = analyse_now(src, mapfile, log, deep)
            elif c == "3":
                img = Image(src, mapfile or None)
                out = ask("Zielordner (auf einer ANDEREN Platte)", os.path.abspath("gerettet"))
                deleted = yes("Geloeschte Dateien zusaetzlich retten (Ordner _geloescht)?", False)
                ads = yes("Alternative Datenstroeme (ADS) mitnehmen?", False)
                ws = yes("Namen Windows-tauglich machen (Zeichen wie : ? * ersetzen)?", True)
                do_extract(img, part, log, out, deep, deleted, ads, False, ws)
                img.close()
            elif c == "4":
                vol, part, deep = analyse_now(src, mapfile, log, True)
            elif c == "9":
                out = ask("Image-Datei (auf einer ANDEREN Platte)", os.path.abspath("abbild.img"))
                image_copy(src, out, None, log)
            elif c == "8":
                img = Image(src, mapfile or None)
                out = ask("Zielordner (auf einer ANDEREN Platte)", os.path.abspath("rohdateien"))
                rng = [(part.off, part.off + part.size)]
                if hasattr(vol, "cluster_bitmap") and yes(
                        "Nur im freien Bereich suchen (findet Geloeschtes, liefert keine Doppelten)?", True):
                    rng = free_ranges(vol)
                carve(img, log, out, rng)
                img.close()
            elif c == "5":
                return
        except RuntimeError as ex:
            print(f"\nFEHLER: {ex}")
        except KeyboardInterrupt:
            print("\nAbgebrochen.")


def repair_menu(src, mapfile, log, part, deep, is_dev):
    kind = "die Festplatte" if is_dev else "das Image"
    print(f"\n  1) Direkt in {kind} schreiben: {src}")
    print("  2) Erst eine Kopie anlegen und die Kopie reparieren")
    m = ask("Auswahl", "1")
    copy_to = None
    allow_device = False
    if m == "2":
        base, ext = os.path.splitext(os.path.basename(src))
        copy_to = ask("Pfad fuer die Kopie (Image-Datei)", os.path.abspath(base + ".repariert" + (ext or ".img")))
        if is_dev:
            print("  Hinweis: Fuer Festplatten besser mit ddrescue kopieren; hier wird einfach gelesen.")
    elif m == "1":
        if is_dev:
            print("\n  ACHTUNG: Es wird direkt auf die Festplatte geschrieben.")
            print("  Bei einer Platte mit defekten Sektoren kann jeder Schreibzugriff weiteren Schaden anrichten.")
            print("  Empfohlen: vorher ein Image mit ddrescue und die Dateien gerettet haben.")
            if ask(f"Zum Freigeben den Geraetenamen eintippen ({src})") != src:
                print("  Nicht freigegeben, nichts geschrieben.")
                return
            allow_device = True
    else:
        return

    def pick(steps):
        print("\nMoegliche Reparaturen:")
        for i, (k, d, default) in enumerate(steps):
            print(f"  {i + 1}) [{'x' if default else ' '}] {d}")
        v = ask("Nummern waehlen (z. B. 1,3), 'a' = alle, Enter = vorgeschlagene [x]", "")
        if not v:
            return [k for k, _, dflt in steps if dflt]
        if v.lower() == "a":
            return [k for k, _, _ in steps]
        return [steps[int(x) - 1][0] for x in v.replace(" ", "").split(",")
                if x.isdigit() and 1 <= int(x) <= len(steps)]

    def confirm(target, descs):
        print(f"\nEs wird geschrieben in:\n  {target}")
        for d in descs:
            print("   - " + d)
        return ask("Zum Bestaetigen REPARIEREN eintippen") == "REPARIEREN"

    target = copy_to or src
    dflt = undo_path_for(target)
    up = ask("Rueckgaengig-Datei speichern unter (Datei oder Ordner; nicht auf der reparierten Platte)", dflt)
    do_repair(src, mapfile or None, None, log, copy_to, deep, pick, confirm,
              allow_device=allow_device, part_off=part.off, undo_path=up or dflt)


# --------------------------------------------------------------------------
# Grafische Oberflaeche (Tkinter, Linux + Windows)
# --------------------------------------------------------------------------

def run_gui():
    import queue
    import threading
    import tkinter as tk
    import tkinter.font as tkfont
    from tkinter import ttk, filedialog, messagebox

    # ---------- Farben ----------
    C = {
        "bg": "#f3f5f8", "card": "#ffffff", "line": "#dde2ea", "text": "#1d2733", "muted": "#647184",
        "head": "#17324d", "head2": "#9fb8d1", "accent": "#1f6feb", "accent_dk": "#1858c4",
        "ok": "#1a7f37", "ok_bg": "#e6f4ea", "err": "#c62828", "err_bg": "#fdecea",
        "warn": "#9a6700", "warn_bg": "#fff4d6", "info": "#1f6feb", "info_bg": "#e8f0fe",
    }

    # Klartext fuer die Befunde
    FRIENDLY = FRIENDLY_TEXT

    class App:
        def __init__(self, root):
            self.root = root
            self.q = queue.Queue()
            self.vol = self.part = None
            self.deep = False
            self.busy = False
            self.src_used = self.map_used = None
            root.title(f"NTFS-Rettung {VERSION}")
            root.geometry("1040x720")
            root.minsize(860, 600)
            root.configure(bg=C["bg"])
            self._fonts()
            self._style()

            # ---------- Kopfzeile ----------
            head = tk.Frame(root, bg=C["head"])
            head.pack(fill="x")
            tk.Label(head, text="NTFS-Rettung", bg=C["head"], fg="white", font=self.f_title).pack(side="left", padx=(20, 10), pady=12)
            tk.Label(head, text="Dateien finden  ·  sichern  ·  reparieren", bg=C["head"], fg=C["head2"],
                     font=self.f_body).pack(side="left", pady=12)
            self.mode_lbl = tk.Label(head, font=self.f_bold, padx=10, pady=3)
            self.mode_lbl.pack(side="right", padx=(0, 20))
            self.set_mode(False)
            self.admin_lbl = tk.Label(head, bg=C["head"], fg=C["head2"], font=self.f_small)
            self.admin_lbl.pack(side="right", padx=12)
            if not is_admin():
                self.admin_lbl.configure(text="Fuer Festplatten als " + ("Administrator" if IS_WIN else "root (sudo)") + " starten")

            self.step_lbls = []

            # ---------- Reiter ----------
            self.nb = ttk.Notebook(root, style="Big.TNotebook")
            self.nb.pack(fill="both", expand=True, padx=20, pady=(14, 0))
            self.t_start = tk.Frame(self.nb, bg=C["bg"])
            self.t_res = tk.Frame(self.nb, bg=C["bg"])
            self.t_files = tk.Frame(self.nb, bg=C["bg"])
            self.t_log = tk.Frame(self.nb, bg=C["bg"])
            self.nb.add(self.t_start, text="  1  Quelle  ")
            self.nb.add(self.t_res, text="  2  Ergebnis  ")
            self.nb.add(self.t_files, text="  3  Dateien  ")
            self.nb.add(self.t_log, text="  Details  ")
            self.nb.bind("<<NotebookTabChanged>>", lambda e: self._update_steps())
            self._build_start()
            self._build_result()
            self._build_files()
            self._build_log()

            # ---------- Statusleiste ----------
            bar = tk.Frame(root, bg=C["bg"])
            bar.pack(fill="x", padx=20, pady=10)
            self.pb = ttk.Progressbar(bar, mode="indeterminate", length=180, style="Thin.Horizontal.TProgressbar")
            self.status = tk.StringVar(value="Bereit. Es wird nur gelesen, bis ihr ausdruecklich reparieren waehlt.")
            self.status_lbl = tk.Label(bar, textvariable=self.status, bg=C["bg"], fg=C["muted"], font=self.f_small)
            self.status_lbl.pack(side="left")
            self.cancel_ev = threading.Event()
            self.last_step = ""
            self.b_cancel = ttk.Button(bar, text="Abbrechen", command=self.cancel_ev.set)
            self._update_steps()
            root.after(100, self.poll)

        def set_mode(self, writing, target=""):
            """Feste Anzeige oben rechts: liest nur / schreibt gerade."""
            if writing:
                self.mode_lbl.configure(text=f"SCHREIBT IN DIE QUELLE: {os.path.basename(target) or target}",
                                        bg=C["err"], fg="white")
            else:
                self.mode_lbl.configure(text="", bg=C["head"], fg=C["head"])   # Normalfall: nichts anzeigen

        # ================= Aussehen =================
        def _fonts(self):
            fam = "Segoe UI" if IS_WIN else None
            if fam is None:
                avail = set(f.lower() for f in tkfont.families())
                for cand in ("Ubuntu", "Cantarell", "Noto Sans", "DejaVu Sans", "Liberation Sans", "Helvetica"):
                    if cand.lower() in avail:
                        fam = cand
                        break
                fam = fam or "Helvetica"
            mono = "Consolas" if IS_WIN else "DejaVu Sans Mono"
            for name in ("TkDefaultFont", "TkTextFont", "TkMenuFont", "TkHeadingFont"):
                try:
                    tkfont.nametofont(name).configure(family=fam, size=10)
                except tk.TclError:
                    pass
            self.f_body = (fam, 10)
            self.f_small = (fam, 9)
            self.f_bold = (fam, 10, "bold")
            self.f_h2 = (fam, 13, "bold")
            self.f_h1 = (fam, 17, "bold")
            self.f_title = (fam, 16, "bold")
            self.f_mono = (mono, 9)

        def _style(self):
            st = ttk.Style()
            try:
                st.theme_use("clam")
            except tk.TclError:
                pass
            st.configure(".", background=C["bg"], foreground=C["text"])
            st.configure("Big.TNotebook", background=C["bg"], borderwidth=0, tabmargins=(0, 0, 0, 0))
            st.configure("Big.TNotebook.Tab", padding=(14, 7), font=self.f_bold, background="#e3e8ef",
                         foreground=C["muted"], borderwidth=0)
            st.map("Big.TNotebook.Tab", background=[("selected", C["card"]), ("disabled", "#eceff3")],
                   foreground=[("selected", C["text"]), ("disabled", "#b5bdc8")])
            st.configure("Primary.TButton", font=self.f_bold, padding=(18, 9), background=C["accent"],
                         foreground="white", borderwidth=0)
            st.map("Primary.TButton", background=[("active", C["accent_dk"]), ("disabled", "#b9c8e6")],
                   foreground=[("disabled", "#eef2f8")])
            st.configure("Big.TButton", font=self.f_body, padding=(16, 9), background=C["card"],
                         bordercolor=C["line"])
            st.configure("TButton", padding=(10, 5))
            st.configure("Card.TCheckbutton", background=C["card"])
            st.configure("Card.TRadiobutton", background=C["card"])
            st.configure("Treeview", rowheight=24, font=self.f_body, background=C["card"], fieldbackground=C["card"])
            st.configure("Treeview.Heading", font=self.f_bold, padding=(6, 5), background="#eef1f5")
            st.configure("Thin.Horizontal.TProgressbar", thickness=6, background=C["accent"], troughcolor="#e3e8ef")

        def card(self, parent, **pack):
            f = tk.Frame(parent, bg=C["card"], highlightbackground=C["line"], highlightthickness=1)
            f.pack(**pack)
            return f

        def _update_steps(self):
            if not hasattr(self, "guide_rows"):
                return
            have_src = bool(self.src.get().strip()) if hasattr(self, "src") else False
            state = [True, have_src, self.vol is not None, self.vol is not None, self.vol is not None]
            done = [have_src, self.vol is not None, False, False, False]
            for (num, tl), ok, dn in zip(self.guide_rows, state, done):
                if dn:
                    num.configure(bg=C["ok"], fg="white")
                    tl.configure(fg=C["ok"])
                elif ok:
                    num.configure(bg=C["accent"], fg="white")
                    tl.configure(fg=C["text"])
                else:
                    num.configure(bg="#e3e8ef", fg="#9aa5b4")
                    tl.configure(fg="#9aa5b4")
            if self.vol is not None:
                self.guide_note.configure(text="Analyse fertig - weiter im Reiter '2 Ergebnis'.",
                                          bg=C["ok_bg"], fg=C["ok"])

        # ================= Reiter 1: Quelle =================
        def _build_start(self):
            wrap = tk.Frame(self.t_start, bg=C["bg"])
            wrap.pack(fill="both", expand=True, pady=16)
            guide = tk.Frame(wrap, bg=C["card"], highlightbackground=C["line"], highlightthickness=1)
            guide.pack(side="right", fill="y", padx=(14, 2))
            gi = tk.Frame(guide, bg=C["card"])
            gi.pack(fill="both", padx=20, pady=20)
            tk.Label(gi, text="So geht's", bg=C["card"], font=self.f_h2).pack(anchor="w", pady=(0, 10))
            self.guide_rows = []
            for nr, title, txt in (
                    ("1", "Quelle waehlen", "Image oder Festplatte."),
                    ("2", "Analyse starten", "Liest nur - es wird nichts veraendert."),
                    ("3", "Ergebnis ansehen", "Was ist kaputt? Was laesst sich beheben?"),
                    ("4", "Dateien sichern", "Gefundene Dateien auf eine andere Platte kopieren. Liest nur."),
                    ("5", "Reparieren (optional)", "Schreibt erst nach Bestaetigung und legt vorher automatisch "
                                                   "eine Sicherung zum Rueckgaengigmachen an.")):
                r = tk.Frame(gi, bg=C["card"])
                r.pack(fill="x", pady=5)
                num = tk.Label(r, text=f" {nr} ", font=self.f_bold, width=3)
                num.pack(side="left", anchor="n")
                t = tk.Frame(r, bg=C["card"])
                t.pack(side="left", padx=10, fill="x")
                tl = tk.Label(t, text=title, bg=C["card"], font=self.f_bold, anchor="w")
                tl.pack(anchor="w")
                tk.Label(t, text=txt, bg=C["card"], fg=C["muted"], font=self.f_small, wraplength=230,
                         justify="left").pack(anchor="w")
                self.guide_rows.append((num, tl))
            self.guide_note = tk.Label(gi, bg=C["warn_bg"], fg=C["warn"], font=self.f_small, wraplength=270,
                                       justify="left", text="Schritte 3 bis 5 werden nach der Analyse freigeschaltet.")
            self.guide_note.pack(fill="x", pady=(14, 0), ipady=6, ipadx=6)
            c = self.card(wrap, fill="both", expand=True, padx=2)
            inner = tk.Frame(c, bg=C["card"])
            inner.pack(fill="x", padx=28, pady=24)
            tk.Label(inner, text="Was soll untersucht werden?", bg=C["card"], font=self.f_h1).pack(anchor="w")
            tk.Label(inner, text="Waehlt ein Image (z. B. von ddrescue) oder direkt eine Festplatte. "
                                 "Die Quelle wird dabei nur gelesen.",
                     bg=C["card"], fg=C["muted"], font=self.f_body, wraplength=560, justify="left",
                     anchor="w").pack(anchor="w", fill="x", pady=(4, 18))
            row = tk.Frame(inner, bg=C["card"])
            row.pack(anchor="w")
            self.src_row = row
            ttk.Button(row, text="Image-Datei waehlen ...", style="Big.TButton", command=self.pick_file).pack(side="left")
            ttk.Button(row, text="Festplatte waehlen ...", style="Big.TButton", command=self.pick_disk).pack(side="left", padx=10)
            ttk.Button(row, text="RAID-Verbund ...", command=self.raid_dialog).pack(side="left")

            self.src = tk.StringVar()
            self.src.trace_add("write", lambda *a: self._src_changed())
            self.src_box = tk.Frame(inner, bg=C["info_bg"])
            self.src_lbl = tk.Label(self.src_box, bg=C["info_bg"], fg=C["text"], font=self.f_bold, anchor="w", justify="left")
            self.src_lbl.pack(fill="x", padx=12, pady=8)

            adv = tk.Frame(inner, bg=C["card"])
            adv.pack(fill="x", pady=(18, 0))
            tk.Label(adv, text="Optional", bg=C["card"], fg=C["muted"], font=self.f_small).pack(anchor="w")
            r2 = tk.Frame(adv, bg=C["card"])
            r2.pack(fill="x", pady=4)
            self.mapf = tk.StringVar()
            ttk.Button(r2, text="ddrescue-Mapdatei ...", command=self.pick_map).pack(side="left")
            self.map_lbl = tk.Label(r2, text="keine gewaehlt", bg=C["card"], fg=C["muted"], font=self.f_small)
            self.map_lbl.pack(side="left", padx=10)
            tk.Label(adv, text="Nicht noetig, aber empfohlen, wenn ddrescue Lesefehler hatte: ddrescue fuellt unlesbare "
                               "Stellen mit Nullen. Ohne Mapdatei sehen betroffene Dateien 'vollstaendig' aus, sind aber "
                               "z. B. halb grau. Mit Mapdatei markiert das Tool genau diese Dateien als 'unvollstaendig' "
                               "und warnt, wenn die Dateitabelle betroffen ist.",
                     bg=C["card"], fg=C["muted"], font=self.f_small, wraplength=560, justify="left").pack(anchor="w", pady=(0, 4))
            self.deep_var = tk.BooleanVar(value=False)
            ttk.Checkbutton(adv, text="Gruendliche Suche (dauert laenger, findet auch Dateien aus beschaedigten Bereichen)",
                            variable=self.deep_var, style="Card.TCheckbutton").pack(anchor="w", pady=(6, 0))

            last = tk.Frame(inner, bg=C["card"])
            last.pack(fill="x", pady=(22, 0))
            self.b_an = ttk.Button(last, text="Analyse starten   ›", style="Primary.TButton",
                                   command=self.analyse, state="disabled")
            self.b_an.pack(side="right")
            ttk.Button(last, text="Experten-Werkzeuge ...", command=self.expert_dialog).pack(side="left")
            tk.Label(last, text="Zustand (SMART), Image erstellen, Rohdateisuche, jeden Sektor durchsuchen",
                     bg=C["card"], fg=C["muted"], font=self.f_small).pack(side="left", padx=10)

        # ================= Experten-Werkzeuge =================
        def expert_dialog(self):
            src = self.src.get().strip()
            mapf = self.mapf.get().strip() or None
            if not src or not path_exists(src):
                messagebox.showinfo("Experten-Werkzeuge", "Bitte zuerst oben eine Quelle waehlen (Image, Festplatte oder RAID-Verbund).")
                return
            d, inner = self.dialog("Experten-Werkzeuge", 640)
            tk.Label(inner, text=f"Quelle: {src}", bg=C["card"], fg=C["muted"], font=self.f_small, wraplength=600,
                     justify="left").pack(anchor="w", pady=(0, 8))

            def show_log(_=None):
                self.nb.select(self.t_log)

            def health():
                d.destroy()

                def job(log):
                    im = Image(src, mapf)
                    try:
                        media_report(im, log)
                        return getattr(im, "health", "ok") if im.is_device else None
                    finally:
                        im.close()

                def done(level):
                    show_log()
                    if level is None:
                        messagebox.showinfo("Zustand", "Die Quelle ist eine Image-Datei - SMART gibt es nur fuer Laufwerke.")
                    elif level == "kritisch":
                        messagebox.showwarning("Zustand", "Das Laufwerk ist in KRITISCHEM Zustand.\n\nEmpfehlung: jetzt zuerst "
                                               "ein Image erstellen (Experten-Werkzeuge) und nur noch mit dem Image arbeiten.")
                    else:
                        messagebox.showinfo("Zustand", "Einzelheiten stehen im Protokoll." if level != "ok"
                                            else "Keine kritischen SMART-Werte gefunden. Einzelheiten im Protokoll.")
                self.run_bg("Pruefe Datentraeger (Art und SMART) ...", job, done)

            def make_image():
                out = filedialog.asksaveasfilename(title="Image speichern unter (bitte auf einer ANDEREN Platte)",
                                                   initialfile="abbild.img", defaultextension=".img")
                if not out:
                    return
                d.destroy()

                def done(r):
                    show_log()
                    if r and messagebox.askyesno("Image fertig", f"Das Image liegt in:\n{r['dst']}\n\n"
                                                 + (f"{human(r['lost'])} waren unlesbar (Mapdatei wurde angelegt).\n\n" if r["lost"] else "")
                                                 + "Ab jetzt mit dem Image weiterarbeiten (empfohlen)?"):
                        self.src.set(r["dst"])
                        if r["lost"]:
                            self.mapf.set(r["map"])
                            self.map_lbl.configure(text=r["map"], fg=C["text"])
                self.run_bg("Erstelle Image ... (Abbrechen jederzeit moeglich, spaeter fortsetzbar)",
                            lambda log: image_copy(src, out, None, log), done)

            def raw_files():
                out = filedialog.askdirectory(title="Rohdateisuche: gefundene Dateien speichern nach ... (ANDERE Platte)")
                if not out:
                    return
                d.destroy()

                def job(log):
                    im = Image(src, mapf)
                    try:
                        media_report(im, log)
                        return carve(im, log, out)
                    finally:
                        im.close()
                self.run_bg("Rohdateisuche ... (Abbrechen jederzeit moeglich)", job,
                            lambda r: (show_log(), messagebox.showinfo(
                                "Fertig", f"{sum((r or {}).values())} Dateien gefunden (ohne Namen, nach Typ sortiert).\nOrdner: {out}")))

            def every_sector():
                d.destroy()

                def job(log):
                    im = Image(src, mapf)
                    try:
                        return find_all_partitions(im, log, thorough=True, full=True)
                    finally:
                        im.close()
                self.run_bg("Partitionssuche ueber jeden Sektor ... (Abbrechen jederzeit moeglich)", job,
                            lambda found: self._choose(found, src, mapf, self.deep_var.get()) if found else
                            messagebox.showinfo("Partitionssuche", "Keine Partition gefunden - Rohdateisuche versuchen."))
            for txt, sub_, cmd in (
                    ("Datentraeger pruefen (Art + SMART)", "Zeigt HDD/SSD/USB/SD und warnt bei kritischen SMART-Werten.", health),
                    ("Image erstellen ...", "Kopiert die Quelle schonend in eine Datei (mit Mapdatei, fortsetzbar). "
                                            "Bei defekten Platten der erste Schritt.", make_image),
                    ("Rohdateisuche ...", "Findet Dateien an ihrem Inhalt, wenn kein Dateisystem mehr hilft "
                                          "(Fotos, Dokumente, Videos - ohne Namen).", raw_files),
                    ("Partitionen: jeden Sektor durchsuchen", "Liest die ganze Quelle, auch das Innere intakter Partitionen "
                                                              "(findet alte Partitionen von vor einer Neuformatierung).", every_sector)):
                fr = tk.Frame(inner, bg=C["card"])
                fr.pack(fill="x", pady=4)
                ttk.Button(fr, text=txt, width=38, command=cmd).pack(side="left")
                tk.Label(fr, text=sub_, bg=C["card"], fg=C["muted"], font=self.f_small, wraplength=330,
                         justify="left").pack(side="left", padx=10)
            allv = tk.BooleanVar(value=Image.skip_max == 0)

            def toggle():
                Image.skip_max = 0 if allv.get() else 1 << 20
            ttk.Checkbutton(inner, text="Hinter Serien von Lesefehlern nichts ueberspringen (holt den letzten Rest, "
                                        "ist langsam und belastet defekte Platten)", variable=allv, command=toggle,
                            style="Card.TCheckbutton").pack(anchor="w", pady=(10, 0))
            ttk.Button(inner, text="Schliessen", command=d.destroy).pack(anchor="e", pady=(12, 0))

        def raid_dialog(self):
            d, inner = self.dialog("RAID-Verbund als Quelle", 640)
            tk.Label(inner, text="Alle Platten/Images des Verbunds eintragen - eine pro Zeile, in der Reihenfolge des "
                                 "Verbunds, wenn bekannt. Fuer eine fehlende Platte das Wort  fehlt  eintragen.",
                     bg=C["card"], fg=C["muted"], font=self.f_small, wraplength=600, justify="left").pack(anchor="w")
            txt = tk.Text(inner, height=6, width=70)
            txt.pack(fill="x", pady=8)
            cur = self.src.get().strip()
            if cur.lower().startswith("raid:"):
                try:
                    txt.insert("end", "\n".join(n or "fehlt" for n in parse_raid_spec(cur)[1]) + "\n")
                except RuntimeError:
                    pass
            row = tk.Frame(inner, bg=C["card"])
            row.pack(fill="x")

            def add_file():
                for p in filedialog.askopenfilenames(title="Images des Verbunds waehlen", parent=d):
                    txt.insert("end", p + "\n")

            def add_disk():
                disks = list_disks()
                if not disks:
                    messagebox.showinfo("Festplatten", "Keine Festplatten gefunden (als Administrator/root starten).", parent=d)
                    return
                d2, in2 = self.dialog("Platten des Verbunds waehlen")
                lb = tk.Listbox(in2, selectmode="extended", width=70, height=min(12, len(disks)))
                for path, size, desc in disks:
                    lb.insert("end", f"{path}   {human(size)}   {desc}")
                lb.pack(pady=8)

                def take():
                    for i in lb.curselection():
                        txt.insert("end", disks[i][0] + "\n")
                    d2.destroy()
                ttk.Button(in2, text="Hinzufuegen", style="Primary.TButton", command=take).pack(anchor="e")
            ttk.Button(row, text="Image-Dateien hinzufuegen ...", command=add_file).pack(side="left")
            ttk.Button(row, text="Festplatten hinzufuegen ...", command=add_disk).pack(side="left", padx=8)
            ttk.Button(row, text="Fehlende Platte", command=lambda: txt.insert("end", "fehlt\n")).pack(side="left")
            mode = tk.StringVar(value="auto")
            for val, lab in (("auto", "Automatisch (Linux-Software-RAID: Level, Reihenfolge und Chunk stehen auf den Platten)"),
                             ("raten", "Aufbau durch Probieren bestimmen (Hardware-/Mainboard-RAID 0, 5, 6, 10 ohne lesbaren Kopf)"),
                             ("manuell", "Von Hand:")):
                tk.Radiobutton(inner, text=lab, value=val, variable=mode, bg=C["card"], activebackground=C["card"],
                               highlightthickness=0, font=self.f_small, anchor="w").pack(anchor="w", pady=(6, 0))
            man = tk.Frame(inner, bg=C["card"])
            man.pack(anchor="w", padx=24)
            lv, ck, ly = tk.StringVar(value="5"), tk.StringVar(value="64"), tk.StringVar(value="ls")
            for lab, var, vals in (("Level", lv, ("0", "1", "4", "5", "6", "10", "linear")), ("Chunk KB", ck, ("4", "8", "16", "32", "64", "128", "256", "512", "1024")),
                                   ("Layout", ly, ("ls", "la", "rs", "ra", "n2", "f2", "o2", "-"))):
                tk.Label(man, text=lab, bg=C["card"], font=self.f_small).pack(side="left", padx=(0, 4))
                ttk.Combobox(man, textvariable=var, values=vals, width=7).pack(side="left", padx=(0, 12))

            def ok():
                names = [x.strip() for x in txt.get("1.0", "end").splitlines() if x.strip()]
                if len(names) < 2 and mode.get() != "manuell":
                    messagebox.showinfo("RAID", "Bitte mindestens zwei Mitglieder eintragen.", parent=d)
                    return
                m = mode.get()
                spec = (f"raid:{m}:" if m != "manuell" else f"raid:{lv.get()}:{ck.get()}:{ly.get()}:") + ",".join(names)
                d.destroy()

                def job(log):
                    im = Image(spec)
                    try:
                        for note in im.notes:
                            log("  " + note)
                        return im.spec, list(im.notes)
                    finally:
                        im.close()

                def done(r):
                    self.src.set(r[0])
                    messagebox.showinfo("RAID-Verbund", "\n".join(r[1]) + "\n\nDer Verbund ist jetzt als Quelle eingetragen - "
                                        "weiter mit 'Analyse starten'. Er wird nur gelesen.")
                self.run_bg("Setze RAID-Verbund zusammen ... (Probieren kann einige Minuten dauern)", job, done)
            btn = tk.Frame(inner, bg=C["card"])
            btn.pack(fill="x", pady=(14, 0))
            ttk.Button(btn, text="Uebernehmen", style="Primary.TButton", command=ok).pack(side="right")
            ttk.Button(btn, text="Abbrechen", command=d.destroy).pack(side="right", padx=8)

        def _src_changed(self):
            s = self.src.get().strip()
            if s:
                kind = "RAID-Verbund" if s.lower().startswith("raid:") else (
                    "Festplatte" if is_device_path(s) else "Image")
                self.src_lbl.configure(text=f"{kind}:  {s}")
                self.src_box.pack(fill="x", pady=(16, 0), after=self.src_row)
                self.b_an.configure(state="normal")
                self._update_steps()
            else:
                self.src_box.pack_forget()
                self.b_an.configure(state="disabled")

        # ================= Reiter 2: Ergebnis =================
        def locked(self, parent, what):
            f = tk.Frame(parent, bg=C["bg"])
            box = tk.Frame(f, bg=C["card"], highlightbackground=C["line"], highlightthickness=1)
            box.place(relx=0.5, rely=0.4, anchor="center")
            inner = tk.Frame(box, bg=C["card"])
            inner.pack(padx=40, pady=30)
            tk.Label(inner, text="Noch gesperrt", bg=C["card"], fg=C["muted"], font=self.f_h1).pack()
            tk.Label(inner, text=f"{what}\nzeigen wir, sobald die Analyse gelaufen ist.", bg=C["card"],
                     fg=C["muted"], font=self.f_body, justify="center").pack(pady=(8, 16))
            ttk.Button(inner, text="Zu Schritt 1: Quelle waehlen", style="Primary.TButton",
                       command=lambda: self.nb.select(self.t_start)).pack()
            return f

        def _build_result(self):
            self.res_wrap = tk.Frame(self.t_res, bg=C["bg"])
            self.res_wrap.pack(fill="both", expand=True, pady=16)
            self.locked(self.res_wrap, "Das Ergebnis und die Moeglichkeiten\n(Sichern, Reparieren, TestDisk)").pack(fill="both", expand=True)

        def show_result(self):
            for w in self.res_wrap.winfo_children():
                w.destroy()
            vol = self.vol
            errs = [f for f in vol.findings if f.level == "FEHLER"]
            warns = [f for f in vol.findings if f.level == "WARNUNG"]
            s = getattr(vol, "stats", {})
            foreign = isinstance(vol, ForeignVol)
            fixable = vol.step_texts if foreign else [d for k, d, dflt in Repairer(None, vol, None).plan() if dflt]
            if errs:
                bg, fg, title = C["err_bg"], C["err"], f"{len(errs)} Problem{'e' if len(errs) > 1 else ''} gefunden"
                sub = "Eure Dateien koennen trotzdem gesichert werden - am besten zuerst."
            elif warns:
                bg, fg, title = C["warn_bg"], C["warn"], "Kleinere Auffaelligkeiten"
                sub = "Das Dateisystem ist lesbar. Die Hinweise unten sind meist harmlos."
            else:
                bg, fg, title = C["ok_bg"], C["ok"], "Alles in Ordnung"
                sub = "Keine Fehler im Dateisystem gefunden."
            ban = tk.Frame(self.res_wrap, bg=bg)
            ban.pack(fill="x", padx=2)
            tk.Label(ban, text=title, bg=bg, fg=fg, font=self.f_h1).pack(anchor="w", padx=22, pady=(16, 0))
            tk.Label(ban, text=sub + "  Bei der Analyse wurde nur gelesen - an der Quelle wurde nichts veraendert.",
                     bg=bg, fg=C["text"], font=self.f_body).pack(anchor="w", padx=22, pady=(2, 4))
            label = ""
            e3 = vol.entries.get(3)
            if e3 and e3.label:
                label = f"Laufwerk '{e3.label}'  ·  "
            if foreign:
                label = f"{vol.fs}  ·  "
            if s:
                tk.Label(ban, text=f"{label}{s['files']} Dateien  ·  {s['dirs']} Ordner  ·  Partition {human(vol.part.size)}"
                         + (f"  ·  {s['deleted']} geloeschte gefunden" if s['deleted'] else ""),
                         bg=bg, fg=C["muted"], font=self.f_small).pack(anchor="w", padx=22, pady=(0, 2))
                d = getattr(vol, "diag", None)
                if d and d.get("used"):
                    known = d["used"] - max(0, d["gap"] or 0)
                    pct = known / d["used"] * 100 if d["used"] else 0
                    tk.Label(ban, text=f"Belegt: {human(d['used'])}  ·  davon in gefundenen Dateien: {human(known)} "
                                       f"({pct:.0f} %)", bg=bg, fg=C["ok"] if pct >= 90 else C["err"],
                             font=self.f_bold).pack(anchor="w", padx=22, pady=(0, 14))

            if vol.findings:
                lc = self.card(self.res_wrap, fill="x", padx=2, pady=(12, 0))
                li = tk.Frame(lc, bg=C["card"])
                li.pack(fill="x", padx=22, pady=14)
                order = {"FEHLER": 0, "WARNUNG": 1, "INFO": 2}
                for f in sorted(vol.findings, key=lambda x: order.get(x.level, 3))[:8]:
                    col = {"FEHLER": C["err"], "WARNUNG": C["warn"]}.get(f.level, C["info"])
                    r = tk.Frame(li, bg=C["card"])
                    r.pack(fill="x", pady=3)
                    tk.Frame(r, bg=col, width=10, height=10).pack(side="left", anchor="n", pady=5)
                    import re as _re
                    m = _re.match(r"\D*?(\d+) ", f.text)
                    txt = FRIENDLY.get(f.code, f.text)
                    if m and f.code in FRIENDLY and f.code not in ("SYS_MISSING",):
                        txt += f"  ({m.group(1)})"
                    tk.Label(r, text=txt, bg=C["card"], fg=C["text"], font=self.f_body,
                             wraplength=900, justify="left").pack(side="left", padx=8, anchor="w")
                    if f.fix:
                        tk.Label(r, text="reparierbar", bg=C["ok_bg"], fg=C["ok"], font=self.f_small).pack(side="right", padx=4)
                leg = tk.Frame(li, bg=C["card"])
                leg.pack(anchor="w", pady=(8, 0))
                for col, t in ((C["err"], "Fehler"), (C["warn"], "Hinweis"), (C["info"], "nur Information")):
                    tk.Frame(leg, bg=col, width=8, height=8).pack(side="left", padx=(0, 4))
                    tk.Label(leg, text=t, bg=C["card"], fg=C["muted"], font=self.f_small).pack(side="left", padx=(0, 14))
                if len(vol.findings) > 8:
                    tk.Label(li, text=f"... und {len(vol.findings) - 8} weitere (siehe Details)", bg=C["card"],
                             fg=C["muted"], font=self.f_small).pack(anchor="w", pady=(4, 0))

            tk.Label(self.res_wrap, text="Wie geht es weiter?", bg=C["bg"], font=self.f_h2).pack(anchor="w", pady=(18, 8))
            tiles = tk.Frame(self.res_wrap, bg=C["bg"])
            tiles.pack(fill="x")
            for i in range(3):
                tiles.columnconfigure(i, weight=1, uniform="t")
            self._tile(tiles, 0, "Dateien ansehen & sichern", "EMPFOHLEN",
                       "Alle gefundenen Dateien anzeigen und auf eine andere Platte kopieren. Liest nur.",
                       "Dateien oeffnen", lambda: self.nb.select(self.t_files), primary=True)
            self._tile(tiles, 1, "Reparieren", f"{len(fixable)} SCHRITT{'E' if len(fixable) != 1 else ''}" if fixable else "",
                       ("Bootsektor/Superblock aus der Sicherung, FAT-Kopien. Schreibt erst nach Bestaetigung."
                        if foreign else
                        "Partitionstabelle, Bootsektor und MFT automatisch beheben. Schreibt erst nach Bestaetigung.")
                       if fixable else "Hier gibt es nichts automatisch zu reparieren.",
                       "Reparieren ...", self.repair_dialog, enabled=bool(fixable) or (bool(errs) and not foreign))
            if foreign:
                self._tile(tiles, 2, "Mit TestDisk beheben", "",
                           "Die TestDisk-Anleitung gibt es fuer NTFS. Hier helfen Retten und Reparieren direkt.",
                           "Anleitung zeigen", self.testdisk, enabled=False)
            else:
                self._tile(tiles, 2, "Mit TestDisk beheben", "",
                           "Schritt-fuer-Schritt-Anleitung, was TestDisk davon kann und welche Menues ihr braucht.",
                           "Anleitung zeigen", self.testdisk)
            low = tk.Frame(self.res_wrap, bg=C["bg"])
            low.pack(fill="x", pady=(12, 0))
            if LAST_UNDO:
                tk.Label(low, text="Jede Reparatur wird automatisch gesichert und kann zurueckgesetzt werden.",
                         bg=C["bg"], fg=C["muted"], font=self.f_small).pack(side="left")
            ttk.Button(low, text="Reparatur rueckgaengig machen ...", command=self.undo_dialog).pack(side="right")

        def _tile(self, parent, col, title, badge, text, btn, cmd, primary=False, enabled=True):
            f = tk.Frame(parent, bg=C["card"], highlightbackground=C["accent"] if primary else C["line"],
                         highlightthickness=2 if primary else 1)
            f.grid(row=0, column=col, sticky="nsew", padx=(2 if col == 0 else 8, 2))
            inner = tk.Frame(f, bg=C["card"])
            inner.pack(fill="both", expand=True, padx=18, pady=16)
            bl = tk.Label(inner, text=f" {badge} " if badge else " ", bg=(C["accent"] if primary else C["ok_bg"]) if badge else C["card"],
                          fg="white" if primary else C["ok"], font=self.f_small)
            bl.pack(anchor="w")
            tk.Label(inner, text=title, bg=C["card"], font=self.f_h2).pack(anchor="w", pady=(4, 0))
            tk.Label(inner, text=text, bg=C["card"], fg=C["muted"], font=self.f_body, wraplength=270,
                     justify="left", anchor="w").pack(anchor="w", pady=(8, 14), fill="x")
            b = ttk.Button(inner, text=btn, style="Primary.TButton" if primary else "Big.TButton", command=cmd)
            b.pack(anchor="w", side="bottom")
            if not enabled:
                b.configure(state="disabled")

        # ================= Reiter 3: Dateien =================
        def _build_files(self):
            self.files_lock = self.locked(self.t_files, "Die gefundenen Dateien")
            self.files_lock.pack(fill="both", expand=True)
            self.files_body = tk.Frame(self.t_files, bg=C["bg"])
            w = self.files_body
            top = tk.Frame(w, bg=C["bg"])
            top.pack(fill="x", pady=(14, 8))
            tk.Label(top, text="Gefundene Dateien", bg=C["bg"], font=self.f_h2).pack(side="left")
            self.f_count = tk.StringVar()
            tk.Label(top, textvariable=self.f_count, bg=C["bg"], fg=C["muted"], font=self.f_body).pack(side="left", padx=12)
            tk.Label(w, text="Nur lesen: Es wird nichts repariert und nichts kopiert, ausser in den Zielordner, den ihr beim Sichern waehlt.",
                     bg=C["bg"], fg=C["muted"], font=self.f_small).pack(anchor="w")

            tool = tk.Frame(w, bg=C["bg"])
            tool.pack(fill="x", pady=8)
            tk.Label(tool, text="Suchen:", bg=C["bg"], font=self.f_body).pack(side="left")
            self.f_search = tk.StringVar()
            e = ttk.Entry(tool, textvariable=self.f_search, width=28)
            e.pack(side="left", padx=6)
            self.f_search.trace_add("write", lambda *a: self._schedule_fill())
            self.show_del = tk.BooleanVar(value=False)
            ttk.Checkbutton(tool, text="Geloeschte Dateien anzeigen (werden in '_geloescht' wiederhergestellt)",
                            variable=self.show_del, command=self.fill_files).pack(side="left", padx=14)
            ttk.Button(tool, text="Aktualisieren", command=self.refresh_files).pack(side="right")

            # Zustands-Punkte (kleine Kreise) und Legende
            self._dots = {}
            for key, col in (("gruen", "#2e9d4a"), ("orange", "#e08a00"), ("rot", "#d23c3c"), ("grau", "#9aa3ad"),
                             ("blau", "#3b78d8")):
                im = tk.PhotoImage(width=12, height=12)
                for y in range(12):
                    for x in range(12):
                        if (x - 5.5) ** 2 + (y - 5.5) ** 2 <= 20:
                            im.put(col, (x, y))
                self._dots[key] = im
            leg = tk.Frame(w, bg=C["bg"])
            leg.pack(fill="x", pady=(0, 6))
            tk.Label(leg, text="Geloeschte Dateien:", bg=C["bg"], fg=C["muted"], font=self.f_small).pack(side="left", padx=(0, 8))
            for key, txt in (("gruen", "gut"),
                             ("orange", "angefangen zu ueberschreiben"),
                             ("rot", "ganz ueberschrieben")):
                tk.Label(leg, image=self._dots[key], bg=C["bg"]).pack(side="left", padx=(0, 4))
                tk.Label(leg, text=txt, bg=C["bg"], fg=C["muted"], font=self.f_small).pack(side="left", padx=(0, 16))

            pw = tk.PanedWindow(w, orient="horizontal", sashwidth=6, bg=C["bg"], bd=0)
            pw.pack(fill="both", expand=True)
            tf = tk.Frame(pw, bg=C["line"])
            pw.add(tf, stretch="always", minsize=360)
            self._build_preview(pw)
            self.tree = ttk.Treeview(tf, columns=("size", "mtime", "note"), selectmode="extended")
            for col, txt, wd, mn, anc in (("#0", "Name", 260, 140, "w"), ("size", "Groesse", 82, 70, "e"),
                                          ("mtime", "Geaendert", 110, 90, "w"), ("note", "Hinweis", 130, 80, "w")):
                self.tree.heading(col, text=txt, anchor=anc)
                self.tree.column(col, width=wd, minwidth=mn, anchor=anc, stretch=(col in ("#0", "note")))
            self.tree.tag_configure("del", foreground="#8d6e63")
            self.tree.tag_configure("bad", foreground=C["err"])
            self.tree.tag_configure("dir", font=self.f_bold)
            ysb = ttk.Scrollbar(tf, command=self.tree.yview)
            self.tree.configure(yscrollcommand=ysb.set)
            self.tree.pack(side="left", fill="both", expand=True, padx=(1, 0), pady=1)
            ysb.pack(side="right", fill="y", pady=1)
            self.iid2rel = {}
            self._pv_job = None
            self.tree.bind("<<TreeviewSelect>>", lambda e: self._schedule_preview())
            self.tree.bind("<Double-1>", self._on_double)

            bot = tk.Frame(w, bg=C["bg"])
            bot.pack(fill="x", pady=(10, 0))
            tk.Label(bot, text="Tipp: Strg/Umschalt + Klick markiert mehrere. Ein Ordner sichert seinen ganzen Inhalt.",
                     bg=C["bg"], fg=C["muted"], font=self.f_small).pack(side="left")
            ttk.Button(bot, text="Alles sichern ...", style="Primary.TButton",
                       command=lambda: self.export(all_=True)).pack(side="right")
            self.b_sel = ttk.Button(bot, text="Markierte sichern ...", style="Big.TButton", command=self.export)
            self.b_sel.pack(side="right", padx=8)
            self._fill_job = None
            self._fidx = {}
            self.tree.bind("<<TreeviewOpen>>", self._on_open)
            self.nb.bind("<<NotebookTabChanged>>", self._tab_changed, add="+")

        def _schedule_fill(self):
            if self._fill_job:
                self.root.after_cancel(self._fill_job)
            self._fill_job = self.root.after(400, self._render_files)

        def _tab_changed(self, event=None):
            try:
                if self.nb.select() == str(self.t_files) and self.vol is not None and not self.busy:
                    if self._fidx.get(bool(self.show_del.get())) is None or not self.tree.get_children():
                        self.fill_files()
            except tk.TclError:
                pass

        # ---- Dateiliste: im Hintergrund laden, Baum erst beim Aufklappen fuellen ----
        def fill_files(self):
            if self.vol is None:
                return
            key = bool(self.show_del.get())
            if self._fidx.get(key) is None:
                vol = self.vol

                def job(log):
                    log.progress("Lade Dateiliste ...")
                    if isinstance(vol, ForeignVol):
                        items = vol.items(key)
                    else:
                        # Die Analyse hat ihre Quelle geschlossen; fuer die Pruefung geloeschter Dateien (erster
                        # Cluster) eine eigene oeffnen - wie die Vorschau, nie das gemeinsame Objekt umbiegen
                        src = Image(self.src_used, self.map_used)
                        try:
                            v2 = copy.copy(vol)
                            v2.img = src
                            items = Extractor(v2, ".", log, deleted=key).listing()
                        finally:
                            src.close()
                    log.progress(f"Sortiere {len(items)} Eintraege ...")
                    info, children = {}, {}
                    for k, it in enumerate(items):
                        if k % 20000 == 0:
                            log.progress(f"Baue Ordnerbaum auf: {k} / {len(items)}")
                        rel = it["rel"]
                        parts = rel.split(os.sep)
                        for i in range(1, len(parts)):
                            d = os.sep.join(parts[:i])
                            if d not in info:
                                info[d] = None
                                children.setdefault(os.sep.join(parts[:i - 1]), []).append(d)
                        if rel not in info:
                            children.setdefault(os.sep.join(parts[:-1]), []).append(rel)
                        info[rel] = it
                    log.progress("Sortiere Ordner ...")
                    for k, lst in enumerate(children.values()):
                        if k % 2000 == 0:
                            log.check()
                        lst.sort(key=lambda r: (not (info[r] is None or info[r]["isdir"]), r.lower()))
                    nf = sum(1 for i in items if not i["isdir"])
                    counts = (nf, len(items) - nf, sum(1 for i in items if i["deleted"]))
                    names = [i["rel"].rsplit(os.sep, 1)[-1].lower() for i in items]
                    return info, children, items, counts, names

                def done(res):
                    self._fidx[key] = res
                    self.set_busy(False, f"Dateiliste geladen: {len(res[2])} Eintraege.")
                    self._render_files()
                self.run_bg("Lade Dateiliste ...", job, done)
                return
            self._render_files()

        def _row(self, rel, it, full=False):
            name = rel if full else rel.split(os.sep)[-1]
            if it is None:
                return "  " + name, ("", "", ""), ("dir",)
            mt = time.strftime("%d.%m.%y %H:%M", time.localtime(it["mtime"])) if it["mtime"] else ""
            vals = ("" if it["isdir"] else human(it["size"]), mt, self._short_note(it))
            tags = ("del",) if it["deleted"] else (("bad",) if it["note"] else (("dir",) if it["isdir"] else ()))
            return "  " + name, vals, tags

        STATE_DOT = {"ok": "gruen", "intakt": "gruen", "teilweise": "orange", "ueberschrieben": "rot",
                     "neuer_stand": "blau", "nullen": "rot", "fremd": "rot",
                     "kaputt": "rot", "nicht_rettbar": "rot", "unbekannt": "grau", "leer": "grau"}

        # Geloeschte Dateien: nur drei Stufen (Details stehen in der Vorschau)
        DEL_LEVEL = {"intakt": ("gruen", "gut"),
                     "teilweise": ("orange", "angefangen zu ueberschreiben"),
                     "ueberschrieben": ("rot", "ganz ueberschrieben"),
                     "neuer_stand": ("rot", "ganz ueberschrieben"),
                     "nicht_rettbar": ("rot", "nicht rettbar"),
                     "nullen": ("rot", "nur Nullen - Inhalt weg"),
                     "fremd": ("rot", "Anfang passt nicht")}

        @staticmethod
        def _short_note(it):
            """Kurzer Hinweis fuer die Liste - der volle Text steht in der Vorschau."""
            note = it.get("note") or ""
            if it.get("deleted") and not it.get("isdir"):
                lvl = App.DEL_LEVEL.get(it.get("state", ""))
                if lvl:
                    return lvl[1]
                return "leer" if it.get("state") == "leer" else ""
            first = note.split(";")[0].split(" - ")[0].strip()
            return first if len(first) <= 30 else first[:28] + "..."

        def _dot_for(self, it):
            if not it or it.get("isdir") or not it.get("deleted"):
                return {}                       # Punkte nur bei geloeschten Dateien
            lvl = self.DEL_LEVEL.get(it.get("state", ""))
            return {"image": self._dots[lvl[0]]} if lvl else {}

        def _insert_children(self, parent_iid, parent_rel):
            info, children = self._fidx[bool(self.show_del.get())][:2]
            for rel in children.get(parent_rel, []):
                it = info[rel]
                text, vals, tags = self._row(rel, it)
                iid = self.tree.insert(parent_iid, "end", text=text, values=vals, tags=tags, **self._dot_for(it))
                self.iid2rel[iid] = rel
                if rel in children:
                    self.tree.insert(iid, "end", text="  ...", tags=("dummy",))

        def _on_open(self, event=None):
            iid = self.tree.focus()
            kids = self.tree.get_children(iid)
            if len(kids) == 1 and "dummy" in self.tree.item(kids[0], "tags"):
                self.tree.delete(kids[0])
                self._insert_children(iid, self.iid2rel[iid])

        def refresh_files(self):
            """Quelle neu einlesen (nur lesend) und die Liste neu laden - im Reiter 'Dateien' bleiben."""
            if self.vol is None or self.busy:
                return
            self._stay_files = True
            self._start_analysis(self.part, self.src_used, self.map_used, self.deep)

        def _render_files(self):
            res = self._fidx.get(bool(self.show_del.get()))
            if res is None:
                return
            info, children, items, (nf, nd, ndel), names = res
            tree = self.tree
            tree.delete(*tree.get_children())
            self.iid2rel.clear()
            flt = self.f_search.get().strip().lower()
            if flt:
                hits = [items[k] for k, n in enumerate(names) if flt in n]
                for it in hits[:3000]:
                    text, vals, tags = self._row(it["rel"], it, full=True)
                    iid = tree.insert("", "end", text=text, values=vals, tags=tags, **self._dot_for(it))
                    self.iid2rel[iid] = it["rel"]
                more = f" - die ersten 3000 angezeigt, Suche genauer eingrenzen" if len(hits) > 3000 else ""
                self.f_count.set(f"{len(hits)} Treffer fuer '{flt}'{more}")
            else:
                self._insert_children("", "")
                self.f_count.set(f"{nf} Dateien in {nd} Ordnern" + (f"  ·  {ndel} geloescht" if ndel else ""))

        def export(self, all_=False):
            sel = self.tree.selection()
            if all_:
                rels = None
            elif sel:
                rels = sorted({self.iid2rel[i] for i in sel if i in self.iid2rel})
            else:
                messagebox.showinfo("Sichern", "Bitte zuerst Dateien oder Ordner markieren - oder 'Alles sichern' nehmen.")
                return
            out = filedialog.askdirectory(title="Wohin sichern? (bitte eine ANDERE Platte als die Quelle)")
            if not out:
                return
            src, mapf, part, deep, vol = self.src_used, self.map_used, self.part, self.deep, self.vol
            dele = self.show_del.get()
            if isinstance(vol, ForeignVol):
                return self._export_foreign(out, rels, dele)
            try:
                warn, need, free, fs = preflight(vol, out, dele, rels)
            except OSError as ex:
                return messagebox.showerror("Sichern", f"Zielordner nicht nutzbar: {ex}")
            if warn and not messagebox.askyesno(
                    "Vor dem Sichern pruefen",
                    "\n\n".join(warn) + f"\n\nZiel: {out}\nDateisystem: {fs or 'unbekannt'}  ·  frei: {human(free)}  ·  "
                    f"benoetigt: {human(need)}\n\nTrotzdem starten?", default="no", icon="warning"):
                return

            def job(log):
                img = Image(src, mapf)
                try:
                    return do_extract(img, part, log, out, deep, dele, False, False, True, only=rels, vol=vol)
                finally:
                    img.close()

            def done(st):
                self.set_busy(False, "Sichern fertig.")
                wb, tb = st.get("bytes", (0, 0))
                msg = (f"Gesichert nach:\n{out}\n\n"
                       f"Datenmenge: {human(wb)} von {human(tb)}" + (f" ({wb / tb * 100:.0f} %)" if tb else "") + "\n\n"
                       f"Vollstaendig:   {st['ok']}\nUnvollstaendig: {st['unvollstaendig']}\n"
                       f"Nur Name:        {st['verloren']}\nFehler:            {st['fehler']}\n\n"
                       "Eine Liste aller Dateien mit Status steht in _dateiliste.csv.")
                for why, n_ in st.get("fail_reasons", {}).items():
                    msg += f"\nFEHLER: {n_} x {why}"
                mi, wr, ex_ = st.get("check", (0, 0, []))
                msg += ("\n\nNachkontrolle: alle Dateien liegen mit richtiger Groesse im Ziel." if not (mi or wr) else
                        f"\n\nNACHKONTROLLE: {mi} Dateien fehlen im Ziel, {wr} haben falsche Groesse!\n" +
                        "\n".join("  " + x for x in ex_[:5]))
                b, el, rt, wt = st.get("speed", (0, 0, 0, 0))
                if el > 1:
                    msg += f"\n\nTempo: {human(b / el)}/s - Lesen {rt / el * 100:.0f} %, Schreiben {wt / el * 100:.0f} % der Zeit."
                    if rt > 2 * wt and rt / el > 0.5:
                        msg += "\nEngpass: die Quelle (defekte Platte -> ddrescue-Image; USB 2 -> USB 3)."
                    elif wt > 2 * rt and wt / el > 0.5:
                        msg += "\nEngpass: das Ziel (schnelleres Laufwerk; unter Linux kein NTFS-Ziel bei vielen kleinen Dateien)."
                messagebox.showinfo("Fertig", msg)
            self.run_bg("Sichere Dateien ...", job, done)

        # ================= Vorschau =================
        def _build_preview(self, pw):
            pv = tk.Frame(pw, bg=C["card"], highlightbackground=C["line"], highlightthickness=1)
            pw.add(pv, minsize=280, width=340)
            inner = tk.Frame(pv, bg=C["card"])
            inner.pack(fill="both", expand=True, padx=14, pady=12)
            tk.Label(inner, text="Vorschau", bg=C["card"], fg=C["muted"], font=self.f_small).pack(anchor="w")
            self.pv_name = tk.Label(inner, text="Datei anklicken", bg=C["card"], font=self.f_h2, anchor="w",
                                    justify="left", wraplength=300)
            self.pv_name.pack(anchor="w", fill="x", pady=(2, 6))
            self.pv_info = tk.Label(inner, text="", bg=C["card"], fg=C["muted"], font=self.f_small, anchor="w",
                                    justify="left", wraplength=300)
            self.pv_info.pack(anchor="w", fill="x")
            self.pv_area = tk.Frame(inner, bg=C["bg"], highlightbackground=C["line"], highlightthickness=1)
            self.pv_area.pack(fill="both", expand=True, pady=(10, 8))
            self.pv_img = tk.Label(self.pv_area, bg=C["bg"])
            self.pv_txt = tk.Text(self.pv_area, wrap="word", font=self.f_mono, bg=C["bg"], relief="flat",
                                  highlightthickness=0, padx=8, pady=6, height=10)
            self.pv_msg = tk.Label(self.pv_area, bg=C["bg"], fg=C["muted"], font=self.f_body, wraplength=280,
                                   justify="center")
            self.pv_msg.pack(expand=True)
            pvb = tk.Frame(inner, bg=C["card"])
            pvb.pack(anchor="w", fill="x")
            self.pv_open = ttk.Button(pvb, text="Oeffnen (temporaere Kopie)", command=self._open_current,
                                      state="disabled")
            self.pv_open.pack(side="left")
            self.pv_fix = ttk.Button(pvb, text="Datei reparieren ...", style="Primary.TButton",
                                     command=self._fix_current)
            self._pv_data = None
            tk.Label(inner, text="Die Vorschau liest nur. 'Oeffnen' legt eine Kopie im Temp-Ordner des Systems an - "
                                 "nie auf der Quelle.", bg=C["card"], fg=C["muted"], font=self.f_small,
                     wraplength=300, justify="left").pack(anchor="w", pady=(6, 0))
            self._pv_photo = None
            self._pv_rel = None
            self._pv_seq = 0

        def _pv_show(self, kind, value=None):
            for wdg in (self.pv_img, self.pv_txt, self.pv_msg):
                wdg.pack_forget()
            if kind == "img":
                self._pv_photo = value
                self.pv_img.configure(image=value)
                self.pv_img.pack(expand=True)
            elif kind == "txt":
                self.pv_txt.configure(state="normal")
                self.pv_txt.delete("1.0", "end")
                self.pv_txt.insert("1.0", value)
                self.pv_txt.configure(state="disabled")
                self.pv_txt.pack(fill="both", expand=True)
            else:
                self.pv_msg.configure(text=value or "")
                self.pv_msg.pack(expand=True)

        def _schedule_preview(self):
            if self._pv_job:
                self.root.after_cancel(self._pv_job)
            self._pv_job = self.root.after(150, self._preview)

        def _current_item(self):
            sel = self.tree.selection()
            if len(sel) != 1 or sel[0] not in self.iid2rel:
                return None, None
            rel = self.iid2rel[sel[0]]
            res = self._fidx.get(bool(self.show_del.get()))
            if not res:
                return rel, None
            return rel, res[0].get(rel)

        def _export_foreign(self, out, rels, dele):
            src, mapf, part, vol = self.src_used, self.map_used, self.part, self.vol
            only = [r.replace(os.sep, "/") for r in rels] if rels else None
            try:
                check_target(type("Q", (), {"is_device": is_device_path(src), "path": src})(), out)
                os.makedirs(out, exist_ok=True)
                free = shutil.disk_usage(out).free
            except (OSError, RuntimeError) as ex:
                return messagebox.showerror("Sichern", f"Zielordner nicht nutzbar: {ex}")
            need = sum(r[1] for r in vol.rows(dele) if not r[0].endswith("/")
                       and (not only or any(r[0].startswith(o) for o in only)))
            if need > free and not messagebox.askyesno(
                    "Zu wenig Platz", f"Benoetigt: {human(need)}, frei: {human(free)}.\nTrotzdem starten?", default="no"):
                return

            def job(log):
                img = Image(src, mapf)
                try:
                    return other_rescuer(part.fs)(img, part, log, out, dele, True, only)
                finally:
                    img.close()

            def done(st):
                self.set_busy(False, "Sichern fertig.")
                messagebox.showinfo("Gesichert", f"Gesichert nach:\n{out}\n\nDatenmenge: {human(st['bytes'])}\n"
                                    f"Vollstaendig: {st['ok']}\nGeloescht (wiederhergestellt): {st['geloescht']}\n"
                                    f"Unsicher/unvollstaendig: {st['unsicher']}\n\n"
                                    "Eine Liste aller Dateien mit Status steht in _dateiliste.csv.")
            self.run_bg(f"Sichere {part.fs} ... (die Quelle wird nur gelesen)", job, done)

        def _preview(self):
            rel, it = self._current_item()
            self._pv_rel = rel
            self.pv_open.configure(state="disabled")
            self.pv_fix.pack_forget()
            self._pv_data = None
            if rel is None:
                self.pv_name.configure(text="Datei anklicken")
                self.pv_info.configure(text="")
                return self._pv_show("msg", "")
            name = rel.split(os.sep)[-1]
            self.pv_name.configure(text=name)
            if it is None or it["isdir"]:
                self.pv_info.configure(text=rel)
                return self._pv_show("msg", "Ordner - aufklappen, um den Inhalt zu sehen.")
            mt = time.strftime("%d.%m.%Y %H:%M", time.localtime(it["mtime"])) if it["mtime"] else "-"
            info = f"{human(it['size'])}  ·  geaendert {mt}\n{rel}"
            if it["deleted"]:
                info += "\nGeloescht - der Inhalt kann ueberschrieben sein."
            if it["note"]:
                info += "\nHinweis: " + it["note"]
            self.pv_info.configure(text=info)
            reader = it.get("reader")
            e = self.vol.entries.get(it["rec"]) if not reader else None
            if not reader and (e is None or "" not in e.streams):
                return self._pv_show("msg", "Kein Inhalt vorhanden.")
            self._pv_show("msg", "Lade Vorschau ...")
            self._pv_seq += 1
            seq, vol, size = self._pv_seq, self.vol, it["size"]
            ext = os.path.splitext(name)[1].lower()
            zip_ext = (".zip", ".docx", ".xlsx", ".pptx", ".odt", ".ods", ".odp", ".jar", ".apk", ".epub", ".xps")
            if ext in (".png", ".gif", ".jpg", ".jpeg", ".bmp", ".webp", ".tif", ".tiff") and size <= 40 * 1024 * 1024:
                limit = size
            elif ext in zip_ext and size <= 200 * 1024 * 1024:
                limit = size           # ZIP: Inhaltsverzeichnis steht am Ende -> ganze Datei noetig
            else:
                limit = 65536

            def work():
                try:
                    src = Image(self.src_used, self.map_used)
                    try:
                        if reader:             # FAT/exFAT/ext
                            data, rd = reader(src, limit), None
                        else:
                            v2 = copy.copy(vol)       # eigene Kopie: laufende Exporte lesen weiter ueber ihr Image
                            v2.img = src
                            data, rd = read_head(v2, e, limit)
                    finally:
                        src.close()
                    res = ("ok", data, rd.bad if rd else 0)
                except Exception as ex:
                    res = ("err", str(ex), 0)
                self.q.put(("call", lambda: self._preview_done(seq, name, size, res)))
            threading.Thread(target=work, daemon=True).start()

        def _preview_done(self, seq, name, size, res):
            if seq != self._pv_seq:
                return
            kind, data, bad = res
            if kind == "err":
                return self._pv_show("msg", f"Vorschau nicht moeglich: {data}")
            self.pv_open.configure(state="normal")
            ftype = file_type(data[:64], name)
            self.pv_info.configure(text=self.pv_info.cget("text") + f"\nTyp: {ftype}"
                                   + (f"\n{human(bad)} aus unlesbaren Sektoren (als Nullen)" if bad else ""))
            # Bilder
            if ftype.endswith("Bild") or ftype.startswith("RIFF") and data[8:12] == b"WEBP":
                photo = self._make_photo(data)
                if photo is not None:
                    return self._pv_show("img", photo)
                if ftype.startswith(("JPEG", "TIFF", "BMP", "RIFF")):
                    return self._pv_show("msg", f"{ftype} - fuer die Vorschau wird Pillow benoetigt "
                                                "(pip install pillow). 'Oeffnen' geht trotzdem.")
                return self._pv_show("msg", "Bild beschaedigt - keine Vorschau moeglich.")
            # Text
            if ftype == "Textdatei":
                try:
                    txt = data.decode("utf-8")
                except UnicodeDecodeError:
                    txt = data.decode("cp1252", errors="replace")
                more = "\n\n[... nur der Anfang wird angezeigt]" if size > len(data) else ""
                return self._pv_show("txt", txt + more)
            if data.startswith(b"PK\x03\x04") or data.startswith(b"PK\x05\x06"):
                text = self._zip_preview(data, name, size)
                first = text.split("\n", 1)[0]
                if "BESCHAEDIGT" in first and "UNBESCHAEDIGT" not in first and len(data) >= size:
                    self._pv_data = (name, data)
                    self.pv_fix.pack(side="left", padx=(8, 0))
                    text += ("\n\n'Datei reparieren' uebernimmt alle unbeschaedigten Teile in eine neue Datei. "
                             "Das Original bleibt unveraendert.")
                return self._pv_show("txt", text)
            if ftype.startswith("nur Nullen"):
                return self._pv_show("msg", "Die Datei enthaelt am Anfang nur Nullen - ihr Inhalt fehlt "
                                            "oder wurde ueberschrieben.")
            # Sonst: Hex-Ansicht des Anfangs
            lines = []
            for o in range(0, min(len(data), 512), 16):
                chunk = data[o:o + 16]
                hx = " ".join(f"{b:02x}" for b in chunk)
                asc = "".join(chr(b) if 32 <= b < 127 else "." for b in chunk)
                lines.append(f"{o:04x}  {hx:<47}  {asc}")
            return self._pv_show("txt", f"{ftype}\nErste Bytes:\n\n" + "\n".join(lines))

        def _fix_current(self):
            if not self._pv_data:
                return
            name, data = self._pv_data
            base, ext = os.path.splitext(name)
            path = filedialog.asksaveasfilename(title="Reparierte Datei speichern (bitte NICHT auf der Quelle)",
                                                initialfile=f"{base}_repariert{ext}", defaultextension=ext)
            if not path:
                return
            newdata, saved, bad = salvage_zip(data)
            if not saved:
                return messagebox.showwarning("Datei reparieren", "Kein Teil der Datei ist mehr unbeschaedigt - "
                                                                  "hier laesst sich nichts retten.")
            with open(path, "wb") as f:
                f.write(newdata)
            msg = f"{len(saved)} von {len(saved) + len(bad)} Teilen unbeschaedigt uebernommen.\n\nGespeichert:\n{path}"
            if bad:
                msg += "\n\nNicht zu retten (Pruefsumme falsch):\n" + "\n".join("  " + b for b in bad[:15])
                if len(bad) > 15:
                    msg += f"\n  ... und {len(bad) - 15} weitere"
            if os.path.splitext(name)[1].lower() in (".docx", ".xlsx", ".pptx", ".odt", ".ods", ".odp") and bad:
                msg += "\n\nHinweis: Bei Office-Dateien kann ein fehlender Teil verhindern, dass die Datei aufgeht."
            self.write(f"Datei repariert: {name} -> {path} ({len(saved)} Teile, {len(bad)} defekt)")
            messagebox.showinfo("Datei reparieren", msg)

        def _zip_preview(self, data, name, size):
            import zipfile
            import io
            import re as _re
            if len(data) < size:
                return ("ZIP-Archiv / Office-Dokument - zu gross fuer die Vorschau (ueber 200 MB).\n"
                        "'Oeffnen' oder Sichern geht trotzdem.")
            try:
                z = zipfile.ZipFile(io.BytesIO(data))
            except zipfile.BadZipFile:
                return ("Archiv BESCHAEDIGT: Das Inhaltsverzeichnis am Ende des Archivs fehlt oder ist kaputt.\n"
                        "Teile lassen sich evtl. mit einem Reparatur-Tool retten (z. B. 'zip -FF' oder 7-Zip).")
            names = z.namelist()
            ext = os.path.splitext(name)[1].lower()
            kind = {".docx": "Word-Dokument", ".xlsx": "Excel-Tabelle", ".pptx": "PowerPoint-Praesentation",
                    ".odt": "OpenOffice-Text", ".ods": "OpenOffice-Tabelle", ".epub": "E-Book"}.get(ext, "ZIP-Archiv")
            # Pruefsummen aller enthaltenen Dateien kontrollieren (eindeutig)
            bad = None
            try:
                bad = z.testzip()
                check = "UNBESCHAEDIGT - alle Pruefsummen stimmen." if bad is None else f"BESCHAEDIGT - fehlerhaft: {bad}"
            except Exception as ex:
                check = f"BESCHAEDIGT - {ex}"
            out = [f"{kind}: {check}", ""]
            if ext in (".docx", ".odt") and bad is None:
                part = "word/document.xml" if ext == ".docx" else "content.xml"
                if part in names:
                    xml = z.read(part).decode("utf-8", "replace")
                    xml = _re.sub(r"</w:p>|</text:p>", "\n", xml)
                    txt = _re.sub(r"<[^>]+>", "", xml)
                    txt = _re.sub(r"\n\s*\n+", "\n\n", txt).strip()
                    out += ["Text (Anfang):", "", txt[:3000] + (" ..." if len(txt) > 3000 else ""), ""]
            total = sum(i.file_size for i in z.infolist())
            out.append(f"{len(names)} Eintraege, entpackt {human(total)}:")
            for i in z.infolist()[:200]:
                out.append(f"  {human(i.file_size):>9}  {i.filename}")
            if len(names) > 200:
                out.append(f"  ... und {len(names) - 200} weitere")
            return "\n".join(out)

        def _make_photo(self, data):
            try:
                from PIL import Image as PILImage, ImageTk
                import io
                im = PILImage.open(io.BytesIO(data))
                im.thumbnail((300, 300))
                return ImageTk.PhotoImage(im)
            except Exception:
                pass
            try:
                import base64
                ph = tk.PhotoImage(data=base64.b64encode(data))
                f = max(1, -(-max(ph.width(), ph.height()) // 300))
                return ph.subsample(f) if f > 1 else ph
            except Exception:
                return None

        # ---- Oeffnen mit dem Standardprogramm (temporaere Kopie im System-Temp) ----
        def _on_double(self, event):
            iid = self.tree.identify_row(event.y)
            if iid and iid in self.iid2rel:
                rel = self.iid2rel[iid]
                res = self._fidx.get(bool(self.show_del.get()))
                it = res[0].get(rel) if res else None
                if it is not None and not it["isdir"]:
                    self.tree.selection_set(iid)
                    self._open_current()
                    return "break"

        def _open_current(self):
            rel, it = self._current_item()
            if it is None or it["isdir"]:
                return
            import tempfile
            import subprocess
            reader = it.get("reader")
            e = self.vol.entries.get(it["rec"]) if not reader else None
            if not reader and (e is None or "" not in e.streams):
                return
            tdir = os.path.join(tempfile.gettempdir(), "ntfsrettung_vorschau")
            os.makedirs(tdir, exist_ok=True)
            target = os.path.join(tdir, safe_name(rel.split(os.sep)[-1], True))
            vol = self.vol

            def job(log):
                src = Image(self.src_used, self.map_used)
                try:
                    log.progress(f"Lege temporaere Kopie an: {target}")
                    with open(target, "wb") as f:
                        if reader:
                            f.write(reader(src, it["size"]))
                        else:
                            v2 = copy.copy(vol)
                            v2.img = src
                            for ch in StreamReader(v2, e.streams[""]).chunks():
                                f.write(ch)
                finally:
                    src.close()
                return target

            def done(path):
                self.set_busy(False, f"Oeffne (temporaere Kopie): {path}")

                def opener():                       # im Hintergrund, damit das Fenster nicht haengt
                    ok, why = open_with_desktop(path)
                    if not ok:
                        self.q.put(("call", lambda: messagebox.showinfo(
                            "Oeffnen", f"Die Datei konnte nicht automatisch geoeffnet werden ({why}).\n\n"
                                       f"Die Kopie liegt hier:\n{path}")))
                threading.Thread(target=opener, daemon=True).start()
            self.run_bg("Oeffne Datei ...", job, done)

        # ================= Details =================
        def _build_log(self):
            fr = tk.Frame(self.t_log, bg=C["line"])
            fr.pack(fill="both", expand=True, pady=14)
            self.txt = tk.Text(fr, wrap="word", font=self.f_mono, bg=C["card"], fg=C["text"], relief="flat",
                               padx=12, pady=10, highlightthickness=0)
            sb = ttk.Scrollbar(fr, command=self.txt.yview)
            self.txt.configure(yscrollcommand=sb.set, state="disabled")
            self.txt.pack(side="left", fill="both", expand=True, padx=(1, 0), pady=1)
            sb.pack(side="right", fill="y", pady=1)
            for tag, col in (("err", C["err"]), ("warn", C["warn"]), ("info", C["info"]), ("ok", C["ok"])):
                self.txt.tag_configure(tag, foreground=col)
            self.txt.tag_configure("head", font=(self.f_mono[0], 9, "bold"))
            b = tk.Frame(self.t_log, bg=C["bg"])
            b.pack(fill="x")
            ttk.Button(b, text="Protokoll speichern ...", command=self.save_report).pack(side="right")

        def write(self, line, tag=None):
            if tag is None:
                if "[FEHLER]" in line or "KANN NICHT" in line or line.startswith("FEHLER"):
                    tag = "err"
                elif "[WARNUNG]" in line or "WARNUNG" in line:
                    tag = "warn"
                elif "[INFO]" in line:
                    tag = "info"
                elif "[TestDisk kann]" in line or "Keine Fehler" in line:
                    tag = "ok"
                elif line.startswith("==="):
                    tag = "head"
            self.txt.configure(state="normal")
            self.txt.insert("end", line + "\n", tag or ())
            self.txt.see("end")
            self.txt.configure(state="disabled")

        # ================= Hintergrund-Arbeit =================
        def sink(self, kind, text):
            self.q.put((kind, text))

        def poll(self):
            try:
                self._poll_once()
            except Exception as ex:          # nie die Schleife sterben lassen
                try:
                    self.write(f"Interner Fehler in der Anzeige: {ex}", "err")
                except Exception:
                    pass
            finally:
                self.root.after(100, self.poll)

        def _poll_once(self):
            try:
                while True:
                    kind, val = self.q.get_nowait()
                    if kind == "line":
                        self.write(val)
                        t = val.strip()
                        if self.busy and t and not t.startswith("==="):
                            self.last_step = t
                            self.status.set(t)
                    elif kind == "progress":
                        self.status.set(val.strip() if val.strip() else self.last_step)
                    elif kind == "call":
                        val()
            except queue.Empty:
                pass

        def set_busy(self, busy, msg=""):
            self.busy = busy
            self.b_an.configure(state="disabled" if busy or not self.src.get().strip() else "normal")
            if busy:
                self.pb.pack(side="left", padx=(0, 10), before=self.status_lbl)
                self.pb.start(12)
                self.b_cancel.pack(side="right")
            else:
                self.pb.stop()
                self.pb.pack_forget()
                self.b_cancel.pack_forget()
            self.status.set(msg)

        def run_bg(self, title, func, done=None):
            if self.busy:
                messagebox.showinfo("Bitte warten", "Es laeuft noch ein Vorgang. Bitte warten oder 'Abbrechen' druecken.")
                return
            self.last_step = title
            self.set_busy(True, title)
            self.cancel_ev.clear()
            log = Log(sink=self.sink, cancel=self.cancel_ev)

            def work():
                result, err = None, None
                try:
                    result = func(log)
                except Exception as ex:
                    err = ex

                def finish():
                    if err:
                        self.set_mode(False)
                    if isinstance(err, Cancelled):
                        self.write("Abgebrochen.", "warn")
                        self.set_busy(False, "Abgebrochen.")
                    elif err:
                        self.write(f"FEHLER: {err}", "err")
                        self.set_busy(False, "Fehler - siehe Details")
                        messagebox.showerror("Fehler", str(err))
                    else:
                        self.set_busy(False, "Fertig.")
                        if done:
                            done(result)
                self.q.put(("call", finish))
            threading.Thread(target=work, daemon=True).start()

        # ================= Quelle waehlen =================
        def pick_file(self):
            p = filedialog.askopenfilename(title="Image waehlen",
                                           filetypes=[("Images", "*.img *.dd *.raw *.bin *.iso *.image"), ("Alle Dateien", "*")])
            if p:
                self.src.set(p)

        def pick_map(self):
            p = filedialog.askopenfilename(title="ddrescue-Mapdatei waehlen",
                                           filetypes=[("Mapdateien", "*.map *.log *.mapfile"), ("Alle Dateien", "*")])
            if p:
                self.mapf.set(p)
                self.map_lbl.configure(text=p, fg=C["text"])

        def dialog(self, title, w=560):
            d = tk.Toplevel(self.root)
            d.title(title)
            d.configure(bg=C["card"])
            d.transient(self.root)
            d.resizable(False, False)
            inner = tk.Frame(d, bg=C["card"])
            inner.pack(fill="both", expand=True, padx=24, pady=20)
            tk.Label(inner, text=title, bg=C["card"], font=self.f_h2).pack(anchor="w", pady=(0, 10))
            return d, inner

        def pick_disk(self):
            disks = list_disks()
            if not disks:
                messagebox.showinfo("Festplatten", "Keine Festplatten gefunden. Bitte als " +
                                    ("Administrator" if IS_WIN else "root (sudo)") + " starten.")
                return
            d, inner = self.dialog("Festplatte waehlen")
            tk.Label(inner, text="Doppelklick oder markieren und 'Uebernehmen'.", bg=C["card"], fg=C["muted"],
                     font=self.f_small).pack(anchor="w")
            tv = ttk.Treeview(inner, columns=("size", "desc"), show="headings", height=min(10, len(disks)))
            tv.heading("size", text="Groesse")
            tv.heading("desc", text="Modell")
            tv.column("size", width=110, anchor="e")
            tv.column("desc", width=320)
            for path, size, desc in disks:
                tv.insert("", "end", iid=path, values=(human(size), f"{desc}   ({path})"))
            tv.pack(fill="x", pady=10)

            def ok(*_):
                sel = tv.selection()
                if sel:
                    self.src.set(sel[0])
                d.destroy()
            tv.bind("<Double-1>", ok)
            ttk.Button(inner, text="Uebernehmen", style="Primary.TButton", command=ok).pack(anchor="e")
            d.grab_set()

        # ================= Analyse =================
        def analyse(self):
            src = self.src.get().strip()
            mapf = self.mapf.get().strip() or None
            if not src or not path_exists(src):
                messagebox.showerror("Quelle", "Die Quelle wurde nicht gefunden.")
                return
            if mapf and not os.path.exists(mapf):
                mapf = None
            try:
                Image(src, mapf).close()
            except (RuntimeError, OSError) as ex:
                messagebox.showerror("Quelle", str(ex))
                return
            if is_device_path(src):
                self.write("Hinweis: Es wird direkt von der Festplatte gelesen. Ist sie defekt, ist ein ddrescue-Image "
                           "schneller und schonender.", "warn")

            def job(log):
                im = Image(src, mapf)
                try:
                    return find_all_partitions(im, log)
                finally:
                    im.close()
            self.run_bg("Suche Partitionen ...", job, lambda parts: self._after_parts(parts, src, mapf))

        def _after_parts(self, parts, src, mapf):
            if foreign_only(parts) and any(other_rescuer(q.fs) for q in parts):
                return self._choose(parts, src, mapf, False)
            if foreign_only(parts):
                txt = foreign_text(parts)
                self.write(txt.replace("\n\n", " ").replace("\n", " "), "warn")
                if not messagebox.askyesno("Kein NTFS", txt + "\n\nTrotzdem nach Resten eines frueheren NTFS suchen?\n"
                                           "(Durchsucht das ganze Medium und dauert entsprechend.)", default="no"):
                    self.status.set("Kein NTFS gefunden - Analyse nicht gestartet.")
                    return
                p = Partition(0, Image(src).size, "ganzes Medium")
                p.state = "Tiefensuche"
                return self._choose([p], src, mapf, True)
            img = Image(src, mapf)
            deep = self.deep_var.get()
            if not parts:
                if messagebox.askyesno("Keine Partition gefunden",
                                       "An den ueblichen Stellen wurde kein NTFS gefunden (typisch fuer 'RAW').\n\n"
                                       "Ja: Dateitabelle direkt suchen (empfohlen)\n"
                                       "Nein: ganze Platte nach Bootsektoren durchsuchen (langsam)"):
                    p = Partition(0, img.size, "ganzes Image")
                    p.state = "Tiefensuche"
                    parts, deep = [p], True
                else:
                    img.close()
                    self.run_bg("Durchsuche die ganze Platte ...",
                                lambda lg: scan_boot_sectors(Image(src, mapf), lg),
                                lambda found: self._choose(found or [Partition(0, Image(src).size, "ganzes Image")],
                                                           src, mapf, True))
                    return
            img.close()
            self._choose(parts, src, mapf, deep)

        def _choose(self, parts, src, mapf, deep):
            d, inner = self.dialog("Welche Partition?")
            self.status.set(f"{len(parts)} Partition(en) gefunden - bitte im Fenster auswaehlen.")
            tv = ttk.Treeview(inner, columns=("size", "part"), show="headings", height=min(10, max(2, len(parts))))
            tv.heading("size", text="Groesse")
            tv.heading("part", text="Partition", anchor="w")
            tv.column("size", width=100, anchor="e")
            tv.column("part", width=560, anchor="w")
            tv.tag_configure("lost", foreground=C["warn"])
            tv.tag_configure("sys", foreground="#9aa5b4")
            first = None
            for i, p in enumerate(parts):
                name = p.label or p.gptname
                bits = [f"'{p.label}'" if p.label else None,
                        "VERLOREN (nicht in der Tabelle)" if p.lost else p.desc,
                        "keine Benutzerdaten" if p.sysname else (
                            f"{p.fs} - Dateien rettbar" if other_rescuer(p.fs) else p.state)]
                if p.lost and "alte Reste" in p.desc:
                    bits[1] = "Reste in einer anderen Partition"
                tag = "lost" if p.lost else ("sys" if p.fs else "")
                tv.insert("", "end", iid=str(i), tags=(tag,), values=(human(p.size), "  -  ".join(x for x in bits if x)))
            good = [(p.size, i) for i, p in enumerate(parts)
                    if not p.fs and "NTFS" in p.state and "kein NTFS" not in p.state and "veraltet" not in p.state]
            if good:
                first = str(max(good)[1])
            if first is None:
                first = next((str(i) for i, p in enumerate(parts) if not p.fs), "0")
            tv.selection_set(first)
            tv.pack(fill="x", pady=(4, 8))
            nl = sum(p.lost for p in parts)
            if nl:
                tk.Label(inner, text="Orange = verloren. Wird beim Reparieren wieder in die Partitionstabelle eingetragen.",
                         bg=C["card"], fg=C["warn"], font=self.f_small).pack(anchor="w")
            if any(p.sysname for p in parts):
                tk.Label(inner, text="Grau = Systempartition ohne eure Dateien.", bg=C["card"], fg=C["muted"],
                         font=self.f_small).pack(anchor="w")

            def ok(*_):
                sel = tv.selection()
                if not sel:
                    return
                p = parts[int(sel[0])]
                d.destroy()
                self._start_analysis(p, src, mapf, deep or "kein NTFS" in p.state or bool(p.fs))

            def thorough():
                d.destroy()

                def job(log):
                    im = Image(src, mapf)
                    try:
                        return find_all_partitions(im, log, thorough=True)
                    finally:
                        im.close()
                self.run_bg("Gruendliche Partitionssuche ... (Abbrechen jederzeit moeglich)", job,
                            lambda found: self._choose(found or parts, src, mapf, deep))

            def none_of_them():
                d.destroy()

                def job(log):
                    im = Image(src, mapf)
                    try:
                        return scan_all_mft(im, log)
                    finally:
                        im.close()

                def done(found):
                    merged = list(parts) + [q for q in found if not any(q.off == x.off for x in parts)]
                    im = Image(src, mapf)
                    try:
                        mark_stale(im, [q for q in merged if "ueberlappt" not in q.state])
                    finally:
                        im.close()
                    merged.sort(key=lambda q: q.off)
                    self._choose(merged, src, mapf, deep)
                self.run_bg("Suche Dateitabellen auf der ganzen Platte ... (Abbrechen jederzeit moeglich)", job, done)
            def rescue_every():
                out = filedialog.askdirectory(title="Alle Partitionen retten nach ... (bitte eine ANDERE Platte als die Quelle)")
                if not out:
                    return
                dele = messagebox.askyesno("Geloeschte Dateien", "Geloeschte Dateien auch mitretten?", parent=d)
                d.destroy()

                def job(log):
                    im = Image(src, mapf)
                    try:
                        found = find_all_partitions(im, log, thorough=True)
                        return rescue_all(im, found, log, out, deep, dele)
                    finally:
                        im.close()
                self.run_bg("Rette alle Partitionen ... (die Quelle wird nur gelesen)", job,
                            lambda r: (self.nb.select(self.t_log),
                                       messagebox.showinfo("Fertig", f"Gerettet aus Partition(en): "
                                                           f"{', '.join(map(str, r or [])) or 'keiner'}\nOrdner: {out}")))

            def raw_scan():
                out = filedialog.asksaveasfilename(title="Ergebnis der Rohanalyse speichern unter",
                                                   initialfile="rohanalyse.txt", defaultextension=".txt")
                if not out:
                    return
                d.destroy()

                def job(log):
                    im = Image(src, mapf)
                    try:
                        return rohscan(im, log, out=out)
                    finally:
                        im.close()
                self.run_bg("Rohanalyse: lese jedes Byte ... (Abbrechen jederzeit moeglich)", job,
                            lambda r: self.nb.select(self.t_log))
            def raw_files():
                out = filedialog.askdirectory(title="Rohdateisuche: gefundene Dateien speichern nach ... "
                                                    "(bitte eine ANDERE Platte als die Quelle)")
                if not out:
                    return
                d.destroy()

                def job(log):
                    im = Image(src, mapf)
                    try:
                        media_report(im, log)
                        return carve(im, log, out)
                    finally:
                        im.close()
                self.run_bg("Rohdateisuche: suche Dateien an ihrem Inhalt ... (Abbrechen jederzeit moeglich)", job,
                            lambda r: (self.nb.select(self.t_log),
                                       messagebox.showinfo("Fertig", f"{sum((r or {}).values())} Dateien gefunden "
                                                           f"(ohne Namen, nach Typ sortiert).\nOrdner: {out}")))
            tv.bind("<Double-1>", ok)
            btns = tk.Frame(inner, bg=C["card"])
            btns.pack(fill="x", pady=(12, 0))
            ttk.Button(btns, text="Analysieren", style="Primary.TButton", command=ok).pack(side="right")
            tk.Label(btns, text="Partition fehlt?", bg=C["card"], fg=C["muted"], font=self.f_small).pack(side="left")
            btns2 = tk.Frame(inner, bg=C["card"])
            btns2.pack(fill="x", pady=(6, 0))
            tk.Label(btns2, text="Alles:", bg=C["card"], fg=C["muted"], font=self.f_small).pack(side="left")
            for txt, cmd in (("Alle Partitionen retten ...", rescue_every), ("Rohanalyse (jedes Byte, alles auflisten) ...", raw_scan),
                             ("Rohdateisuche (Dateien ohne Namen) ...", raw_files)):
                tk.Button(btns2, text=txt, command=cmd, bg=C["card"], fg=C["accent"], bd=0, relief="flat",
                          highlightthickness=0, padx=2, pady=0, activebackground=C["card"],
                          activeforeground=C["accent_dk"], cursor="hand2",
                          font=(self.f_small[0], 9, "underline")).pack(side="left", padx=(8, 0))
            for txt, cmd in (("Gruendlich suchen", thorough), ("Ganze Platte nach Dateitabellen durchsuchen", none_of_them)):
                tk.Button(btns, text=txt, command=cmd, bg=C["card"], fg=C["accent"], bd=0, relief="flat",
                          highlightthickness=0, padx=2, pady=0,
                          activebackground=C["card"], activeforeground=C["accent_dk"], cursor="hand2",
                          font=(self.f_small[0], 9, "underline")).pack(side="left", padx=(8, 0))
            d.grab_set()

        def _fat_flow(self, d, p, src, mapf):
            """FAT-Partition (USB-Stick, Speicherkarte): Dateien retten - die Quelle wird nur gelesen."""
            def job_list(log):
                im = Image(src, mapf)
                try:
                    return other_rescuer(p.fs)(im, p, log, None, True, listing=True), other_check(im, p)
                finally:
                    im.close()

            def listed(res):
                rows, (chk, steps) = res
                for line in chk:
                    self.write(f"  {line}", "warn" if line.startswith(("FEHLER", "WARNUNG")) else None)
                if steps and messagebox.askyesno(
                        f"{p.fs} reparieren?",
                        "Gefunden:\n  " + "\n  ".join(l for l in chk if l.startswith(("FEHLER", "WARNUNG")))
                        + "\n\nSicher reparierbar:\n  " + "\n  ".join(dsc for _, dsc, _, _ in steps)
                        + f"\n\nDabei wird in die Quelle geschrieben:\n  {src}\n"
                        "Vorher wird automatisch eine Rueckgaengig-Datei angelegt.\n\nJetzt reparieren?", default="no"):
                    from tkinter import simpledialog
                    if (simpledialog.askstring("Bestaetigen", "Zum Schreiben REPARIEREN eintippen:") or "").strip() == "REPARIEREN":
                        self.set_mode(True, src)
                        self.run_bg(f"Repariere {p.fs} ...",
                                    lambda log: do_repair(src, mapf, None, log, None, False, None, lambda t, d: True,
                                                          allow_device=True, part_off=p.off),
                                    lambda _: (self.set_mode(False), self.nb.select(self.t_log)))
                        return
                fl = [r for r in rows if not r[0].endswith("/")]
                n_ok, n_del = sum(not r[2] for r in fl), sum(r[2] for r in fl)
                msg = (f"{p.fs}-Partition gefunden:\n\n{n_ok} Dateien ({human(sum(r[1] for r in fl if not r[2]))})"
                       f"\n{n_del} geloeschte Dateien\n\n"
                       + ("Pruefung: keine reparaturbeduerftigen Schaeden gefunden.\n\n" if not steps else
                          "Reparatur wurde nicht durchgefuehrt.\n\n")
                       + "Jetzt auf eine ANDERE Platte retten?\n(Die Quelle wird dabei nur gelesen.)")
                if not messagebox.askyesno(p.fs, msg):
                    return
                out = filedialog.askdirectory(title="Wohin retten? (bitte eine ANDERE Platte als die Quelle)")
                if not out:
                    return
                dele = n_del > 0 and messagebox.askyesno("Geloeschte Dateien", "Geloeschte Dateien auch mitretten?")

                def job(log):
                    im = Image(src, mapf)
                    try:
                        return other_rescuer(p.fs)(im, p, log, out, dele)
                    finally:
                        im.close()
                self.run_bg(f"Rette {p.fs} ... (die Quelle wird nur gelesen)", job,
                            lambda st: (self.nb.select(self.t_log), messagebox.showinfo(
                                "Fertig", f"Gerettet: {st['ok'] + st['geloescht']} Dateien"
                                + (f", {st['unsicher']} unsicher (siehe _dateiliste.csv)" if st['unsicher'] else "")
                                + f"\nOrdner: {out}")))
            d.destroy()
            self.run_bg(f"Lese {p.fs}-Partition ...", job_list, listed)

        def _start_analysis(self, part, src, mapf, deep):
            self.src_used, self.map_used = src, mapf

            def job(log):
                img = Image(src, mapf)
                try:
                    if other_rescuer(part.fs):
                        return ForeignVol(img, part, log), False
                    return do_analyse(img, part, log, deep), deep
                finally:
                    img.close()
            self.write("")
            self.run_bg("Analysiere ... (die Quelle wird nur gelesen)", job, self._analysed)

        def _analysed(self, res):
            self.vol, self.deep = res
            self.part = self.vol.part
            self.nb.tab(self.t_res, text="  2  Ergebnis  ")
            self.nb.tab(self.t_files, text="  3  Dateien  ")
            self.files_lock.pack_forget()
            self.files_body.pack(fill="both", expand=True)
            self._fidx = {}
            self.tree.delete(*self.tree.get_children())
            self.f_count.set("")
            self.show_result()
            if getattr(self, "_stay_files", False):
                self._stay_files = False
                self.nb.select(self.t_files)
                self.fill_files()
            else:
                self.nb.select(self.t_res)
            self._update_steps()
            self.set_busy(False, "Analyse fertig.")

        # ================= TestDisk =================
        def testdisk(self):
            lines = testdisk_plan(self.vol)
            alts = alternatives(self.vol, self.map_used)
            d, inner = self.dialog("Mit TestDisk beheben - Anleitung fuer diese Platte")
            d.resizable(True, True)
            nb = ttk.Notebook(inner, style="Big.TNotebook")
            nb.pack(fill="both", expand=True)
            rows = max(14, min(28, (self.root.winfo_screenheight() - 320) // 22))

            # ---- Reiter 1: TestDisk ----
            t1 = tk.Frame(nb, bg=C["line"])
            nb.add(t1, text="   TestDisk   ")
            txt = tk.Text(t1, wrap="word", width=100, height=rows, font=self.f_body, relief="flat",
                          bg=C["bg"], padx=16, pady=12, highlightthickness=0, spacing1=2, spacing3=2)
            sb = ttk.Scrollbar(t1, command=txt.yview)
            txt.configure(yscrollcommand=sb.set)
            txt.pack(side="left", fill="both", expand=True, padx=(1, 0), pady=1)
            sb.pack(side="right", fill="y", pady=1)
            txt.tag_configure("h", font=self.f_h2, spacing1=10, spacing3=6)
            txt.tag_configure("h3", font=self.f_bold, spacing1=8, spacing3=2)
            txt.tag_configure("step", lmargin1=12, lmargin2=34)
            txt.tag_configure("num", font=self.f_bold, foreground=C["accent"])
            txt.tag_configure("exp", lmargin1=34, lmargin2=34, foreground=C["ok"])
            txt.tag_configure("warn", foreground=C["err"], font=self.f_bold, background=C["err_bg"],
                              lmargin1=8, lmargin2=8, spacing1=6, spacing3=6)
            txt.tag_configure("info", lmargin1=12, lmargin2=12)
            txt.tag_configure("yes", lmargin1=12, lmargin2=62, foreground=C["ok"], font=self.f_bold)
            txt.tag_configure("no", lmargin1=12, lmargin2=62, foreground=C["err"], font=self.f_bold)
            txt.tag_configure("item", lmargin1=12, lmargin2=62, foreground=C["text"], spacing3=4)
            txt.tag_configure("ihead", font=self.f_bold, spacing3=0)
            txt.tag_configure("iexpl", lmargin1=62, lmargin2=62, foreground=C["muted"], spacing3=8)
            txt.tag_raise("ihead")
            txt.tag_raise("yes")
            txt.tag_raise("no")
            txt.tag_configure("code", font=self.f_mono, background="#e6ebf2")
            import re as _re
            for l in lines:
                if l.startswith("## "):
                    txt.insert("end", l[3:] + "\n", "h3")
                elif l[:2] in ("+ ", "x "):
                    head, _, expl = l[2:].partition(" || ")
                    txt.insert("end", "Ja       " if l[0] == "+" else "Nein    ", ("item", "yes" if l[0] == "+" else "no"))
                    txt.insert("end", head + "\n", ("item", "ihead"))
                    if expl:
                        txt.insert("end", expl + "\n", "iexpl")
                elif l.startswith("# "):
                    txt.insert("end", l[2:] + "\n", "h")
                elif l.startswith("! "):
                    txt.insert("end", " " + l[2:] + " \n", "warn")
                elif l.startswith("> "):
                    txt.insert("end", "Pruefen: " + l[2:] + "\n", "exp")
                elif l.startswith("- "):
                    txt.insert("end", l[2:] + "\n", "info")
                elif _re.match(r"\d+\. ", l):
                    n, rest = l.split(". ", 1)
                    txt.insert("end", f"{n}.  ", ("step", "num"))
                    parts = _re.split(r"(sudo testdisk \S+|\[ ?[^\]]+ ?\]|'[^']{1,3}')", rest)
                    for i, part in enumerate(parts):
                        txt.insert("end", part, ("step", "code") if i % 2 else ("step",))
                    txt.insert("end", "\n")
                else:
                    txt.insert("end", "\n")
            txt.configure(state="disabled")

            # ---- Reiter 2: Stattdessen tun ----
            if alts:
                t2 = tk.Frame(nb, bg=C["bg"])
                nb.add(t2, text=f"   Stattdessen tun ({len(alts)})   ")
                canvas = tk.Canvas(t2, bg=C["bg"], highlightthickness=0, height=rows * 22)
                sb2 = ttk.Scrollbar(t2, command=canvas.yview)
                body = tk.Frame(canvas, bg=C["bg"])
                body.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
                win = canvas.create_window((0, 0), window=body, anchor="nw")
                canvas.bind("<Configure>", lambda e: canvas.itemconfigure(win, width=e.width))
                canvas.configure(yscrollcommand=sb2.set)
                canvas.pack(side="left", fill="both", expand=True)
                sb2.pack(side="right", fill="y")

                def act(kind):
                    d.destroy()
                    if kind == "files":
                        self.nb.select(self.t_files)
                    elif kind == "repair":
                        self.repair_dialog()
                    elif kind == "deep":
                        self.deep_var.set(True)
                        self._start_analysis(self.part, self.src_used, self.map_used, True)

                for a in alts:
                    card = tk.Frame(body, bg=C["card"], highlightbackground=C["line"], highlightthickness=1)
                    card.pack(fill="x", padx=10, pady=6)
                    ci = tk.Frame(card, bg=C["card"])
                    ci.pack(fill="x", padx=16, pady=12)
                    top = tk.Frame(ci, bg=C["card"])
                    top.pack(fill="x")
                    tk.Label(top, text=a["title"], bg=C["card"], font=self.f_bold).pack(side="left")
                    if a["action"]:
                        ttk.Button(top, text=a["button"], style="Primary.TButton",
                                   command=lambda k=a["action"]: act(k)).pack(side="right")
                    for i, st in enumerate(a["steps"], 1):
                        r = tk.Frame(ci, bg=C["card"])
                        r.pack(fill="x", pady=1)
                        tk.Label(r, text=f"{i}.", bg=C["card"], fg=C["accent"], font=self.f_bold, width=3,
                                 anchor="ne").pack(side="left", anchor="n")
                        is_cmd = "sudo " in st
                        tk.Label(r, text=st, bg="#e6ebf2" if is_cmd else C["card"],
                                 font=self.f_mono if is_cmd else self.f_body, wraplength=620, justify="left",
                                 anchor="w").pack(side="left", fill="x", padx=4)

            bt = tk.Frame(inner, bg=C["card"])
            bt.pack(fill="x", pady=(10, 0))

            def copy():
                txt_all = [(("JA: " if l[0] == "+" else "NEIN: ") + l[2:].replace(" || ", "\n      "))
                           if l[:2] in ("+ ", "x ") else l.lstrip("#!>- ") for l in lines]
                for a in alts:
                    txt_all += ["", "STATTDESSEN: " + a["title"]] + [f"  {i}. {st}" for i, st in enumerate(a["steps"], 1)]
                self.root.clipboard_clear()
                self.root.clipboard_append("\n".join(txt_all))
                self.status.set("Anleitung in die Zwischenablage kopiert.")
            ttk.Button(bt, text="Schliessen", command=d.destroy).pack(side="right")
            ttk.Button(bt, text="Anleitung kopieren", command=copy).pack(side="right", padx=8)

        # ================= Reparieren =================
        def repair_dialog(self):
            if isinstance(self.vol, ForeignVol):
                return self._repair_foreign()
            return self._repair_ntfs()

        def _repair_foreign(self):
            vol, src, mapf, p = self.vol, self.src_used, self.map_used, self.part
            if not vol.n_steps:
                return messagebox.showinfo("Reparieren", "Hier gibt es nichts sicher automatisch zu reparieren.")
            if not messagebox.askyesno(
                    f"{p.fs} reparieren",
                    "Sicher reparierbar:\n  " + "\n  ".join(vol.step_texts)
                    + f"\n\nDabei wird in die Quelle geschrieben:\n  {src}\n"
                    "Vorher wird automatisch eine Rueckgaengig-Datei angelegt.\n\nJetzt reparieren?", default="no"):
                return
            from tkinter import simpledialog
            if (simpledialog.askstring("Bestaetigen", "Zum Schreiben REPARIEREN eintippen:") or "").strip() != "REPARIEREN":
                return messagebox.showinfo("Reparieren", "Nicht bestaetigt - nichts geschrieben.")
            self.set_mode(True, src)

            def job(log):
                do_repair(src, mapf, None, log, None, False, None, lambda t, d: True,
                          allow_device=True, part_off=p.off)
                img = Image(src, mapf)
                try:
                    parts = find_all_partitions(img, Log(quiet=True))
                    q = next((x for x in parts if x.off == p.off), p)
                    return ForeignVol(img, q, log), False
                finally:
                    img.close()

            def done(res):
                self.set_mode(False)
                self._analysed(res)
            self.run_bg(f"Repariere {p.fs} ...", job, done)

        def _repair_ntfs(self):
            vol, src = self.vol, self.src_used
            is_dev = is_device_path(src)
            steps = Repairer(None, vol, None).plan()
            d, inner = self.dialog("Reparieren")
            tk.Label(inner, text="Diese Schritte werden ausgefuehrt:", bg=C["card"], font=self.f_bold).pack(anchor="w")
            vars_ = []
            for key, desc, default in steps:
                v = tk.BooleanVar(value=default)
                ttk.Checkbutton(inner, text=desc, variable=v, style="Card.TCheckbutton").pack(anchor="w", pady=1)
                vars_.append((key, v))
            unfix = [FRIENDLY.get(f.code, f.text) for f in vol.findings if f.level == "FEHLER" and not f.fix]
            if unfix:
                box = tk.Frame(inner, bg=C["warn_bg"])
                box.pack(fill="x", pady=(10, 0))
                tk.Label(box, text="Nicht automatisch reparierbar - diese Dateien bitte sichern:", bg=C["warn_bg"],
                         fg=C["warn"], font=self.f_bold).pack(anchor="w", padx=10, pady=(8, 2))
                for t in unfix:
                    tk.Label(box, text="• " + t, bg=C["warn_bg"], wraplength=520, justify="left",
                             font=self.f_body).pack(anchor="w", padx=10)
                tk.Frame(box, bg=C["warn_bg"], height=6).pack()

            tk.Label(inner, text="Wohin schreiben?", bg=C["card"], font=self.f_bold).pack(anchor="w", pady=(14, 2))
            mode = tk.StringVar(value="direkt")
            ttk.Radiobutton(inner, text=f"Direkt in {'die Festplatte' if is_dev else 'das Image'}  ({os.path.basename(src) or src})",
                            variable=mode, value="direkt", style="Card.TRadiobutton").pack(anchor="w")
            row = tk.Frame(inner, bg=C["card"])
            row.pack(fill="x")
            ttk.Radiobutton(row, text="Erst eine Kopie anlegen:", variable=mode, value="kopie",
                            style="Card.TRadiobutton").pack(side="left")
            base = os.path.splitext(os.path.basename(src.replace("\\", "/").rstrip("/")))[0] or "platte"
            copy_var = tk.StringVar(value=os.path.abspath(base + ".repariert.img"))
            ttk.Entry(row, textvariable=copy_var, width=36).pack(side="left", padx=6)
            ttk.Button(row, text="...", width=3, command=lambda: copy_var.set(
                filedialog.asksaveasfilename(title="Kopie speichern als", defaultextension=".img") or copy_var.get())).pack(side="left")

            dev_var = tk.StringVar()
            if is_dev:
                warn = tk.Frame(inner, bg=C["err_bg"])
                warn.pack(fill="x", pady=(12, 0))
                tk.Label(warn, text="Achtung: 'Direkt' schreibt auf die Festplatte. Bei defekten Sektoren kann das "
                                    "weiteren Schaden anrichten - vorher Dateien sichern!",
                         bg=C["err_bg"], fg=C["err"], wraplength=520, justify="left").pack(anchor="w", padx=10, pady=8)
                r2 = tk.Frame(inner, bg=C["card"])
                r2.pack(fill="x", pady=(6, 0))
                tk.Label(r2, text=f"Zur Freigabe '{src}' eintippen:", bg=C["card"]).pack(side="left")
                ttk.Entry(r2, textvariable=dev_var, width=22).pack(side="left", padx=6)
            ub = tk.Frame(inner, bg=C["ok_bg"])
            ub.pack(fill="x", pady=(12, 0))
            tk.Label(ub, text="Vor dem Schreiben wird automatisch eine Rueckgaengig-Datei angelegt. Damit laesst sich "
                              "jede Aenderung spaeter genau zuruecksetzen - auch nach dem Schliessen des Programms.",
                     bg=C["ok_bg"], fg=C["ok"], wraplength=540, justify="left").pack(anchor="w", padx=8, pady=(6, 4))
            ur = tk.Frame(ub, bg=C["ok_bg"])
            ur.pack(fill="x", padx=8, pady=(0, 8))
            tk.Label(ur, text="Speichern unter:", bg=C["ok_bg"]).pack(side="left")
            undo_var = tk.StringVar(value=undo_path_for(src))
            ttk.Entry(ur, textvariable=undo_var, width=44).pack(side="left", padx=6, fill="x", expand=True)
            ttk.Button(ur, text="...", width=3, command=lambda: undo_var.set(
                filedialog.asksaveasfilename(title="Rueckgaengig-Datei speichern unter",
                                             initialfile=os.path.basename(undo_var.get()),
                                             defaultextension=".ntfsundo",
                                             filetypes=[("Rueckgaengig-Dateien", "*.ntfsundo")]) or undo_var.get())
            ).pack(side="left")
            r3 = tk.Frame(inner, bg=C["card"])
            r3.pack(fill="x", pady=(10, 0))
            tk.Label(r3, text="Zum Bestaetigen REPARIEREN eintippen:", bg=C["card"]).pack(side="left")
            conf_var = tk.StringVar()
            ttk.Entry(r3, textvariable=conf_var, width=16).pack(side="left", padx=6)

            def go():
                sel = [k for k, v in vars_ if v.get()]
                if not sel:
                    return messagebox.showwarning("Reparieren", "Kein Schritt ausgewaehlt.", parent=d)
                if conf_var.get().strip() != "REPARIEREN":
                    return messagebox.showwarning("Reparieren", "Bitte REPARIEREN eintippen.", parent=d)
                direct = mode.get() == "direkt"
                if direct and is_dev and dev_var.get().strip() != src:
                    return messagebox.showwarning("Reparieren", "Geraetename stimmt nicht - nichts geschrieben.", parent=d)
                copy_to = None if direct else copy_var.get().strip()
                if not direct and (not copy_to or os.path.abspath(copy_to) == os.path.abspath(src)
                                   or os.path.exists(copy_to) or is_device_path(copy_to)):
                    return messagebox.showwarning(
                        "Reparieren", "Bitte fuer die Kopie einen NEUEN Dateinamen angeben "
                        "(nicht die Quelle, keine Festplatte, keine vorhandene Datei).", parent=d)
                upath = undo_var.get().strip() or None
                d.destroy()
                part_off, deep, mapf = self.part.off, self.deep, self.map_used
                target = src if direct else copy_to

                def job(log):
                    do_repair(src, mapf, None, log, copy_to, deep,
                              lambda st: [k for k, _, _ in st if k in sel], lambda t, dd: True,
                              allow_device=direct and is_dev, part_off=part_off, undo_path=upath)
                    log("")
                    log(f"=== Neue Analyse von {target} ===")
                    img = Image(target, None if copy_to else mapf)
                    try:
                        parts = find_all_partitions(img, log)
                        p = next((q for q in parts if q.off == part_off),
                                 parts[0] if parts else Partition(0, img.size, "ganzes Image"))
                        return do_analyse(img, p, log, deep), deep
                    finally:
                        img.close()

                def done(res):
                    self.set_mode(False)
                    if copy_to:
                        self.src.set(copy_to)
                        self.map_used = None
                        self.src_used = copy_to
                    self._analysed(res)
                    self.set_busy(False, "Reparatur fertig - das Ergebnis zeigt den neuen Zustand.")
                self.write("")
                self.set_mode(True, target)
                self.run_bg("Repariere ...", job, done)

            btns = tk.Frame(inner, bg=C["card"])
            btns.pack(fill="x", pady=(18, 0))
            ttk.Button(btns, text="Reparatur ausfuehren", style="Primary.TButton", command=go).pack(side="right")
            ttk.Button(btns, text="Abbrechen", command=d.destroy).pack(side="right", padx=8)
            d.grab_set()

        def undo_dialog(self):
            src = self.src_used or self.src.get().strip()
            uf = filedialog.askopenfilename(title="Rueckgaengig-Datei waehlen",
                                            initialdir=os.path.dirname(LAST_UNDO) if LAST_UNDO else None,
                                            initialfile=os.path.basename(LAST_UNDO) if LAST_UNDO else None,
                                            filetypes=[("Rueckgaengig-Dateien", "*.ntfsundo"), ("Alle Dateien", "*")])
            if not uf:
                return
            try:
                head, recs = read_undo(uf)
            except (RuntimeError, OSError, ValueError) as ex:
                return messagebox.showerror("Rueckgaengig", str(ex))
            is_dev = is_device_path(src)
            d, inner = self.dialog("Reparatur rueckgaengig machen")
            tk.Label(inner, text=f"Gesichert am {head['zeit']}  ·  {len(recs)} geaenderte Stellen", bg=C["card"],
                     font=self.f_bold).pack(anchor="w")
            tk.Label(inner, text=f"Wird zurueckgesetzt in:  {src}", bg=C["card"], fg=C["muted"], wraplength=520,
                     justify="left").pack(anchor="w", pady=(4, 10))
            if os.path.abspath(src) != head["ziel"] and src != head["ziel"]:
                tk.Label(inner, text=f"Hinweis: Die Sicherung wurde fuer '{head['ziel']}' erstellt.", bg=C["warn_bg"],
                         fg=C["warn"], wraplength=520, justify="left").pack(fill="x", ipady=6, ipadx=8)
            dev_var = tk.StringVar()
            if is_dev:
                r = tk.Frame(inner, bg=C["card"])
                r.pack(fill="x", pady=(8, 0))
                tk.Label(r, text=f"Festplatte - zur Freigabe '{src}' eintippen:", bg=C["card"]).pack(side="left")
                ttk.Entry(r, textvariable=dev_var, width=22).pack(side="left", padx=6)
            r3 = tk.Frame(inner, bg=C["card"])
            r3.pack(fill="x", pady=(10, 0))
            tk.Label(r3, text="Zum Bestaetigen ZURUECK eintippen:", bg=C["card"]).pack(side="left")
            cv = tk.StringVar()
            ttk.Entry(r3, textvariable=cv, width=14).pack(side="left", padx=6)

            def go(force=False):
                if cv.get().strip() != "ZURUECK":
                    return messagebox.showwarning("Rueckgaengig", "Bitte ZURUECK eintippen.", parent=d)
                if is_dev and dev_var.get().strip() != src:
                    return messagebox.showwarning("Rueckgaengig", "Geraetename stimmt nicht.", parent=d)
                d.destroy()
                part_off, deep, mapf = (self.part.off if self.part else 0), self.deep, self.map_used

                def job(log):
                    do_undo(src, uf, log, force=force, allow_device=is_dev)
                    log("")
                    log(f"=== Neue Analyse von {src} ===")
                    img = Image(src, mapf)
                    try:
                        parts = find_all_partitions(img, log)
                        p = next((q for q in parts if q.off == part_off),
                                 parts[0] if parts else Partition(0, img.size, "ganzes Image"))
                        return do_analyse(img, p, log, deep), deep
                    finally:
                        img.close()

                def done(res):
                    self.set_mode(False)
                    self._analysed(res)
                    self.set_busy(False, "Zurueckgesetzt - das Ergebnis zeigt den alten Zustand.")
                self.set_mode(True, src)
                self.run_bg("Setze zurueck ...", job, done)

            btns = tk.Frame(inner, bg=C["card"])
            btns.pack(fill="x", pady=(18, 0))
            ttk.Button(btns, text="Zuruecksetzen", style="Primary.TButton", command=go).pack(side="right")
            ttk.Button(btns, text="Abbrechen", command=d.destroy).pack(side="right", padx=8)
            d.grab_set()

        def save_report(self):
            p = filedialog.asksaveasfilename(title="Protokoll speichern", defaultextension=".txt",
                                             filetypes=[("Text", "*.txt")])
            if p:
                with open(p, "w", encoding="utf-8") as f:
                    f.write(self.txt.get("1.0", "end"))

    try:
        sys.setswitchinterval(0.002)     # Oberflaeche bleibt bei Hintergrundarbeit fluessiger
    except Exception:
        pass
    root = tk.Tk()
    global _GUI_APP
    _GUI_APP = App(root)
    root.mainloop()


def gui_possible():
    if not IS_WIN and not (os.environ.get("DISPLAY") or os.environ.get("WAYLAND_DISPLAY")):
        return False
    try:
        import tkinter  # noqa: F401
        return True
    except ImportError:
        return False



# ======================================================================
#  FAT12/16/32 (USB-Sticks, Speicherkarten) - nur lesend
# ======================================================================

class FatVol:
    def __init__(self, img, off):
        self.img, self.off = img, off
        b = img.read(off, 512)
        if not _fat_boot_ok(b):
            for ss in (512, 1024, 2048, 4096):
                b6 = img.read(off + 6 * ss, 512)
                if _fat_boot_ok(b6) and b6[0x52:0x5A] == b"FAT32   " and u16(b6, 11) == ss:
                    b = b6
                    self.from_backup = True
                    break
        bps, spc = u16(b, 11), b[13]
        rsvd, nf, rootent = u16(b, 14), b[16], u16(b, 17)
        tot = u16(b, 19) or u32(b, 32)
        fsz = u16(b, 22) or u32(b, 36)
        if bps not in (512, 1024, 2048, 4096) or spc == 0 or spc & (spc - 1) or not rsvd or nf not in (1, 2) \
                or not tot or not fsz or b[510:512] != b"\x55\xaa":
            raise RuntimeError("Kein gueltiger FAT-Bootsektor.")
        self.bps, self.cs = bps, bps * spc
        self.fat_off = off + rsvd * bps
        self.fsz = fsz * bps
        self.nf = nf
        self.root_off = self.fat_off + nf * self.fsz
        self.root_size = rootent * 32
        self.data_off = self.root_off + -(-self.root_size // bps) * bps
        self.nclus = (tot * bps - (self.data_off - off)) // self.cs
        # FAT32 erkennt man sicher an "FAT-Groesse 16 Bit = 0" (so macht es auch Linux); sonst nach Clusterzahl
        self.kind = "FAT32" if u16(b, 22) == 0 else ("FAT12" if self.nclus < 4085 else "FAT16")
        self.root_clus = u32(b, 44) if self.kind == "FAT32" else 0
        self.label = (b[71:82] if self.kind == "FAT32" else b[43:54]).decode("latin-1").strip()
        self.size = tot * bps
        fat = img.read(self.fat_off, self.fsz)
        if nf > 1 and fat[:4096].strip(b"\0") == b"":          # erste FAT kaputt -> Kopie
            fat = img.read(self.fat_off + self.fsz, self.fsz)
        self.fat = fat

    def nxt(self, c):
        f = self.fat
        if self.kind == "FAT32":
            v = u32(f, c * 4) & 0x0FFFFFFF if c * 4 + 4 <= len(f) else 0x0FFFFFFF
            return None if v >= 0x0FFFFFF8 or v < 2 else v
        if self.kind == "FAT16":
            v = u16(f, c * 2) if c * 2 + 2 <= len(f) else 0xFFFF
            return None if v >= 0xFFF8 or v < 2 else v
        o = c + c // 2
        if o + 2 > len(f):
            return None
        v = u16(f, o)
        v = v >> 4 if c & 1 else v & 0xFFF
        return None if v >= 0xFF8 or v < 2 else v

    def is_free(self, c):
        if self.kind == "FAT32":
            return c * 4 + 4 <= len(self.fat) and u32(self.fat, c * 4) & 0x0FFFFFFF == 0
        if self.kind == "FAT16":
            return c * 2 + 2 <= len(self.fat) and u16(self.fat, c * 2) == 0
        o = c + c // 2
        return o + 2 <= len(self.fat) and ((u16(self.fat, o) >> 4) if c & 1 else (u16(self.fat, o) & 0xFFF)) == 0

    def clus_off(self, c):
        return self.data_off + (c - 2) * self.cs

    def chain(self, c, limit=None):
        out, seen = [], set()
        while c and 2 <= c < self.nclus + 2 and c not in seen:
            seen.add(c)
            out.append(c)
            if limit and len(out) >= limit:
                break
            c = self.nxt(c)
        return out

    def is_dir_cluster(self, c):
        """Eindeutig: Jeder FAT-Unterordner beginnt mit den Eintraegen '.' und '..'."""
        if not 2 <= c < self.nclus + 2:
            return False
        b = self.img.read(self.clus_off(c), 64)
        return (b[0:11] == b".          " and b[11] & 0x10 and b[32:43] == b"..         " and b[43] & 0x10
                and (u16(b, 26) | (u16(b, 20) << 16 if self.kind == "FAT32" else 0)) == c)

    def read_dir(self, clus, deleted=False):
        if clus == 0 and self.kind != "FAT32":
            return self.img.read(self.root_off, self.root_size)
        if deleted:              # Kette ist geloescht: aufeinanderfolgende freie Cluster (hoechstens 64)
            out = []
            c = clus
            while len(out) < 64 and self.is_free(c) and 2 <= c < self.nclus + 2:
                out.append(c)
                c += 1
            return (b"".join(read_clusters(self.img, self.clus_off, self.cs, out, len(out) * self.cs))
                    or self.img.read(self.clus_off(clus), self.cs))
        cl = self.chain(clus or self.root_clus)
        return b"".join(read_clusters(self.img, self.clus_off, self.cs, cl, len(cl) * self.cs))


def _fat_sfn(e):
    base, ext = e[0:8].decode("cp850", "replace").rstrip(), e[8:11].decode("cp850", "replace").rstrip()
    if e[12] & 0x08:
        base = base.lower()
    if e[12] & 0x10:
        ext = ext.lower()
    return base + ("." + ext if ext else "")


def _fat_cksum(n11):
    c = 0
    for ch in n11:
        c = (((c & 1) << 7) + (c >> 1) + ch) & 0xFF
    return c


def _fat_time(e):
    d, t = u16(e, 24), u16(e, 22)
    try:
        return time.mktime((1980 + (d >> 9), (d >> 5) & 15, d & 31, t >> 11, (t >> 5) & 63, (t & 31) * 2, 0, 0, -1))
    except (OverflowError, ValueError):
        return None


def bits_set(bmp, start, count):
    """Anzahl gesetzter Bits (= belegte Einheiten) in bmp[start:start+count] (LSB zuerst)."""
    if count <= 0:
        return 0
    end = start + count
    n = 0
    a = start
    while a < end and a % 8:
        n += (bmp[a >> 3] >> (a & 7)) & 1 if (a >> 3) < len(bmp) else 1
        a += 1
    full_end = end - end % 8
    if a < full_end:
        chunk = bmp[a >> 3:full_end >> 3]
        n += int.from_bytes(chunk, "little").bit_count() + 8 * ((full_end - a) // 8 - len(chunk))
        a = full_end
    while a < end:
        n += (bmp[a >> 3] >> (a & 7)) & 1 if (a >> 3) < len(bmp) else 1
        a += 1
    return n


def deleted_state(used, total, unknown=False):
    """Zustand einer geloeschten Datei aus 'wie viel ihres Bereichs ist inzwischen wieder belegt'.
    'Neu belegt' heisst: dort liegt jetzt der Inhalt einer anderen (oft neueren) Datei - nicht 'kaputt'."""
    if unknown or total <= 0:
        return "unbekannt", ""
    if used == 0:
        return "intakt", TXT_FREE
    pct = used * 100 // total or 1
    if used >= total:
        return "ueberschrieben", "Bereich komplett neu belegt - dort steht jetzt anderer Inhalt"
    return "teilweise", f"{pct} % des Bereichs neu belegt - dort steht teilweise anderer Inhalt"


class DiskFull(RuntimeError):
    pass


def out_path(outdir, rel, used):
    """Zielpfad fuer rel; gleiche Namen (z. B. nach Ersetzen von Sonderzeichen) bekommen ' (2)', ' (3)' ..."""
    path = os.path.join(outdir, *rel.split("/"))
    key = os.path.normcase(path).lower()
    if key in used:
        base, ext = os.path.splitext(path)
        k = 2
        while os.path.normcase(f"{base} ({k}){ext}").lower() in used:
            k += 1
        path = f"{base} ({k}){ext}"
        key = os.path.normcase(path).lower()
    used.add(key)
    return path


def write_out(path, chunks, mtime=None):
    """Schreibt die Teile in path. Gibt Fehlertext oder '' zurueck; volles Ziel -> DiskFull."""
    try:
        os.makedirs(long_path(os.path.dirname(path)), exist_ok=True)
        with open(long_path(path), "wb") as f:
            for c in chunks:
                f.write(c)
        if mtime:
            try:
                os.utime(long_path(path), (mtime, mtime))
            except (OSError, OverflowError, ValueError):
                pass
        return ""
    except OSError as ex:
        if ex.errno == errno.ENOSPC:
            raise DiskFull("Das Ziel ist voll - Rettung angehalten. Bitte ein Ziel mit mehr Platz waehlen.")
        return f"Fehler beim Schreiben: {ex}"


def make_dir(path):
    """Legt einen Ordner an (auch leer). Gibt Fehlertext oder '' zurueck; volles Ziel -> DiskFull."""
    try:
        os.makedirs(long_path(path), exist_ok=True)
        return ""
    except OSError as ex:
        if ex.errno == errno.ENOSPC:
            raise DiskFull("Das Ziel ist voll - Rettung angehalten. Bitte ein Ziel mit mehr Platz waehlen.")
        return str(ex)


def read_clusters(img, clus_off, cs, cl, size, acc=None):
    """Inhalt der Cluster cl (hoechstens size Byte) in Stuecken: aufeinanderfolgende Cluster werden zusammen
    gelesen, je Aufruf hoechstens CHUNK Byte. acc (Liste [zahl]): zaehlt die dabei unlesbaren Bytes
    (nach dem Lesen geprueft, damit auch gerade erst entdeckte Fehler zaehlen)."""
    left, i = size, 0
    while i < len(cl) and left > 0:
        j = i + 1
        while j < len(cl) and cl[j] == cl[j - 1] + 1:
            j += 1
        off, n = clus_off(cl[i]), min((j - i) * cs, left)
        p = 0
        while p < n:
            k = min(CHUNK, n - p)
            chunk = img.read(off + p, k)
            if acc is not None and img.bad:
                acc[0] += img.bad_bytes(off + p, k)
            yield chunk
            p += k
        left -= n
        i = j


def zeros(n):
    """n Null-Bytes in Stuecken von hoechstens CHUNK."""
    while n > 0:
        k = min(CHUNK, n)
        yield bytes(k)
        n -= k


def only_match(r, only):
    """Gehoert der Pfad r (mit '/') zur Auswahl only? Genau gleich, darin oder darueber - nur an Pfadgrenzen."""
    for o in only:
        o = o.replace(os.sep, "/").strip("/")
        if not o or r == o or r.startswith(o + "/") or o.startswith(r + "/"):
            return True
    return False


def row_state(d, size, note, stt):
    """Ausdruecklicher Zustand einer FAT/exFAT/ext-Dateizeile (statt ihn spaeter aus dem Hinweistext zu raten)."""
    if not d:
        return "kaputt" if note else "ok"
    return stt or ("leer" if not size else "unbekannt")


def log_read_errors(img, log):
    """Zusammenfassung der Lesefehler an der Quelle (wie bei NTFS)."""
    if img.read_errors or img.skipped_bytes:
        log(f"  Lesefehler an der Quelle: {human(img.zeroed_bytes)} unlesbar"
            + (f", weitere {human(img.skipped_bytes)} hinter Fehlerserien uebersprungen (nicht versucht)"
               if img.skipped_bytes else "")
            + " - betroffene Dateien stehen als 'unsicher' in der Dateiliste (dort Nullen).")


def fat_entries(fv, clus, deleted, dir_deleted=False):
    """Eintraege eines Ordners: (name, attr, start, size, mtime, geloescht, startcluster_unsicher)."""
    data = fv.read_dir(clus, dir_deleted)
    lfn, out = [], []
    bad_sfn = set(b'"*+,./:;<=>?[\\]|')
    for i in range(0, len(data) - 31, 32):
        e = data[i:i + 32]
        if e[0] == 0:
            if not deleted:
                break
            lfn = []
            continue
        if e[11] == 0x0F:
            lfn.append(e)
            continue
        dele = e[0] == 0xE5
        if e[11] & 0x08 or (dele and not deleted):
            lfn = []
            continue
        n11 = bytearray(e[0:11])
        if n11[0] == 0x05:                      # 0x05 steht fuer ein echtes 0xE5 als erstes Zeichen
            n11[0] = 0xE5
        name = None
        if dele:
            frags = [x for x in lfn if x[0] == 0xE5]
            if frags and len({x[13] for x in frags}) == 1:
                ck = frags[0][13]
                cand = [c for c in range(0x20, 256) if c not in bad_sfn and _fat_cksum(bytes([c]) + bytes(n11[1:])) == ck]
                if len(cand) == 1:              # die Pruefsumme legt das 1. Zeichen eindeutig fest
                    n11[0] = cand[0]
                    raw = b"".join(x[1:11] + x[14:26] + x[28:32] for x in reversed(frags))
                    txt = raw.decode("utf-16-le", "replace").split("\x00")[0].replace("\uffff", "")
                    name = txt or None
        else:
            frags = [x for x in lfn if x[0] != 0xE5]
            if frags:
                ords = sorted(x[0] & 0x1F for x in frags)
                last = max(frags, key=lambda x: x[0] & 0x1F)
                if ords == list(range(1, len(frags) + 1)) and last[0] & 0x40 and \
                        all(x[13] == _fat_cksum(bytes(n11)) for x in frags):
                    raw = b"".join(x[1:11] + x[14:26] + x[28:32] for x in sorted(frags, key=lambda x: x[0] & 0x1F))
                    name = raw.decode("utf-16-le", "replace").split("\x00")[0].replace("\uffff", "") or None
        lfn = []
        if name is None:
            if dele and n11[0] == 0xE5:
                n11[0] = 0x5F
            name = _fat_sfn(bytes(n11) + e[11:])
        if name in (".", "..") or not name:
            continue
        hi = u16(e, 20) if fv.kind == "FAT32" else 0
        start = u16(e, 26) | (hi << 16)
        if e[11] & 0xC0 or (start and not 2 <= start < fv.nclus + 2) or \
                any(ch < 0x20 for ch in e[1:11]):
            continue                              # kein echter Eintrag (Datenmuell)
        hi_unsure = dele and fv.kind == "FAT32" and hi == 0 and fv.nclus + 2 > 0xFFFF
        out.append((name, e[11], start, u32(e, 28), _fat_time(e), dele, hi_unsure))
    return out


def fat_rescue(img, part, log, outdir, deleted=False, winsafe=True, only=None, listing=False):
    """FAT-Partition retten (nur lesend). Geloeschte Dateien: Inhalt ab Startcluster zusammenhaengend,
    nur wenn diese Cluster noch frei sind - sonst als 'unsicher' markiert."""
    fv = FatVol(img, part.off)
    log(f"{fv.kind}-Partition '{fv.label}': {human(fv.size)}, Cluster {fv.cs} Byte")
    if not listing:
        check_target(img, outdir)
        os.makedirs(outdir, exist_ok=True)
    rows, stats = [], {"ok": 0, "geloescht": 0, "unsicher": 0, "bytes": 0}
    seen = set()

    used = set()

    def walk(clus, rel, dele_parent):
        if clus in seen:
            return
        seen.add(clus)
        try:
            ents = fat_entries(fv, clus, deleted, dele_parent)
        except Exception as ex:
            log(f"  Ordner {rel or '/'} nicht lesbar: {ex}")
            return
        stats["dirs"] = stats.get("dirs", 0) + 1
        log.progress(f"Lese {fv.kind}: {stats['dirs']} Ordner, {len(rows)} Eintraege  -  {(rel or '/')[-60:]}")
        for name, attr, start, size, mt, dele, hi_unsure in ents:
            log.check()
            d = dele or dele_parent
            nm = safe_name(name, winsafe)
            r = ("_geloescht/" if dele and not dele_parent else "") + rel + nm
            if only and not only_match(r, only):
                continue
            if attr & 0x10:
                if listing:
                    rows.append((r + "/", 0, d, "", None, None, "", None))
                if not listing:
                    err = make_dir(os.path.join(outdir, *r.split("/")))
                    if err:
                        log(f"  Ordner {r} nicht anlegbar: {err}")
                if start and (not d or fv.is_free(start)) and fv.is_dir_cluster(start):
                    walk(start, r + "/", d)
                continue
            note, stt = "", ""
            if d:          # Kette geloescht: zusammenhaengend ab Startcluster, nur wenn noch frei
                n = -(-size // fv.cs) if size else 0
                n = max(0, min(n, fv.nclus + 2 - start)) if start else 0
                cl = list(range(start, start + n)) if start else []
                if hi_unsure:
                    note, stt = "unsicher: Windows loescht den oberen Teil der Startadresse - Inhalt evtl. falsch", "unbekannt"
                elif cl:
                    stt, why = deleted_state(sum(1 for c in cl if not fv.is_free(c)), len(cl))
                    note = why if stt != "intakt" else ""
                if not note and len(cl) * fv.cs < size:
                    note, stt = "unvollstaendig: reicht ueber das Ende des Datentraegers", "unbekannt"
            else:
                cl = fv.chain(start) if start else []
                if len(cl) * fv.cs < size:
                    note = "unvollstaendig: Clusterkette zu kurz"
            if listing:
                rows.append((r, size, d, note, mt, lambda im, lim, cl=cl, size=size: b"".join(read_clusters(im, fv.clus_off, fv.cs, cl, min(lim, size))),
                             row_state(d, size, note, stt), (fv.clus_off(cl[0]), fv.cs) if cl else None))
                continue
            path = out_path(outdir, r, used)
            acc = [0]
            err = write_out(path, read_clusters(img, fv.clus_off, fv.cs, cl, size, acc), mt)
            if acc[0]:
                note = "; ".join(x for x in (note, f"{human(acc[0])} unlesbar (Nullen)") if x)
            note = err or note
            stats["bytes"] += size
            stats["unsicher" if note else ("geloescht" if d else "ok")] += 1
            rows.append((os.path.relpath(path, outdir).replace(os.sep, "/"), size, d, note or "ok"))
            log.progress(f"Rette {fv.kind}: {stats['ok'] + stats['geloescht'] + stats['unsicher']} Dateien, "
                         f"{human(stats['bytes'])}  -  {r[-60:]}")

    walk(0 if fv.kind != "FAT32" else fv.root_clus, "", False)
    log.end_progress()
    if listing:
        return rows
    try:
        with open(os.path.join(outdir, "_dateiliste.csv"), "w", encoding="utf-8-sig", newline="") as f:
            w = csv.writer(f, delimiter=";")
            w.writerow(["Pfad", "Groesse", "geloescht", "Status"])
            for r in rows:
                w.writerow([r[0], r[1], "ja" if r[2] else "", r[3]])
    except OSError:
        pass
    log(f"Gesichert ({fv.kind}): {stats['ok']} Dateien ok, {stats['geloescht']} geloeschte, "
        f"{stats['unsicher']} unsicher/unvollstaendig, zusammen {human(stats['bytes'])}  ->  {outdir}")
    log_read_errors(img, log)
    return stats


# ======================================================================
#  exFAT (grosse USB-Sticks, SD-Karten) - lesen, retten, Boot-Region reparieren
# ======================================================================

def exfat_boot_checksum(region):
    """Pruefsumme ueber Sektor 0-10 der Boot-Region (Byte 106, 107, 112 von Sektor 0 ausgenommen)."""
    c = 0
    for i, b in enumerate(region):
        if i in (106, 107, 112):
            continue
        c = (((c << 31) | (c >> 1)) + b) & 0xFFFFFFFF
    return c


def exfat_region_ok(img, off):
    """Boot-Region (12 Sektoren ab off) eindeutig gueltig? Liefert Sektorgroesse oder None."""
    b = img.read(off, 512)
    if b[3:11] != b"EXFAT   " or b[510:512] != b"\x55\xaa" or b[11:64].strip(b"\0"):
        return None
    sh = b[108]
    if not 9 <= sh <= 12:
        return None
    ss = 1 << sh
    reg = img.read(off, 12 * ss)
    if len(reg) < 12 * ss:
        return None
    ck = exfat_boot_checksum(reg[:11 * ss])
    if any(u32(reg, 11 * ss + k) != ck for k in range(0, ss, 4)):
        return None
    return ss


class ExfatVol:
    def __init__(self, img, off, use_backup=False):
        self.img, self.off = img, off
        boot_off = off
        ss = exfat_region_ok(img, off)
        if not ss or use_backup:
            for s2 in (512, 1024, 2048, 4096):     # Backup-Boot-Region ab Sektor 12
                if exfat_region_ok(img, off + 12 * s2) == s2:
                    ss, boot_off = s2, off + 12 * s2
                    self.from_backup = True
                    break
        if not ss:
            raise RuntimeError("Kein gueltiger exFAT-Bootsektor (weder Haupt- noch Backup-Region).")
        b = img.read(boot_off, 512)
        self.ss = ss
        self.cs = ss << b[109]
        self.size = u64(b, 72) * ss
        self.fat_off = off + u32(b, 80) * ss
        self.heap = off + u32(b, 88) * ss
        self.nclus = u32(b, 92)
        self.root = u32(b, 96)
        self.kind = "exFAT"
        self.fat = img.read(self.fat_off, min(u32(b, 84) * ss, (self.nclus + 2) * 4))
        self.bitmap = None
        self.label = ""
        try:
            for e in self._raw_entries(self.root, True):
                if e[0] == 0x81 and self.bitmap is None:
                    self.bitmap = self.read_data(u32(e, 20), u64(e, 24), False)
                elif e[0] == 0x83:
                    self.label = e[2:2 + 2 * e[1]].decode("utf-16-le", "replace")
        except Exception:
            pass

    def clus_off(self, c):
        return self.heap + (c - 2) * self.cs

    def nxt(self, c):
        v = u32(self.fat, c * 4) if c * 4 + 4 <= len(self.fat) else 0xFFFFFFFF
        return None if v >= 0xFFFFFFF7 or v < 2 else v

    def is_free(self, c):
        if self.bitmap is None or not 2 <= c < self.nclus + 2:
            return False
        i = c - 2
        return i // 8 < len(self.bitmap) and not (self.bitmap[i // 8] >> (i % 8)) & 1

    def clusters(self, first, size, nofat):
        n = -(-size // self.cs) if size else 1
        if not 2 <= first < self.nclus + 2:
            return []
        if nofat:
            return list(range(first, first + min(n, self.nclus + 2 - first)))
        out, seen, c = [], set(), first
        while c and 2 <= c < self.nclus + 2 and c not in seen and len(out) < n:
            seen.add(c)
            out.append(c)
            c = self.nxt(c)
        return out

    def read_data(self, first, size, nofat):
        return b"".join(read_clusters(self.img, self.clus_off, self.cs, self.clusters(first, size, nofat), size))

    def _raw_entries(self, clus, nofat, size=None):
        cl = [] if size else self.clusters(clus, 1 << 40, False)
        data = self.read_data(clus, size, nofat) if size else b"".join(
            read_clusters(self.img, self.clus_off, self.cs, cl, len(cl) * self.cs))
        for i in range(0, len(data) - 31, 32):
            yield data[i:i + 32]


def exfat_entries(xv, clus, nofat, size, deleted):
    """(name, isdir, first, size, nofat, mtime, geloescht, valid_data_length) je Eintragssatz."""
    ents = list(xv._raw_entries(clus, nofat, size))
    out = []
    i = 0
    while i < len(ents):
        e = ents[i]
        t = e[0]
        if t == 0 and not deleted:
            break
        if t in (0x85, 0x05) and (t == 0x85 or deleted):
            n2 = e[1]
            grp = ents[i + 1:i + 1 + n2]
            dele = t == 0x05
            ok = len(grp) == n2 and n2 >= 2 and grp[0][0] == (0x40 if dele else 0xC0) and \
                all(g[0] == (0x41 if dele else 0xC1) for g in grp[1:])
            if ok:                  # Satz-Pruefsumme (eindeutig) - bei geloeschten mit wiederhergestelltem Typ-Bit
                ck = 0
                blob = bytearray(e + b"".join(grp))
                if dele:
                    for k in range(0, len(blob), 32):
                        blob[k] |= 0x80
                for k, by in enumerate(blob):
                    if k in (2, 3):
                        continue
                    ck = (((ck << 15) | (ck >> 1)) + by) & 0xFFFF
                ok = ck == u16(e, 2)
            if ok:
                st = grp[0]
                nl = st[3]
                name = b"".join(g[2:32] for g in grp[1:])[:2 * nl].decode("utf-16-le", "replace")
                first, dsize, vdl = u32(st, 20), u64(st, 24), u64(st, 8)
                attr = u16(e, 4)
                ts = u32(e, 12)
                try:
                    mt = time.mktime((1980 + (ts >> 25), (ts >> 21) & 15, (ts >> 16) & 31,
                                      (ts >> 11) & 31, (ts >> 5) & 63, (ts & 31) * 2, 0, 0, -1))
                except (OverflowError, ValueError):
                    mt = None
                if name and (first == 0 or 2 <= first < xv.nclus + 2):
                    out.append((name, bool(attr & 0x10), first, dsize, bool(st[1] & 2), mt, dele, vdl))
                i += 1 + n2
                continue
        i += 1
    return out


def exfat_rescue(img, part, log, outdir, deleted=False, winsafe=True, only=None, listing=False):
    xv = ExfatVol(img, part.off)
    log(f"exFAT-Partition '{xv.label}': {human(xv.size)}, Cluster {xv.cs} Byte"
        + (" (Bootsektor aus der Sicherung gelesen)" if getattr(xv, "from_backup", False) else ""))
    if not listing:
        check_target(img, outdir)
        os.makedirs(outdir, exist_ok=True)
    rows, stats = [], {"ok": 0, "geloescht": 0, "unsicher": 0, "bytes": 0, "dirs": 0}
    seen = set()
    used = set()

    def walk(first, nofat, size, rel, dele_parent):
        if first in seen:
            return
        seen.add(first)
        stats["dirs"] += 1
        log.progress(f"Lese exFAT: {stats['dirs']} Ordner, {len(rows)} Eintraege  -  {(rel or '/')[-60:]}")
        try:
            ents = exfat_entries(xv, first, nofat, size, deleted)
        except Exception as ex:
            log(f"  Ordner {rel or '/'} nicht lesbar: {ex}")
            return
        for name, isdir, f0, dsize, nf, mt, dele, vdl in ents:
            log.check()
            d = dele or dele_parent
            r = ("_geloescht/" if dele and not dele_parent else "") + rel + safe_name(name, winsafe)
            if only and not only_match(r, only):
                continue
            if isdir:
                if listing:
                    rows.append((r + "/", 0, d, "", None, None, "", None))
                if not listing:
                    err = make_dir(os.path.join(outdir, *r.split("/")))
                    if err:
                        log(f"  Ordner {r} nicht anlegbar: {err}")
                if f0 and (not d or all(xv.is_free(c) for c in xv.clusters(f0, dsize, True))):
                    walk(f0, nf if not d else True, dsize, r + "/", d)
                continue
            valid = vdl if 0 < vdl < dsize else dsize      # hinter ValidDataLength stehen definitionsgemaess Nullen
            cl = xv.clusters(f0, dsize, nf or d) if f0 and dsize else []
            note, stt = "", ""
            if d and not nf:
                note, stt = "unsicher: war zerstueckelt gespeichert - Inhalt evtl. falsch", "unbekannt"
            if d and cl and xv.bitmap is not None:
                s2, why = deleted_state(sum(1 for c in cl if not xv.is_free(c)), len(cl))
                if s2 != "intakt":
                    note, stt = why, s2
                elif not stt:
                    stt = "intakt"
            if len(cl) * xv.cs < dsize and not note:
                note, stt = "unvollstaendig: Clusterkette zu kurz", "unbekannt"
            if listing:
                rows.append((r, dsize, d, note, mt, lambda im, lim, cl=cl, size=dsize, valid=valid: (
                    b"".join(read_clusters(im, xv.clus_off, xv.cs, cl, min(lim, valid)))
                    + bytes(max(0, min(lim, size) - valid)))[:min(lim, size)],
                             row_state(d, dsize, note, stt), (xv.clus_off(cl[0]), xv.cs) if cl else None))
                continue
            path = out_path(outdir, r, used)
            acc = [0]

            def gen(cl=cl, dsize=dsize, valid=valid, acc=acc):
                got = 0
                for chunk in read_clusters(img, xv.clus_off, xv.cs, cl, valid, acc):
                    got += len(chunk)
                    yield chunk
                if got == valid:                  # Rest hinter ValidDataLength: Nullen
                    yield from zeros(dsize - valid)
            note = write_out(path, gen(), mt) or note
            if acc[0]:
                note = "; ".join(x for x in (note, f"{human(acc[0])} unlesbar (Nullen)") if x)
            stats["bytes"] += dsize
            stats["unsicher" if note else ("geloescht" if d else "ok")] += 1
            rows.append((os.path.relpath(path, outdir).replace(os.sep, "/"), dsize, d, note or "ok"))
            log.progress(f"Rette exFAT: {stats['ok'] + stats['geloescht'] + stats['unsicher']} Dateien, "
                         f"{human(stats['bytes'])}  -  {r[-60:]}")

    walk(xv.root, False, None, "", False)
    log.end_progress()
    if listing:
        return rows
    try:
        with open(os.path.join(outdir, "_dateiliste.csv"), "w", encoding="utf-8-sig", newline="") as f:
            w = csv.writer(f, delimiter=";")
            w.writerow(["Pfad", "Groesse", "geloescht", "Status"])
            for r in rows:
                w.writerow([r[0], r[1], "ja" if r[2] else "", r[3]])
    except OSError:
        pass
    log(f"Gesichert (exFAT): {stats['ok']} Dateien ok, {stats['geloescht']} geloeschte, "
        f"{stats['unsicher']} unsicher/unvollstaendig, zusammen {human(stats['bytes'])}  ->  {outdir}")
    log_read_errors(img, log)
    return stats


# ======================================================================
#  ext2/3/4 (Linux) - lesen, retten, Superblock aus Sicherung reparieren
# ======================================================================

_CRC32C = []
for _i in range(256):
    _c = _i
    for _ in range(8):
        _c = (_c >> 1) ^ 0x82F63B78 if _c & 1 else _c >> 1
    _CRC32C.append(_c)


def crc32c_raw(crc, data):
    """CRC32C ohne End-Invertierung (so wie ext4 seine Pruefsummen speichert)."""
    t = _CRC32C
    for b in data:
        crc = t[(crc ^ b) & 0xFF] ^ (crc >> 8)
    return crc


def ext_sb_ok(sb, group=None):
    """Superblock eindeutig gueltig? (Magic, plausible Werte, bei metadata_csum die CRC32C)."""
    if len(sb) < 1024 or u16(sb, 0x38) != 0xEF53:
        return False
    if u32(sb, 0x18) > 6 or not u32(sb, 0x20) or not u32(sb, 0x28) or not u32(sb, 0) or not u32(sb, 4):
        return False
    if group is not None and u16(sb, 0x5A) != group:
        return False
    if u32(sb, 0x64) & 0x400:                    # metadata_csum
        return crc32c_raw(0xFFFFFFFF, sb[:0x3FC]) == u32(sb, 0x3FC)
    return True


def ext_backup_groups(n):
    g, out = [1], set()
    for base in (3, 5, 7):
        x = base
        while x < n:
            out.add(x)
            x *= base
    return [1] + sorted(out)


def ext_find_backup_sb(img, off):
    """Erste gueltige Sicherungs-Superblock-Kopie: (byte_offset, gruppe) oder None."""
    for bs in (1024, 2048, 4096, 65536):
        for bpg in (8 * bs,):
            for g in ext_backup_groups(64):
                first = 1 if bs == 1024 else 0
                pos = off + (g * bpg + first) * bs
                if pos + 1024 > img.size:
                    break
                sb = img.read(pos, 1024)
                if ext_sb_ok(sb, g) and 1024 << u32(sb, 0x18) == bs:
                    return pos, g
    return None


class ExtVol:
    def __init__(self, img, off):
        self.img, self.off = img, off
        sb = img.read(off + 1024, 1024)
        self.from_backup = False
        if not ext_sb_ok(sb):
            bk = ext_find_backup_sb(img, off)
            if not bk:
                raise RuntimeError("Kein gueltiger ext-Superblock (auch keine Sicherungskopie).")
            sb = img.read(bk[0], 1024)
            self.from_backup = bk
        self.sb = sb
        self.bs = 1024 << u32(sb, 0x18)
        self.first = u32(sb, 0x14)
        self.bpg, self.ipg = u32(sb, 0x20), u32(sb, 0x28)
        self.isz = u16(sb, 0x58) if u32(sb, 0x4C) >= 1 else 128
        inc = u32(sb, 0x60)
        self.is64 = bool(inc & 0x80)
        self.dsz = (u16(sb, 0xFE) or 32) if self.is64 else 32
        self.nblocks = u32(sb, 4) | ((u32(sb, 0x150) << 32) if self.is64 else 0)
        self.ngroups = -(-(self.nblocks - self.first) // self.bpg)
        self.size = self.nblocks * self.bs
        self.label = sb[0x78:0x88].split(b"\0")[0].decode("utf-8", "replace")
        self.kind = "ext4" if inc & 0x40 or inc & 0x80 else ("ext3" if u32(sb, 0x5C) & 4 else "ext2")
        gdt_block = self.first + 1
        if self.from_backup:      # Gruppendeskriptoren folgen dem Sicherungs-Superblock
            gdt_block = (self.from_backup[0] - off) // self.bs + (1 if self.bs > 1024 else 1)
        self.gdt = img.read(off + gdt_block * self.bs, self.ngroups * self.dsz)
        self._bm = {}

    def group_desc(self, g):
        d = self.gdt[g * self.dsz:(g + 1) * self.dsz]
        it = u32(d, 8) | ((u32(d, 0x28) << 32) if self.is64 and self.dsz >= 64 else 0)
        bb = u32(d, 0) | ((u32(d, 0x20) << 32) if self.is64 and self.dsz >= 64 else 0)
        return it, bb

    def inode(self, n):
        g, i = (n - 1) // self.ipg, (n - 1) % self.ipg
        if not 0 <= g < self.ngroups:
            return None
        it, _ = self.group_desc(g)
        if not it or it >= self.nblocks:
            return None
        return self.img.read(self.off + it * self.bs + i * self.isz, self.isz)

    def block_free(self, b):
        g = (b - self.first) // self.bpg
        if not 0 <= g < self.ngroups:
            return False
        if g not in self._bm:
            _, bb = self.group_desc(g)
            self._bm[g] = self.img.read(self.off + bb * self.bs, self.bs) if bb and bb < self.nblocks else None
        bm = self._bm[g]
        if bm is None:
            return False
        i = (b - self.first) % self.bpg
        return not (bm[i // 8] >> (i % 8)) & 1

    def extents(self, ino):
        """Liste (logischer Block, physischer Block, Anzahl, uninitialisiert)."""
        ib = ino[0x28:0x28 + 60]
        flags = u32(ino, 0x20)
        out = []
        if flags & 0x80000:
            def walk(node, depth_guard=0):
                if u16(node, 0) != 0xF30A or depth_guard > 8:
                    return
                n, depth = u16(node, 2), u16(node, 6)
                for k in range(n):
                    e = node[12 + 12 * k:24 + 12 * k]
                    if len(e) < 12:
                        return
                    if depth == 0:
                        ln = u16(e, 4)
                        unin = ln > 32768
                        out.append((u32(e, 0), u32(e, 8) | (u16(e, 6) << 32), ln - 32768 if unin else ln, unin))
                    else:
                        leaf = u32(e, 4) | (u16(e, 8) << 32)
                        if leaf < self.nblocks:
                            walk(self.img.read(self.off + leaf * self.bs, self.bs), depth_guard + 1)
            walk(ib)
            return out
        ptrs = [u32(ib, 4 * k) for k in range(15)]
        per = self.bs // 4
        lb = 0

        def ind(blk, level):
            nonlocal lb
            if not blk or blk >= self.nblocks:
                lb += per ** level
                return
            data = self.img.read(self.off + blk * self.bs, self.bs)
            for k in range(per):
                p = u32(data, 4 * k)
                if level == 1:
                    if p and p < self.nblocks:
                        out.append((lb, p, 1, False))
                    lb += 1
                else:
                    ind(p, level - 1)
        for k in range(12):
            if ptrs[k] and ptrs[k] < self.nblocks:
                out.append((k, ptrs[k], 1, False))
        lb = 12
        for lvl, p in ((1, ptrs[12]), (2, ptrs[13]), (3, ptrs[14])):
            ind(p, lvl)
        return out

    def read_file(self, ino, size, sink=None, acc=None):
        """Dateiinhalt (size Byte) an sink oder als bytes (ohne sink nur fuer kleine Mengen: Ordner, Vorschau).
        acc (Liste [zahl]): zaehlt unlesbare Bytes."""
        if u32(ino, 0x20) & 0x10000000:            # inline data
            data = ino[0x28:0x28 + 60][:size]
            if sink:
                sink(data)
                return
            return data
        parts = []
        put = sink or parts.append
        pos = 0
        for lblk, pblk, n, unin in sorted(self.extents(ino)):
            start = lblk * self.bs
            if start >= size:
                break
            if start > pos:
                for z in zeros(start - pos):       # Luecke (sparse) in Stuecken
                    put(z)
                pos = start
            for k in range(0, n, 256):
                cnt = min(256, n - k)
                ln = min(cnt * self.bs, size - pos)
                if ln <= 0:
                    break
                if unin:
                    chunk = bytes(ln)
                else:
                    off = self.off + (pblk + k) * self.bs
                    chunk = self.img.read(off, ln)
                    if acc is not None and self.img.bad:
                        acc[0] += self.img.bad_bytes(off, ln)
                put(chunk)
                pos += ln
        if pos < size:
            for z in zeros(size - pos):           # Sparse-Ende
                put(z)
        if not sink:
            return b"".join(parts)


def _ext_read(xv, img, ino, n):
    v2 = copy.copy(xv)
    v2.img = img
    v2._bm = {}
    return v2.read_file(ino, n)


def ext_dir_entries(xv, ino, deleted):
    """(name, inode, typ, geloescht) - geloeschte Namen aus Luecken in den Verzeichnisbloecken."""
    size = u32(ino, 4) | (u32(ino, 0x6C) << 32)
    data = xv.read_file(ino, min(size, 256 << 20))
    out = []
    for b0 in range(0, len(data), xv.bs):
        blk = data[b0:b0 + xv.bs]
        p = 0
        while p + 8 <= len(blk):
            inum, rl, nl, ft = u32(blk, p), u16(blk, p + 4), blk[p + 6], blk[p + 7]
            if rl < 8 or p + rl > len(blk):
                break
            if inum and nl:
                out.append((blk[p + 8:p + 8 + nl].decode("utf-8", "replace"), inum, ft, False))
            if deleted:                                  # versteckte (geloeschte) Eintraege in der Luecke
                q = p + ((8 + nl + 3) & ~3)
                while q + 8 <= p + rl:
                    i2, r2, n2, f2 = u32(blk, q), u16(blk, q + 4), blk[q + 6], blk[q + 7]
                    if i2 and 0 < n2 and 8 + n2 <= r2 and q + 8 + n2 <= p + rl and f2 in (1, 2):
                        nm = blk[q + 8:q + 8 + n2]
                        if all(c >= 32 and c != 47 for c in nm):
                            out.append((nm.decode("utf-8", "replace"), i2, f2, True))
                        q += (8 + n2 + 3) & ~3
                    else:
                        q += 4
            p += rl
    return out


def ext_rescue(img, part, log, outdir, deleted=False, winsafe=True, only=None, listing=False):
    xv = ExtVol(img, part.off)
    log(f"{xv.kind}-Partition '{xv.label}': {human(xv.size)}, Block {xv.bs} Byte"
        + (" (Superblock aus der Sicherung gelesen)" if xv.from_backup else ""))
    if not listing:
        check_target(img, outdir)
        os.makedirs(outdir, exist_ok=True)
    rows, stats = [], {"ok": 0, "geloescht": 0, "unsicher": 0, "bytes": 0, "dirs": 0}
    seen = set()
    used = set()

    def walk(inum, rel, dele_parent):
        if inum in seen:
            return
        seen.add(inum)
        ino = xv.inode(inum)
        if not ino or (u16(ino, 0) & 0xF000) != 0x4000:
            return
        stats["dirs"] += 1
        log.progress(f"Lese {xv.kind}: {stats['dirs']} Ordner, {len(rows)} Eintraege  -  {(rel or '/')[-60:]}")
        try:
            ents = ext_dir_entries(xv, ino, deleted)
        except Exception as ex:
            log(f"  Ordner {rel or '/'} nicht lesbar: {ex}")
            return
        for name, inum2, ft, dele in ents:
            log.check()
            if name in (".", "..", "lost+found") and not dele:
                if name == "lost+found":
                    walk(inum2, rel + "lost+found/", dele_parent)
                continue
            i2 = xv.inode(inum2)
            if not i2:
                continue
            mode = u16(i2, 0)
            d = dele or dele_parent
            r = ("_geloescht/" if dele and not dele_parent else "") + rel + safe_name(name, winsafe)
            if only and not only_match(r, only):
                continue
            if (mode & 0xF000) == 0x4000:
                if listing:
                    rows.append((r + "/", 0, d, "", None, None, "", None))
                if not listing:
                    err = make_dir(os.path.join(outdir, *r.split("/")))
                    if err:
                        log(f"  Ordner {r} nicht anlegbar: {err}")
                if not dele or u32(i2, 0x14):
                    walk(inum2, r + "/", d)
                continue
            if (mode & 0xF000) != 0x8000:
                continue                                   # Symlinks, Geraete usw.
            size = u32(i2, 4) | (u32(i2, 0x6C) << 32)
            note, stt, pos = "", "", None
            if d:                                          # selbst geloescht ODER in einem geloeschten Ordner
                ext_ = xv.extents(i2)
                if not ext_ and size:
                    note, stt = "nicht rettbar: Blockliste beim Loeschen geleert (bei ext3/ext4 normal)", "nicht_rettbar"
                elif u32(i2, 0x14) == 0 and u16(i2, 0x1A):
                    note, stt = "unsicher: Inode inzwischen neu vergeben", "unbekannt"
                else:
                    blocks = [pb + k for _, pb, n, _ in ext_ for k in range(n)][:100000]
                    stt, why = deleted_state(sum(1 for b_ in blocks if not xv.block_free(b_)), len(blocks))
                    if stt != "intakt":
                        note = why
                    e0 = min(ext_) if ext_ else None
                    if e0 and e0[0] == 0 and not e0[3]:
                        pos = (xv.off + e0[1] * xv.bs, xv.bs)
            if listing:
                rows.append((r, size, d, note, u32(i2, 0x10) or None, None if note.startswith("nicht rettbar") else (lambda im, lim, i2=i2, size=size: _ext_read(xv, im, i2, min(lim, size))),
                             row_state(d, size, note, stt), pos))
                continue
            if note.startswith("nicht rettbar"):
                stats["unsicher"] += 1
                rows.append((r, size, d, note))
                continue
            path = out_path(outdir, r, used)
            acc = [0]
            try:
                os.makedirs(long_path(os.path.dirname(path)), exist_ok=True)
                with open(long_path(path), "wb") as f:
                    xv.read_file(i2, size, f.write, acc)
                mt = u32(i2, 0x10)
                if mt:
                    os.utime(long_path(path), (mt, mt))
            except OSError as ex:
                if ex.errno == errno.ENOSPC:
                    raise DiskFull("Das Ziel ist voll - Rettung angehalten. Bitte ein Ziel mit mehr Platz waehlen.")
                note = f"Fehler beim Schreiben: {ex}"
            if acc[0]:
                note = "; ".join(x for x in (note, f"{human(acc[0])} unlesbar (Nullen)") if x)
            stats["bytes"] += size
            stats["unsicher" if note else ("geloescht" if d else "ok")] += 1
            rows.append((os.path.relpath(path, outdir).replace(os.sep, "/"), size, d, note or "ok"))
            log.progress(f"Rette {xv.kind}: {stats['ok'] + stats['geloescht'] + stats['unsicher']} Dateien, "
                         f"{human(stats['bytes'])}  -  {r[-60:]}")

    walk(2, "", False)
    log.end_progress()
    if listing:
        return rows
    try:
        with open(os.path.join(outdir, "_dateiliste.csv"), "w", encoding="utf-8-sig", newline="") as f:
            w = csv.writer(f, delimiter=";")
            w.writerow(["Pfad", "Groesse", "geloescht", "Status"])
            for r in rows:
                w.writerow([r[0], r[1], "ja" if r[2] else "", r[3]])
    except OSError:
        pass
    log(f"Gesichert ({xv.kind}): {stats['ok']} Dateien ok, {stats['geloescht']} geloeschte, "
        f"{stats['unsicher']} unsicher/nicht rettbar, zusammen {human(stats['bytes'])}  ->  {outdir}")
    log_read_errors(img, log)
    return stats


def other_rescuer(fs):
    """Rettungsfunktion fuer ein Nicht-NTFS-Dateisystem oder None."""
    if not fs:
        return None
    if fs.startswith("FAT"):
        return fat_rescue
    if fs == "exFAT":
        return exfat_rescue
    if fs == "ext2/3/4":
        return ext_rescue
    return None


def _fat_boot_ok(b):
    if b[510:512] != b"\x55\xaa":
        return False
    bps, spc = u16(b, 11), b[13]
    return bps in (512, 1024, 2048, 4096) and spc and not spc & (spc - 1) and u16(b, 14) and b[16] in (1, 2) \
        and (u16(b, 19) or u32(b, 32)) and (u16(b, 22) or u32(b, 36))


def other_check(img, part):
    """Pruefung fuer FAT/exFAT. Liefert (Befund-Zeilen, Schritte[(key, text, standard, funktion)])."""
    lines, steps = [], []
    o = part.off
    if part.fs == "exFAT":
        main, back = exfat_region_ok(img, o), None
        for s2 in (512, 1024, 2048, 4096):
            if exfat_region_ok(img, o + 12 * s2) == s2:
                back = s2
                break
        if main and back and main == back:
            same = img.read(o, 12 * main)[:11 * main] == img.read(o + 12 * main, 11 * main)
            lines.append("Boot-Region: Haupt und Sicherung gueltig" + ("" if same else " (unterschiedlich - normal nach Groessenaenderung)"))
        elif back and not main:
            lines.append("FEHLER: Haupt-Boot-Region kaputt, Sicherung (Sektor 12-23) gueltig.")
            n = 12 * back
            steps.append(("exfat_boot", "Haupt-Boot-Region aus der Sicherung wiederherstellen", True,
                          lambda: img.write(o, img.read(o + n, n))))
        elif main and not back:
            lines.append("WARNUNG: Sicherungs-Boot-Region (Sektor 12-23) kaputt, Haupt-Region gueltig.")
            n = 12 * main
            steps.append(("exfat_backup", "Sicherungs-Boot-Region aus der Haupt-Region neu schreiben", True,
                          lambda: img.write(o + n, img.read(o, n))))
        else:
            lines.append("FEHLER: Haupt- und Sicherungs-Boot-Region kaputt - nicht sicher reparierbar. "
                         "Dateien retten oder PhotoRec verwenden.")
        try:
            xv = ExfatVol(img, o)
            if xv.bitmap is None:
                lines.append("WARNUNG: Belegungstabelle nicht gefunden - geloeschte Dateien nur eingeschraenkt pruefbar.")
        except RuntimeError:
            pass
        return lines, steps
    if part.fs and part.fs.startswith("FAT"):
        b0, b6 = img.read(o, 512), img.read(o + 6 * 512, 512)
        m_ok, k_ok = _fat_boot_ok(b0), _fat_boot_ok(b6) and b6[0x52:0x5A] == b"FAT32   "
        if m_ok:
            lines.append("Bootsektor gueltig.")
            is32 = b0[0x52:0x5A] == b"FAT32   " and u16(b0, 50) == 6
            if is32 and not k_ok:
                lines.append("WARNUNG: Sicherungs-Bootsektor (Sektor 6) kaputt.")
                steps.append(("fat_backup", "Sicherungs-Bootsektor (Sektor 6-8) aus dem Original neu schreiben", True,
                              lambda: img.write(o + 6 * 512, img.read(o, 3 * 512))))
        elif k_ok:
            lines.append("FEHLER: Bootsektor kaputt, Sicherungs-Bootsektor (Sektor 6) gueltig.")
            steps.append(("fat_boot", "Bootsektor (Sektor 0-2) aus der Sicherung wiederherstellen", True,
                          lambda: img.write(o, img.read(o + 6 * 512, 3 * 512))))
        else:
            lines.append("FEHLER: Bootsektor und Sicherung kaputt - nicht sicher reparierbar. Dateien retten oder PhotoRec.")
            return lines, steps
        try:
            fv = FatVol(img, o) if m_ok else None
        except RuntimeError:
            fv = None
        if fv and fv.nf == 2:
            f1, f2 = fv.fat_off, fv.fat_off + fv.fsz
            blk, fixes, differ = 65536, [], 0
            for k in range(0, fv.fsz, blk):
                n = min(blk, fv.fsz - k)
                bad1, bad2 = img.bad_bytes(f1 + k, n), img.bad_bytes(f2 + k, n)
                if bad1 and not bad2:              # (Quelle, Ziel, Laenge): lesbare Kopie -> unlesbare
                    fixes.append((f2 + k, f1 + k, n))
                elif bad2 and not bad1:
                    fixes.append((f1 + k, f2 + k, n))
                elif img.read(f1 + k, n) != img.read(f2 + k, n):
                    differ += 1
            if fixes:
                lines.append(f"FEHLER: {len(fixes)} Bereiche einer FAT-Kopie unlesbar (laut Mapdatei), die andere Kopie ist dort lesbar.")
                steps.append(("fat_copy", f"Unlesbare FAT-Bereiche aus der lesbaren Kopie ersetzen ({len(fixes)} Bereiche)", True,
                              lambda: [img.write(dst, img.read(src, n)) for src, dst, n in fixes]))
            if differ:
                lines.append(f"Hinweis: Die beiden FAT-Kopien unterscheiden sich in {differ} Bereichen. Welche stimmt, ist "
                             "nicht eindeutig erkennbar - daher keine automatische Reparatur (Windows: chkdsk /f).")
            elif not fixes:
                lines.append("FAT-Kopien identisch.")
        return lines, steps
    if part.fs == "ext2/3/4":
        sb = img.read(o + 1024, 1024)
        if ext_sb_ok(sb):
            lines.append("Superblock gueltig.")
            if u16(sb, 0x3A) & 2 or not u16(sb, 0x3A) & 1:
                lines.append("Hinweis: Dateisystem als 'nicht sauber' oder 'mit Fehlern' markiert - unter Linux "
                             "'e2fsck -f' ausfuehren (prueft und repariert die Verwaltungsdaten vollstaendig).")
            return lines, steps
        bk = ext_find_backup_sb(img, o)
        if not bk:
            lines.append("FEHLER: Superblock und alle gefundenen Sicherungen kaputt - nicht sicher reparierbar. "
                         "Dateien retten oder PhotoRec verwenden.")
            return lines, steps
        pos, g = bk
        lines.append(f"FEHLER: Superblock kaputt, Sicherungskopie in Gruppe {g} gueltig.")
        new = bytearray(img.read(pos, 1024))
        struct.pack_into("<H", new, 0x5A, 0)                  # Gruppennummer der Hauptkopie
        if u32(new, 0x64) & 0x400:
            struct.pack_into("<I", new, 0x3FC, crc32c_raw(0xFFFFFFFF, bytes(new[:0x3FC])))
        steps.append(("ext_sb", f"Superblock aus der Sicherung (Gruppe {g}) wiederherstellen", True,
                      lambda: img.write(o + 1024, bytes(new))))
        lines.append("Danach unter Linux 'e2fsck -f' ausfuehren: Die Sicherung kennt den aktuellen Belegungsstand nicht.")
        return lines, steps
    return [f"{part.fs}: Reparatur noch nicht verfuegbar."], []


def do_repair_other(img, part, log, confirm, target, undo_path):
    lines, steps = other_check(img, part)
    log(f"=== Pruefung {part.fs} ===")
    for line in lines:
        log("  " + line)
    if not steps:
        log("Nichts zu reparieren (oder nicht sicher reparierbar).")
        return
    if not confirm(target, [d for _, d, _, _ in steps]):
        log("Abgebrochen, nichts geschrieben.")
        return
    upath = undo_path or undo_path_for(target)
    if os.path.isdir(upath):
        upath = os.path.join(upath, os.path.basename(undo_path_for(target)))
    img.undo = UndoLog(upath, target, img.size)
    try:
        for _, d, _, fn in steps:
            fn()
            log("  erledigt: " + d)
    finally:
        img.undo.close()
    global LAST_UNDO
    LAST_UNDO = upath
    log(f"  Sicherung fuer Rueckgaengig: {upath}")
    log("Pruefe erneut (ohne Mapdatei - reparierte Stellen sind jetzt lesbar) ...")
    img2 = Image(target)
    try:
        for line in other_check(img2, part)[0]:
            log("  " + line)
    finally:
        img2.close()


# --------------------------------------------------------------------------
# Datentraeger-Art (HDD / SSD / USB-Stick / SD-Karte) und SMART-Zustand
# --------------------------------------------------------------------------

def _sys_read(p):
    try:
        with open(p) as f:
            return f.read().strip()
    except OSError:
        return ""


MEDIA_ADVICE = {
    "hdd": ["Mechanische Festplatte: bei Klick-/Kratzgeraeuschen oder vielen Lesefehlern SOFORT aufhoeren - jeder "
            "weitere Zugriff kann den Schaden vergroessern. Dann nur noch ein Image mit ddrescue ziehen (oder Labor).",
            "Dateien werden in der Reihenfolge ihrer Lage auf der Platte gelesen (wenig Kopfbewegung)."],
    "ssd": ["SSD: geloeschte Dateien sind wegen TRIM meist endgueltig weg (die SSD liefert dort Nullen) - "
            "vorhandene Dateien und verlorene Partitionen sind normal rettbar.",
            "SSDs fallen oft ohne Vorwarnung komplett aus: bei Fehlern zuerst ein Image ziehen, nicht lange suchen."],
    "flash": ["USB-Stick/SD-Karte: kein SMART, begrenzte Schreibzyklen. Karte am besten direkt im Kartenleser, "
              "Schreibschutz-Schalter der SD-Karte auf LOCK. Verschwindet das Geraet beim Lesen, liegt es oft am "
              "Controller - dann sofort ein Image ziehen und nur noch mit dem Image arbeiten.",
              "Zeigt der Stick mehr Kapazitaet als er hat (Faelschung), sind Daten hinter der echten Groesse verloren."],
}


def media_info(path):
    """Art des Datentraegers: dict(kind, cls, dev). cls: 'hdd', 'ssd', 'flash' oder '' (Image/unbekannt)."""
    info = {"kind": "Image-Datei", "cls": "", "dev": path}
    try:
        if not is_device_path(path):
            return info
        info["kind"] = "Laufwerk (Art unbekannt)"
        if IS_WIN:
            import subprocess
            import json as _json
            num = "".join(ch for ch in path if ch.isdigit())
            pr = subprocess.run(["powershell", "-NoProfile", "-Command",
                                 "Get-PhysicalDisk | Select-Object DeviceId,MediaType,BusType,HealthStatus | ConvertTo-Json"],
                                capture_output=True, timeout=25)
            data = _json.loads(pr.stdout.decode("utf-8", "replace") or "[]")
            for d in (data if isinstance(data, list) else [data]):
                if str(d.get("DeviceId")) != num:
                    continue
                mt, bus, hs = str(d.get("MediaType")), str(d.get("BusType")), str(d.get("HealthStatus"))
                ssd, hdd = mt in ("4", "SSD"), mt in ("3", "HDD")
                if bus in ("12", "13", "SD", "MMC"):
                    info.update(kind="SD-Karte", cls="flash")
                elif bus in ("7", "USB"):
                    info.update(kind="USB-SSD" if ssd else ("USB-Festplatte (HDD)" if hdd else "USB-Laufwerk/Stick"),
                                cls="ssd" if ssd else ("hdd" if hdd else "flash"))
                else:
                    info.update(kind=("NVMe-SSD" if bus in ("17", "NVMe") else "SSD") if ssd
                                else ("Festplatte (HDD)" if hdd else info["kind"]),
                                cls="ssd" if ssd else ("hdd" if hdd else ""))
                if hs not in ("0", "Healthy", "None"):
                    info["win_health"] = hs
            return info
        name = os.path.basename(os.path.realpath(path))
        base = name
        if not os.path.isdir(f"/sys/block/{base}"):          # Partition -> ganze Platte
            base = os.path.basename(os.path.dirname(os.path.realpath(f"/sys/class/block/{name}")))
        sysd = f"/sys/block/{base}"
        if not os.path.isdir(sysd):
            return info
        rot = _sys_read(sysd + "/queue/rotational") == "1"
        rem = _sys_read(sysd + "/removable") == "1"
        usb = "/usb" in os.path.realpath(sysd)
        info["dev"] = "/dev/" + base
        if base.startswith("mmcblk"):
            info.update(kind="SD-Karte/eMMC", cls="flash")
        elif base.startswith("nvme"):
            info.update(kind="NVMe-SSD", cls="ssd")
        elif base.startswith(("sr", "fd")):
            info.update(kind="optisches Laufwerk/Diskette", cls="")
        elif base.startswith(("loop", "md", "dm-", "nbd", "zd")):
            info.update(kind="virtuelles Geraet (Loop/RAID/Mapper)", cls="")
        elif usb and rem:
            info.update(kind="USB-Stick oder Kartenleser", cls="flash")
        elif usb:
            info.update(kind="USB-Festplatte (HDD laut Gehaeuse)" if rot else "USB-SSD", cls="hdd" if rot else "ssd")
        else:
            info.update(kind="Festplatte (HDD)" if rot else "SSD", cls="hdd" if rot else "ssd")
    except Exception:
        pass
    return info


def smart_eval(j):
    """smartctl-JSON auswerten -> (stufe, zeilen). stufe: 'ok', 'warnung', 'kritisch'."""
    crit, warn, info = [], [], []
    if j.get("smart_status", {}).get("passed") is False:
        crit.append("SMART-Gesamtstatus: NICHT BESTANDEN - das Laufwerk meldet selbst einen bevorstehenden Ausfall")
    raw = {}
    for a in j.get("ata_smart_attributes", {}).get("table", []):
        try:
            raw[int(a["id"])] = (int(a.get("raw", {}).get("value", 0)), int(a.get("value", 0)))
        except (KeyError, TypeError, ValueError):
            pass

    def r(i):
        return raw.get(i, (0, 0))[0]
    if r(197):
        crit.append(f"{r(197)} Sektoren warten auf Neuzuweisung (derzeit unlesbar, SMART 197)")
    if r(198):
        crit.append(f"{r(198)} nicht korrigierbare Sektoren (SMART 198)")
    if r(5):
        (crit if r(5) >= 50 else warn).append(f"{r(5)} Sektoren bereits ersetzt (SMART 5) - die Oberflaeche baut ab")
    if r(187):
        warn.append(f"{r(187)} gemeldete unkorrigierbare Lesefehler (SMART 187)")
    if r(10):
        warn.append(f"{r(10)} Anlaufwiederholungen des Motors (SMART 10) - mechanisches Problem")
    if r(199):
        warn.append(f"{r(199)} Uebertragungsfehler (SMART 199) - meist Kabel/Stecker/USB-Adapter, nicht die Platte")
    for i in (177, 231, 233):
        if i in raw and 0 < raw[i][1] <= 10:
            warn.append(f"SSD-Lebensdauer fast aufgebraucht (SMART {i}, Restwert {raw[i][1]})")
            break
    nv = j.get("nvme_smart_health_information_log", {})
    if nv:
        if nv.get("critical_warning"):
            crit.append(f"NVMe meldet eine kritische Warnung (Code {nv['critical_warning']})")
        if nv.get("media_errors"):
            warn.append(f"{nv['media_errors']} Medienfehler (NVMe)")
        if nv.get("percentage_used", 0) >= 100:
            crit.append(f"SSD-Lebensdauer verbraucht ({nv['percentage_used']} %)")
        elif nv.get("percentage_used", 0) >= 90:
            warn.append(f"SSD-Lebensdauer zu {nv['percentage_used']} % verbraucht")
        if "available_spare" in nv and nv["available_spare"] < nv.get("available_spare_threshold", 0):
            crit.append(f"Reservebloecke unter dem Grenzwert ({nv['available_spare']} %)")
    if j.get("uncorrected_reads"):
        warn.append(f"{j['uncorrected_reads']} unkorrigierbare Lesefehler (Windows-Zaehler)")
    if j.get("win_health"):
        crit.append(f"Windows meldet den Zustand '{j['win_health']}'")
    temp = j.get("temperature", {}).get("current")
    if temp and temp >= 55:
        warn.append(f"Temperatur {temp} Grad C - zu heiss, fuer Kuehlung sorgen (Luefter davor)")
    hours = j.get("power_on_time", {}).get("hours")
    if hours:
        info.append(f"Betriebsstunden: {hours}")
    level = "kritisch" if crit else ("warnung" if warn else "ok")
    return level, [("KRITISCH: " + x) for x in crit] + [("Warnung: " + x) for x in warn] + info


def _ata_smart_json(buf):
    """512 Byte SMART-Daten einer ATA-Platte (Befehl SMART READ DATA) in die Form bringen, die smart_eval liest."""
    table = []
    for k in range(30):
        e = bytes(buf[2 + 12 * k: 14 + 12 * k])
        if len(e) == 12 and e[0]:
            table.append({"id": e[0], "value": e[3], "raw": {"value": int.from_bytes(e[5:11], "little")}})
    j = {"ata_smart_attributes": {"table": table}}
    raw = {t["id"]: t["raw"]["value"] for t in table}
    temp = (raw.get(194) or raw.get(190) or 0) & 0xFF
    if 0 < temp < 120:
        j["temperature"] = {"current": temp}
    if raw.get(9):
        j["power_on_time"] = {"hours": raw[9] & 0xFFFFFFFF}
    return j if table else {}


def _smart_linux(dev):
    """SMART ohne Zusatzprogramm direkt vom Geraet lesen (nur Lese-Befehle): NVMe-Zustandsseite bzw.
    ATA 'SMART READ DATA' ueber SCSI-Durchreichung (geht auch durch die meisten USB-Adapter)."""
    import ctypes
    import fcntl
    fd = os.open(dev, os.O_RDONLY | os.O_NONBLOCK)
    try:
        buf = ctypes.create_string_buffer(512)
        if "nvme" in os.path.basename(dev):
            class NvmeCmd(ctypes.Structure):
                _fields_ = [("opcode", ctypes.c_ubyte), ("flags", ctypes.c_ubyte), ("rsvd1", ctypes.c_ushort),
                            ("nsid", ctypes.c_uint), ("cdw2", ctypes.c_uint), ("cdw3", ctypes.c_uint),
                            ("metadata", ctypes.c_ulonglong), ("addr", ctypes.c_ulonglong),
                            ("metadata_len", ctypes.c_uint), ("data_len", ctypes.c_uint),
                            ("cdw10", ctypes.c_uint), ("cdw11", ctypes.c_uint), ("cdw12", ctypes.c_uint),
                            ("cdw13", ctypes.c_uint), ("cdw14", ctypes.c_uint), ("cdw15", ctypes.c_uint),
                            ("timeout_ms", ctypes.c_uint), ("result", ctypes.c_uint)]
            cmd = NvmeCmd(opcode=0x02, nsid=0xFFFFFFFF, addr=ctypes.addressof(buf), data_len=512,
                          cdw10=(127 << 16) | 0x02, timeout_ms=10000)          # Get Log Page: SMART/Health
            fcntl.ioctl(fd, 0xC0484E41, cmd)
            d = buf.raw
            return {"nvme_smart_health_information_log": {
                        "critical_warning": d[0], "available_spare": d[3], "available_spare_threshold": d[4],
                        "percentage_used": d[5], "media_errors": int.from_bytes(d[160:176], "little")},
                    "temperature": {"current": max(0, u16(d, 1) - 273)},
                    "power_on_time": {"hours": int.from_bytes(d[128:144], "little")}}

        class SgIo(ctypes.Structure):
            _fields_ = [("interface_id", ctypes.c_int), ("dxfer_direction", ctypes.c_int),
                        ("cmd_len", ctypes.c_ubyte), ("mx_sb_len", ctypes.c_ubyte), ("iovec_count", ctypes.c_ushort),
                        ("dxfer_len", ctypes.c_uint), ("dxferp", ctypes.c_void_p), ("cmdp", ctypes.c_void_p),
                        ("sbp", ctypes.c_void_p), ("timeout", ctypes.c_uint), ("flags", ctypes.c_uint),
                        ("pack_id", ctypes.c_int), ("usr_ptr", ctypes.c_void_p), ("status", ctypes.c_ubyte),
                        ("masked_status", ctypes.c_ubyte), ("msg_status", ctypes.c_ubyte),
                        ("sb_len_wr", ctypes.c_ubyte), ("host_status", ctypes.c_ushort),
                        ("driver_status", ctypes.c_ushort), ("resid", ctypes.c_int),
                        ("duration", ctypes.c_uint), ("info", ctypes.c_uint)]
        # ATA PASS-THROUGH(16), PIO Daten-Eingang, 1 Sektor: SMART (B0h) / READ DATA (D0h), Kennung 4F C2
        cdb = (ctypes.c_ubyte * 16)(0x85, 0x08, 0x0E, 0, 0xD0, 0, 1, 0, 0, 0, 0x4F, 0, 0xC2, 0, 0xB0, 0)
        sense = ctypes.create_string_buffer(32)
        io = SgIo(interface_id=ord("S"), dxfer_direction=-3, cmd_len=16, mx_sb_len=32, dxfer_len=512,
                  dxferp=ctypes.addressof(buf), cmdp=ctypes.addressof(cdb), sbp=ctypes.addressof(sense), timeout=10000)
        fcntl.ioctl(fd, 0x2285, io)
        d = buf.raw
        if io.host_status or not d.strip(b"\0") or sum(d) & 0xFF:      # Pruefsumme der SMART-Seite muss 0 ergeben
            return {}
        return _ata_smart_json(d)
    finally:
        os.close(fd)


_WIN_SMART_PS = r"""$n=%s;$o=@{};
try{$d=Get-PhysicalDisk|Where-Object{$_.DeviceId -eq $n};$o.health=[string]$d.HealthStatus;
$o.rel=$d|Get-StorageReliabilityCounter|Select-Object Temperature,Wear,ReadErrorsUncorrected,PowerOnHours}catch{};
try{$o.pnp=[string](Get-CimInstance Win32_DiskDrive|Where-Object{$_.Index -eq $n}).PNPDeviceID;
$o.pred=@(Get-CimInstance -Namespace root\wmi -ClassName MSStorageDriver_FailurePredictStatus|Select-Object InstanceName,PredictFailure);
$o.data=@(Get-CimInstance -Namespace root\wmi -ClassName MSStorageDriver_FailurePredictData|Select-Object InstanceName,VendorSpecific)}catch{};
$o|ConvertTo-Json -Depth 4 -Compress"""


def _win_smart_json(o):
    """Antwort der Windows-Bordmittel (WMI) in die Form bringen, die smart_eval liest."""
    j = {}
    pnp = (o.get("pnp") or "").upper()

    def mine(rows):
        rows = [r for r in (rows or []) if isinstance(r, dict)]
        hit = [r for r in rows if pnp and str(r.get("InstanceName", "")).upper().startswith(pnp)]
        return hit[0] if hit else (rows[0] if len(rows) == 1 and not pnp else None)
    d = mine(o.get("data"))
    if d and d.get("VendorSpecific"):
        j.update(_ata_smart_json(bytes(int(x) & 0xFF for x in d["VendorSpecific"])))
    p = mine(o.get("pred"))
    if p is not None:
        j["smart_status"] = {"passed": not p.get("PredictFailure")}
    rel = o.get("rel") if isinstance(o.get("rel"), dict) else {}
    if rel.get("Wear") is not None and "ata_smart_attributes" not in j:
        j["nvme_smart_health_information_log"] = {"percentage_used": int(rel["Wear"])}
    if rel.get("ReadErrorsUncorrected"):
        j["uncorrected_reads"] = int(rel["ReadErrorsUncorrected"])
    if rel.get("Temperature") and "temperature" not in j:
        j["temperature"] = {"current": int(rel["Temperature"])}
    if rel.get("PowerOnHours") and "power_on_time" not in j:
        j["power_on_time"] = {"hours": int(rel["PowerOnHours"])}
    health = str(o.get("health") or "")
    if health and health not in ("Healthy", "0"):
        j["win_health"] = health
    elif health and not j:
        j["smart_status"] = {"passed": True}
    return j


def smart_check(dev):
    """SMART lesen -> (stufe, zeilen). Zuerst smartctl (falls installiert), sonst die eingebaute Abfrage:
    Windows ueber die Bordmittel (WMI), Linux direkt vom Geraet. stufe 'unbekannt', wenn nichts davon geht."""
    import subprocess
    import json as _json
    num = "".join(ch for ch in dev if ch.isdigit())
    exe = shutil.which("smartctl") or next((p for p in ("/usr/sbin/smartctl", "/sbin/smartctl",
                                                         r"C:\Program Files\smartmontools\bin\smartctl.exe")
                                            if os.path.exists(p)), None)
    if exe:
        for extra in ([], ["-d", "sat"]):
            try:
                pr = subprocess.run([exe, "-H", "-A", "-j"] + extra + [f"/dev/pd{num}" if IS_WIN else dev],
                                    capture_output=True, timeout=30)
                j = _json.loads(pr.stdout.decode("utf-8", "replace") or "{}")
            except Exception:
                j = {}
            if any(k in j for k in ("smart_status", "ata_smart_attributes", "nvme_smart_health_information_log")):
                return smart_eval(j)
    try:
        if IS_WIN:
            pr = subprocess.run(["powershell", "-NoProfile", "-Command", _WIN_SMART_PS % int(num or 0)],
                                capture_output=True, timeout=40)
            j = _win_smart_json(_json.loads(pr.stdout.decode("utf-8", "replace") or "{}"))
        else:
            j = _smart_linux(dev)
    except Exception:
        j = {}
    if j:
        return smart_eval(j)
    return "unbekannt", ["SMART nicht lesbar (" + ("nicht als Administrator gestartet, " if not is_admin() else "")
                         + "USB-Adapter reicht es nicht durch, oder das Geraet hat keins)."]


def media_report(img, log):
    """Einmal je Quelle: Art des Datentraegers, passende Arbeitsweise, SMART-Zustand. Aendert nichts."""
    if getattr(img, "_media_done", False):
        return
    img._media_done = True
    for note in getattr(img, "notes", []):
        log("  " + note)
    members = [m for m in getattr(img, "members", [img]) if m is not None]
    worst = "ok"
    for m in members:
        if not m.is_device:
            continue
        mi = media_info(m.path)
        m.media = mi
        log(f"  Datentraeger {m.path}: {mi['kind']}")
        if mi["cls"] in ("ssd", "flash"):
            m.skip_max = max(m.skip_max, 0) and min(m.skip_max, 256 << 10)   # Flash: Fehler sind kleinraeumig
        for line in MEDIA_ADVICE.get(mi["cls"], []):
            log("    - " + line)
        if mi.get("win_health"):
            log(f"    - KRITISCH: Windows meldet den Zustand '{mi['win_health']}' fuer dieses Laufwerk.")
            worst = "kritisch"
        if mi["cls"] == "flash":
            continue
        level, lines = smart_check(mi["dev"])
        for line in lines:
            log("    - SMART " + line)
        if level == "ok":
            log("    - SMART: keine Auffaelligkeiten.")
        if level == "kritisch" or (level == "warnung" and worst == "ok"):
            worst = level
    if worst == "kritisch":
        log("  !!! DAS LAUFWERK IST IN KRITISCHEM ZUSTAND. Empfehlung: jetzt NICHT lange suchen, sondern zuerst ein "
            "Image ziehen (ddrescue -d -r0 QUELLE image.img image.map) und danach nur mit dem Image arbeiten. "
            "Jeder Durchgang direkt auf der Platte kann der letzte sein.")
    img.health = worst


# --------------------------------------------------------------------------
# RAID: Verbund aus mehreren Platten/Images als EINE Quelle lesen (nur lesend)
#   raid:auto:A,B,C                Linux-Software-RAID (md): Level, Reihenfolge, Chunk aus den Koepfen
#   raid:raten:A,B,C               ohne Koepfe (Hardware-/Fake-RAID): RAID 0/5 durch Probieren bestimmen
#   raid:LEVEL:CHUNK_KB:LAYOUT:A,B,C   von Hand; fehlende Platte als 'fehlt'; LAYOUT ls/la/rs/ra oder -
# --------------------------------------------------------------------------

MD_MAGIC = 0xA92B4EFC
RAID_LAYOUTS = {"la": 0, "ra": 1, "ls": 2, "rs": 3, "-": 2, "": 2}
_GF_EXP, _GF_LOG = [0] * 512, [0] * 256


def _gf_init():
    x = 1
    for i in range(255):
        _GF_EXP[i] = x
        _GF_LOG[x] = i
        x <<= 1
        if x & 0x100:
            x ^= 0x11D
    for i in range(255, 512):
        _GF_EXP[i] = _GF_EXP[i - 255]


_gf_init()
_GF_TABS = {}


def _gf_mul(block, c):
    """Jedes Byte des Blocks im Koerper GF(2^8) mit c multiplizieren (RAID-6-Rechnung)."""
    if c == 1:
        return block
    t = _GF_TABS.get(c)
    if t is None:
        lc = _GF_LOG[c]
        t = _GF_TABS[c] = bytes([0] + [_GF_EXP[_GF_LOG[v] + lc] for v in range(1, 256)])
    return block.translate(t)


def _xor(blocks):
    n = len(blocks[0])
    acc = 0
    for b in blocks:
        acc ^= int.from_bytes(b, "little")
    return acc.to_bytes(n, "little")


def md_superblock(img):
    """Linux-Software-RAID-Kopf (md, Version 0.90 und 1.x) eines Mitglieds lesen: dict oder None."""
    size = img.size
    for off, ver in ((4096, "1.2"), (0, "1.1"), ((((size >> 9) - 16) & ~7) << 9, "1.0")):
        if off < 0 or off + 1024 > size:
            continue
        b = img.read(off, 4096)
        if u32(b, 0) != MD_MAGIC or u32(b, 4) != 1 or u64(b, 144) != off >> 9:
            continue
        dn = u32(b, 160)
        role = u16(b, 256 + 2 * dn) if 256 + 2 * dn + 2 <= 4096 else 0xFFFF
        return {"ver": ver, "uuid": b[16:32].hex(), "name": b[32:64].split(b"\0")[0].decode("utf-8", "replace"),
                "level": struct.unpack_from("<i", b, 72)[0], "layout": u32(b, 76), "chunk": u32(b, 88) * 512,
                "n": u32(b, 92), "role": role, "data_off": u64(b, 128) * 512, "msize": u64(b, 80) * 512,
                "events": u64(b, 200)}
    off = (size & ~0xFFFF) - 65536
    if off > 0:
        b = img.read(off, 4096)
        if u32(b, 0) == MD_MAGIC and u32(b, 4) == 0:
            return {"ver": "0.90", "uuid": (b[20:24] + b[52:64]).hex(), "name": "",
                    "level": struct.unpack_from("<i", b, 28)[0], "layout": u32(b, 256), "chunk": u32(b, 260),
                    "n": u32(b, 40), "role": u32(b, 3980), "data_off": 0, "msize": u32(b, 32) * 1024,
                    "events": u32(b, 156) | (u32(b, 160) << 32)}
    return None


def parse_raid_spec(path):
    """'raid:...' zerlegen -> (modus, [mitglieder oder None], level, chunk, layout)."""
    rest = path[5:]
    head, _, tail = rest.partition(":")
    if head.lower() in ("auto", "raten"):
        mode, fields, tail = head.lower(), None, tail
    else:
        f = rest.split(":", 3)
        if len(f) < 4:
            raise RuntimeError("RAID-Angabe unvollstaendig. Formen:  raid:auto:A,B,C   raid:raten:A,B,C   "
                               "raid:LEVEL:CHUNK_KB:LAYOUT:A,B,C  (LEVEL 0,1,4,5,6,10,linear; LAYOUT ls,la,rs,ra oder -)")
        mode, fields, tail = "manuell", f[:3], f[3]
    names = [x.strip() for x in tail.split(",") if x.strip()]
    names = [None if x.lower() in ("fehlt", "missing", "-") else x for x in names]
    if not names or all(x is None for x in names):
        raise RuntimeError("RAID: keine Mitglieder angegeben.")
    if mode != "manuell":
        return mode, names, None, None, None
    lv = fields[0].lower().replace("raid", "")
    level = -1 if lv in ("linear", "jbod") else (int(lv) if lv.isdigit() else None)
    if level not in (-1, 0, 1, 4, 5, 6, 10):
        raise RuntimeError(f"RAID-Level '{fields[0]}' wird nicht unterstuetzt (0, 1, 4, 5, 6, 10, linear).")
    try:
        chunk = int(fields[1] or 64) * 1024
    except ValueError:
        raise RuntimeError("RAID: CHUNK_KB muss eine Zahl sein (z. B. 64 oder 512).")
    lay = fields[2].lower()
    layout = RAID_LAYOUTS.get(lay, int(lay) if lay.isdigit() else None)
    if len(lay) == 2 and lay[0] in "nfo" and lay[1].isdigit() and int(lay[1]) >= 1:      # RAID 10: n2, f2, o2
        k = int(lay[1])
        layout = k if lay[0] == "n" else ((k << 8) | 1 | (0x10000 if lay[0] == "o" else 0))
    if layout is None:
        raise RuntimeError("RAID: LAYOUT muss ls, la, rs, ra oder - sein.")
    return mode, names, level, chunk, layout


_RAID_GUESSED = {}


class RaidImage(Image):
    """Mehrere Mitglieder als ein Datentraeger. Fehlende oder unlesbare Mitglieder werden - soweit das Level
    es hergibt - aus Paritaet bzw. Spiegel berechnet. Geschrieben wird nie."""

    def __init__(self, path, mapfile=None, writable=False):
        if writable:
            raise RuntimeError("Ein RAID-Verbund wird hier nur gelesen (Analyse und Retten). Reparieren ist am "
                               "Verbund nicht moeglich - erst die Dateien retten.")
        if mapfile:
            raise RuntimeError("Mapdatei und RAID-Quelle lassen sich nicht kombinieren (je Mitglied waere eine noetig).")
        self.path, self.writable, self.f = path, False, None
        self.bad, self.bad_starts, self.read_errors = [], [], 0
        self.align, self.notes, self.members = 1, [], []
        mode, names, level, chunk, layout = parse_raid_spec(_RAID_GUESSED.get(path, path))
        try:
            for nm in names:
                self.members.append(None if nm is None else Image(nm))
            self.is_device = any(m is not None and m.is_device for m in self.members)
            if mode == "auto":
                self._from_md()
            elif mode == "raten":
                self._guess()
            else:
                self._setup(level, chunk, layout, self.members, [0] * len(self.members), None)
        except Exception:
            self.close()
            raise
        self.notes.insert(0, f"RAID-Verbund: {self.desc}, nutzbare Groesse {human(self.size)}")

    def close(self):
        for m in self.members:
            if m is not None:
                m.close()

    def write(self, off, data):
        raise RuntimeError("Interner Schutz: ein RAID-Verbund wird nur gelesen - es wurde nichts geschrieben.")

    def _setup(self, level, chunk, layout, members, doffs, msize):
        n = len(members)
        miss = sum(m is None for m in members)
        self.level, self.chunk, self.layout, self.n = level, chunk, layout, n
        self.members, self.doffs = list(members), list(doffs)
        if level in (0, 4, 5, 6, 10) and (chunk < 512 or chunk % 512):
            raise RuntimeError("RAID: Chunk-Groesse muss ein Vielfaches von 512 Byte sein.")
        avail = [m.size - d for m, d in zip(members, doffs) if m is not None]
        if msize is None:
            msize = min(avail)
        msize = min(msize, max(avail))
        if level != -1 and level != 1:
            msize -= msize % chunk
        self.msize = msize
        self.copies = 1
        tol = {-1: 0, 0: 0, 1: n - 1, 4: 1, 5: 1, 6: 2}.get(level, 0)
        if level == 10:
            near, far, offs = layout & 0xFF or 2, (layout >> 8) & 0xFF or 1, bool(layout & 0x10000)
            self.r10 = (near, far, offs)
            rows = msize // chunk // far
            self.stride = chunk if offs else rows * chunk     # Abstand der 'far'-Kopien auf der Platte
            tol = n       # Pruefung je Chunk beim Lesen
            self.size = rows * n // near * chunk
        elif level == -1:
            self.lin = [m.size - d if m is not None else 0 for m, d in zip(members, doffs)]
            self.size = sum(self.lin)
        elif level == 0:
            self.size = n * msize
        elif level == 1:
            self.size = msize
        elif level in (4, 5):
            if n < 2:
                raise RuntimeError("RAID 4/5 braucht mindestens 2 Mitglieder.")
            if level == 5 and layout not in (0, 1, 2, 3):
                raise RuntimeError(f"RAID-5-Layout {layout} wird nicht unterstuetzt.")
            self.size = (n - 1) * msize
        elif level == 6:
            if n < 4 or layout != 2:
                raise RuntimeError("RAID 6 wird nur im Standardlayout (left-symmetric) mit mind. 4 Platten unterstuetzt.")
            self.size = (n - 2) * msize
        if miss > tol:
            raise RuntimeError(f"Zu viele Mitglieder fehlen ({miss}) - Level {level} vertraegt hoechstens {tol}.")
        nm = {-1: "linear/JBOD", 0: "RAID 0", 1: "RAID 1", 4: "RAID 4", 5: "RAID 5", 6: "RAID 6", 10: "RAID 10"}[level]
        lay = {0: "la", 1: "ra", 2: "ls", 3: "rs"}.get(layout, "-") if level == 5 else "-"
        if level == 10:
            lay = ("o" if self.r10[2] else "f" if self.r10[1] > 1 else "n") + str(self.r10[1] if self.r10[1] > 1 else self.r10[0])
        self.desc = (f"{nm}, {n} Mitglieder" + (f" ({miss} fehlt - wird berechnet)" if miss else "")
                     + (f", Chunk {chunk // 1024} KB" if level not in (-1, 1) else "")
                     + (f", Layout {lay}" if level in (5, 10) else ""))
        self.spec = "raid:{}:{}:{}:{}".format("linear" if level == -1 else level, chunk // 1024, lay,
                                              ",".join("fehlt" if m is None else m.path for m in self.members))

    def _from_md(self):
        sbs = [(m, md_superblock(m)) for m in self.members if m is not None]
        have = [(m, sb) for m, sb in sbs if sb]
        if not have:
            raise RuntimeError("Kein Linux-RAID-Kopf (md) auf den Mitgliedern gefunden. Bei Hardware-/Fake-RAID: "
                               "raid:raten:A,B,C  oder die Werte von Hand angeben (raid:LEVEL:CHUNK_KB:LAYOUT:A,B,C).")
        for m, sb in sbs:
            if not sb:
                self.notes.append(f"Hinweis: {m.path} traegt keinen RAID-Kopf und wird nicht verwendet.")
        uu = {}
        for m, sb in have:
            uu.setdefault(sb["uuid"], []).append((m, sb))
        grp = max(uu.values(), key=len)
        if len(uu) > 1:
            self.notes.append("Hinweis: Die Mitglieder gehoeren zu verschiedenen Verbuenden - verwendet wird der groesste.")
        ref = max(grp, key=lambda x: x[1]["events"])[1]
        n = ref["n"]
        if not 1 <= n <= 64:
            raise RuntimeError("RAID-Kopf unplausibel (Anzahl der Mitglieder).")
        slots, doffs = [None] * n, [0] * n
        stale = []
        for m, sb in grp:
            if sb["role"] >= n:
                self.notes.append(f"Hinweis: {m.path} ist Reserve/ausgefallen laut RAID-Kopf - nicht verwendet.")
                continue
            if sb["events"] < ref["events"]:
                stale.append((m, sb))
                continue
            slots[sb["role"]], doffs[sb["role"]] = m, sb["data_off"]
        for m, sb in stale:              # veraltetes Mitglied nur nehmen, wenn sein Platz sonst leer bliebe
            if slots[sb["role"]] is None:
                slots[sb["role"]], doffs[sb["role"]] = m, sb["data_off"]
                self.notes.append(f"WARNUNG: {m.path} ist aelter als der Rest (frueher aus dem Verbund gefallen) - "
                                  "wird mangels Alternative verwendet; Dateien, die danach geaendert wurden, pruefen.")
        self.notes.append(f"Linux-RAID (md {ref['ver']}){' ' + repr(ref['name']) if ref['name'] else ''} erkannt, "
                          f"{sum(x is not None for x in slots)} von {n} Mitgliedern vorhanden.")
        if ref["level"] not in (-1, 0, 1, 4, 5, 6, 10):
            raise RuntimeError(f"RAID-Level {ref['level']} laut RAID-Kopf wird nicht unterstuetzt.")
        self._setup(ref["level"], ref["chunk"] or 65536,
                    ref["layout"], slots, doffs, ref["msize"] or None)
        self.spec = self.path        # die Datenanfaenge stehen nur in den RAID-Koepfen: 'auto' beibehalten

    def _score(self):
        """Wie plausibel ist diese Zusammensetzung? Zaehlt Dateisysteme, deren innere Verweise aufgehen."""
        score = 0
        try:
            for p in find_partitions(self, Log(quiet=True)):
                bt = parse_boot(self.read(p.off, 512))
                if bt:
                    score += 1 + (4 if _start_confirmed(self, p.off, bt) else 0) + self._ntfs_probe(p.off, bt)
                elif p.fs == "ext2/3/4":
                    score += 1 + (4 if ext_find_backup_sb(self, p.off) else 0)
                elif p.fs and p.fs.startswith("FAT"):
                    b = self.read(p.off, 512)
                    fat = self.read(p.off + u16(b, 14) * u16(b, 11), 4)
                    score += 1 + (4 if fat[0] == b[21] and fat[1] == 0xFF else 0)
        except Exception:
            return 0
        return score

    def _ntfs_probe(self, off, bt):
        """Weitere Pruefpunkte, die ueber das ganze Volume verteilt liegen (Ende, Mitte, Journal, Hauptordner) -
        nur bei richtiger Reihenfolge, Chunk-Groesse und Paritaetslage gehen alle auf."""
        pts = 0
        cs, rs = bt["cs"], bt["rec_size"]
        mft = off + bt["mft_lcn"] * cs
        back = parse_boot(self.read(off + bt["total_sectors"] * bt["bps"], 512))
        if back and back["serial"] == bt["serial"]:
            pts += 2
        r0 = self.read(mft, rs)
        if r0[:4] == b"FILE" and r0 == self.read(off + bt["mirr_lcn"] * cs, rs):
            pts += 2
        for recno, sig, atype in ((2, (b"RSTR", b"RCRD"), 0x80), (5, (b"INDX",), 0xA0)):
            r = parse_record(self.read(mft + recno * rs, rs))
            for a in (r["attrs"] if r else []):
                if a.type == atype and not a.resident and a.runs and a.runs[0][2]:
                    runs = [x for x in a.runs if x[2]]
                    for v, n_, l in (runs[0], runs[-1]):       # Anfang und letztes Stueck
                        if self.read(off + l * cs, 4) in sig:
                            pts += 1
                        if atype == 0x80 and self.read(off + (l + n_ - 1) * cs, 4) in sig + (b"\xff\xff\xff\xff",):
                            pts += 1
                    break
        # Stichprobe quer durch die MFT: jeder Eintrag muss seine eigene Nummer tragen
        e0 = parse_record(r0)
        for a in (e0["attrs"] if e0 else []):
            if a.type == 0x80 and not a.resident and a.runs:
                nrec = sum(x[1] for x in a.runs) * cs // rs
                ok = tot = 0
                for k in range(1, 9):
                    want = nrec * k // 9
                    vcn, rem = divmod(want * rs, cs)
                    run = next((x for x in a.runs if x[0] <= vcn < x[0] + x[1] and x[2] is not None), None)
                    if run:
                        raw = self.read(off + (run[2] + vcn - run[0]) * cs + rem, 48)
                        tot += 1
                        ok += raw[:4] == b"FILE" and u32(raw, 0x2C) == want
                if tot and ok * 2 >= tot:
                    pts += 1 + ok
                break
        return pts

    def _guess(self):
        import itertools
        mem = list(self.members)
        n = len(mem)
        if not 2 <= n <= 6:
            raise RuntimeError("raid:raten geht mit 2 bis 6 Mitgliedern (sonst die Werte von Hand angeben).")
        has_sig = any(m is not None and m.read(510, 2) == b"\x55\xaa" for m in mem)
        best, ties = (0, None), 0
        miss = sum(m is None for m in mem)
        for level in (5, 6, 10, 0):
            if (level == 0 and miss) or (level == 5 and n < 3) or (level == 6 and (n < 4 or miss > 2)):
                continue
            for perm in itertools.permutations(mem):
                for chunk in (64, 128, 256, 512, 32, 16, 1024, 8, 4):
                    for layout in {5: (2, 0, 1, 3), 6: (2,), 10: (2, 0x201, 0x10201)}.get(level, (0,)):
                        try:
                            self._setup(level, chunk * 1024, layout, perm, [0] * n, None)
                        except RuntimeError:
                            continue
                        if has_sig and self.read(510, 2) != b"\x55\xaa":
                            continue          # Sektor 0 des Verbunds traegt weder Partitionstabelle noch Bootsektor
                        sc = self._score()
                        if sc > best[0]:
                            best, ties = (sc, (level, chunk * 1024, layout, perm)), 0
                        elif sc == best[0] and sc:
                            ties += 1
        if best[0] < 5:
            raise RuntimeError("RAID-Aufbau liess sich nicht bestimmen (kein Dateisystem ging bei irgendeiner "
                               "Kombination aus Reihenfolge, Chunk-Groesse und Layout auf). Werte von Hand angeben.")
        level, chunk, layout, perm = best[1]
        self._setup(level, chunk, layout, perm, [0] * n, None)
        _RAID_GUESSED[self.path] = self.spec
        self.notes.append(f"RAID-Aufbau durch Probieren bestimmt. Fuer spaeter direkt angeben:  {self.spec}")
        if ties and level != 10:           # bei RAID 10 sind vertauschte Spiegelpartner gleichwertig
            self.notes.append(f"WARNUNG: {ties} weitere Kombination(en) passten gleich gut - das Ergebnis ist nicht "
                              "eindeutig. Gerettete Dateien stichprobenweise oeffnen; bei Datenmuell andere Werte von Hand angeben.")

    # ---- Lesen ----
    def _get(self, i, o, l):
        """Stueck eines Mitglieds - None, wenn das Mitglied fehlt oder dort nicht lesbar ist."""
        m = self.members[i]
        if m is None:
            return None
        o += self.doffs[i]
        d = m.read(o, l)
        return None if m.bad_bytes(o, l) else d

    def _lost(self, pos, l, i=None, o=0):
        """Nicht berechenbar: liefern, was das Mitglied hergibt (sonst Nullen) und den Bereich als unlesbar merken."""
        self._note_bad(pos, pos + l)
        m = self.members[i] if i is not None else None
        return m.read(o + self.doffs[i], l) if m is not None else bytes(l)

    def _segment(self, pos, maxlen):
        n, ch = self.n, self.chunk
        if self.level == -1:
            base = 0
            for i, sz in enumerate(self.lin):
                if pos < base + sz:
                    l = min(maxlen, base + sz - pos)
                    d = self._get(i, pos - base, l)
                    return l, d if d is not None else self._lost(pos, l, i, pos - base)
                base += sz
            return maxlen, bytes(maxlen)
        if self.level == 1:
            l = min(maxlen, 1 << 20)
            for i in range(n):
                d = self._get(i, pos, l)
                if d is not None:
                    return l, d
            return l, self._lost(pos, l, next(i for i in range(n) if self.members[i] is not None), pos)
        c, inner = divmod(pos, ch)
        l = min(maxlen, ch - inner)
        if self.level == 0:
            i, o = c % n, (c // n) * ch + inner
            d = self._get(i, o, l)
            return l, d if d is not None else self._lost(pos, l, i, o)
        if self.level == 10:
            near, far, offs = self.r10
            dev, row = (c * near) % n, (c * near) // n * (far if offs else 1)
            where = []
            for f in range(far):                      # jede 'far'-Kopie liegt eine Platte weiter und um stride tiefer
                for k in range(near):
                    p = dev + f * near + k
                    where.append((p % n, (row + (p // n if far == 1 else 0)) * ch + f * self.stride + inner))
            for i, o in where:
                d = self._get(i, o, l)
                if d is not None:
                    return l, d
            return l, self._lost(pos, l, *where[0])
        nd = n - (2 if self.level == 6 else 1)
        stripe, d_idx = divmod(c, nd)
        so = stripe * ch + inner
        if self.level == 4:
            pd, idx = n - 1, d_idx
        elif self.level == 5:
            pd = (n - 1) - stripe % n if self.layout in (0, 2) else stripe % n
            idx = (d_idx if d_idx < pd else d_idx + 1) if self.layout in (0, 1) else (pd + 1 + d_idx) % n
        else:
            pd = (n - 1) - stripe % n
            idx = (pd + 2 + d_idx) % n
        d = self._get(idx, so, l)
        if d is not None:
            return l, d
        if self.level != 6:
            others = [self._get(j, so, l) for j in range(n) if j != idx]
            if all(x is not None for x in others):
                return l, _xor(others)
            return l, self._lost(pos, l, idx, so)
        # RAID 6: P = XOR aller Daten, Q = Summe g^k * D_k (k = Datenplatz), g = 2 in GF(2^8)
        D = [self._get((pd + 2 + k) % n, so, l) if k != d_idx else None for k in range(nd)]
        Pb, Qb = self._get(pd, so, l), self._get((pd + 1) % n, so, l)
        gone = [k for k in range(nd) if k != d_idx and D[k] is None]
        rest = [(k, D[k]) for k in range(nd) if D[k] is not None]
        if not gone and Pb is not None:
            return l, _xor([Pb] + [b for _, b in rest])
        if not gone and Qb is not None:
            acc = _xor([Qb] + [_gf_mul(b, _GF_EXP[k]) for k, b in rest])
            return l, _gf_mul(acc, _GF_EXP[(255 - d_idx) % 255])
        if len(gone) == 1 and Pb is not None and Qb is not None:
            a, b2 = sorted((d_idx, gone[0]))
            pxy = _xor([Pb] + [b for _, b in rest])
            qxy = _xor([Qb] + [_gf_mul(b, _GF_EXP[k]) for k, b in rest])
            den = _GF_EXP[b2 - a] ^ 1
            A = _GF_EXP[(b2 - a + 255 - _GF_LOG[den]) % 255]
            B = _GF_EXP[(255 - a + 255 - _GF_LOG[den]) % 255]
            da = _xor([_gf_mul(pxy, A), _gf_mul(qxy, B)])
            return l, da if d_idx == a else _xor([pxy, da])
        return l, self._lost(pos, l, idx, so)

    def _raw(self, off, n):
        t0 = time.perf_counter()
        try:
            out = bytearray(n)
            pos, end = off, min(off + n, self.size)
            while pos < end:
                l, d = self._segment(pos, end - pos)
                out[pos - off: pos - off + l] = d
                pos += l
            return bytes(out)
        finally:
            self.read_time += time.perf_counter() - t0


def raid_info(paths, log, guess=False):
    """Zeigt, was die RAID-Koepfe der Mitglieder sagen, und die passende Quell-Angabe."""
    any_sb = False
    for p in paths:
        im = Image(p)
        sb = md_superblock(im)
        im.close()
        if sb:
            any_sb = True
            role = "Reserve/ausgefallen" if sb["role"] >= sb["n"] else f"Platz {sb['role'] + 1} von {sb['n']}"
            log(f"  {p}: Linux-RAID md {sb['ver']}, Level {sb['level']}, {role}, Chunk {sb['chunk'] // 1024} KB, "
                f"Stand {sb['events']}, Verbund {sb['uuid'][:8]} {sb['name']}")
        else:
            log(f"  {p}: kein Linux-RAID-Kopf (Hardware-/Fake-RAID oder gar kein RAID)")
    src = f"raid:{'auto' if any_sb and not guess else 'raten'}:{','.join(paths)}"
    try:
        im = Image(src)
    except RuntimeError as ex:
        log(f"  Zusammensetzen nicht moeglich: {ex}")
        return None
    for note in im.notes:
        log("  " + note)
    log(f"  Als Quelle verwenden:  {im.spec}")
    im.close()
    return im.spec


# --------------------------------------------------------------------------
# Rohdateisuche: Dateien ohne Dateisystem an ihrem Inhalt erkennen (wie PhotoRec; ohne Namen und Ordner)
# --------------------------------------------------------------------------

class _Win:
    """Kleiner Lesepuffer, damit die Format-Pruefer nicht fuer jedes Byte einzeln auf die Quelle zugreifen."""

    def __init__(self, img):
        self.img, self.base, self.buf = img, -1, b""

    def get(self, off, n):
        if n > 1 << 20:
            return self.img.read(off, n)
        if not (self.base <= off and off + n <= self.base + len(self.buf)):
            self.base = off
            self.buf = self.img.read(off, max(n, 1 << 20))
        return self.buf[off - self.base: off - self.base + n]


def _sz_jpg(w, off, limit):
    pos, end = off + 2, off + limit
    while pos < end:
        h = w.get(pos, 4)
        if h[0] != 0xFF:
            return 0, ""
        m = h[1]
        if m == 0xD9:
            return pos + 2 - off, "jpg"
        if m == 0xFF:
            pos += 1
            continue
        if m == 0x01 or 0xD0 <= m <= 0xD8:
            pos += 2
            continue
        ln = (h[2] << 8) | h[3]
        if ln < 2 or m < 0xC0:
            return 0, ""
        pos += 2 + ln
        if m != 0xDA:
            continue
        while pos < end:                      # Bilddaten: bis zur naechsten echten Marke
            blk = w.get(pos, 1 << 20)
            i, hit = 0, -1
            while True:
                i = blk.find(b"\xff", i)
                if i < 0 or i + 1 >= len(blk):
                    break
                nx = blk[i + 1]
                if nx == 0 or 0xD0 <= nx <= 0xD7:
                    i += 2
                elif nx == 0xFF:
                    i += 1
                else:
                    hit = i
                    break
            if hit >= 0:
                pos += hit
                break
            pos += len(blk) - 1 if i >= 0 else len(blk)
        else:
            return 0, ""
    return 0, ""


def _sz_png(w, off, limit):
    pos = off + 8
    while pos < off + limit:
        h = w.get(pos, 8)
        ln, typ = int.from_bytes(h[:4], "big"), h[4:8]
        if not typ.isalpha() or ln > 1 << 30:
            return 0, ""
        pos += 12 + ln
        if typ == b"IEND":
            return pos - off, "png"
    return 0, ""


def _sz_gif(w, off, limit):
    h = w.get(off, 13)
    if h[:6] not in (b"GIF87a", b"GIF89a"):
        return 0, ""
    pos = off + 13 + (3 * (2 << (h[10] & 7)) if h[10] & 0x80 else 0)

    def subs(p):
        while p < off + limit:
            n = w.get(p, 1)[0]
            p += 1 + n
            if n == 0:
                return p
        return p
    while pos < off + limit:
        b = w.get(pos, 1)[0]
        if b == 0x3B:
            return pos + 1 - off, "gif"
        if b == 0x21:
            pos = subs(pos + 2)
        elif b == 0x2C:
            d = w.get(pos, 10)
            pos = subs(pos + 10 + (3 * (2 << (d[9] & 7)) if d[9] & 0x80 else 0) + 1)
        else:
            return 0, ""
    return 0, ""


def _sz_pdf(w, off, limit):
    last, pos, step = 0, off, 4 << 20
    while pos < off + limit:
        blk = w.img.read(pos, step + 8)
        nxt = blk.find(b"%PDF-", 1 if pos == off else 0)
        while nxt >= 0 and (pos + nxt) % 512:
            nxt = blk.find(b"%PDF-", nxt + 1)
        stop = nxt if nxt >= 0 else len(blk)
        i = blk.rfind(b"%%EOF", 0, stop)
        if i >= 0:
            last = pos + i + 5 - off
        if nxt >= 0 or (pos - off) - last > 32 << 20:
            break
        pos += step
    if not last:
        return 0, ""
    tail = w.get(off + last, 2)
    return last + (2 if tail == b"\r\n" else (1 if tail[:1] in (b"\n", b"\r") else 0)), "pdf"


def _sz_zip(w, off, limit):
    pos, names = off, []
    while pos < off + limit:
        h = w.get(pos, 30)
        if h[:4] == b"PK\x01\x02":
            break
        if h[:4] != b"PK\x03\x04":
            return 0, ""
        flags, csize, nlen, xlen = u16(h, 6), u32(h, 18), u16(h, 26), u16(h, 28)
        if len(names) < 40:
            names.append(w.get(pos + 30, min(nlen, 200)))
        body = pos + 30 + nlen + xlen
        if flags & 8 and csize == 0:          # Groesse steht erst hinter den Daten: naechsten Kopf suchen
            p2, found = body, -1
            while p2 < off + limit and found < 0:
                blk = w.img.read(p2, (4 << 20) + 4)
                cands = [x for x in (blk.find(b"PK\x03\x04"), blk.find(b"PK\x01\x02")) if x >= 0]
                if cands:
                    found = p2 + min(cands)
                p2 += 4 << 20
            if found < 0:
                return 0, ""
            pos = found
        elif csize == 0xFFFFFFFF:
            return 0, ""                      # ZIP64 (> 4 GB) wird nicht unterstuetzt
        else:
            pos = body + csize
    cd = pos
    blk = w.img.read(cd, 16 << 20)
    i = blk.find(b"PK\x05\x06")
    while i >= 0:
        if i + 22 <= len(blk) and u32(blk, i + 16) + u32(blk, i + 12) == cd + i - off and u32(blk, i + 16) == cd - off:
            ext = "zip"
            first = names[0] if names else b""
            if any(x.startswith(b"word/") for x in names):
                ext = "docx"
            elif any(x.startswith(b"xl/") for x in names):
                ext = "xlsx"
            elif any(x.startswith(b"ppt/") for x in names):
                ext = "pptx"
            elif first == b"mimetype":
                mt = w.get(off + 38, 60)
                ext = "odt" if b"opendocument.text" in mt else ("ods" if b"spreadsheet" in mt else (
                    "odp" if b"presentation" in mt else ("epub" if b"epub" in mt else "zip")))
            elif any(x == b"AndroidManifest.xml" for x in names):
                ext = "apk"
            elif any(x.startswith(b"META-INF/") for x in names):
                ext = "jar"
            return cd + i + 22 + u16(blk, i + 20) - off, ext
        i = blk.find(b"PK\x05\x06", i + 1)
    return 0, ""


_MP4_BOXES = {b"ftyp", b"moov", b"mdat", b"free", b"skip", b"wide", b"uuid", b"meta", b"moof", b"mfra", b"pnot",
              b"pdin", b"sidx", b"styp", b"udta", b"PICT", b"prfl", b"junk", b"idat", b"iloc"}


def _sz_mp4(w, off, limit):
    h = w.get(off, 16)
    if h[4:8] != b"ftyp" or not 8 <= int.from_bytes(h[:4], "big") <= 4096:
        return 0, ""
    brand = h[8:12]
    pos, seen = off, set()
    while pos < off + limit:
        b = w.get(pos, 16)
        sz, typ = int.from_bytes(b[:4], "big"), b[4:8]
        if typ not in _MP4_BOXES:
            break
        if sz == 1:
            sz = int.from_bytes(b[8:16], "big")
        if sz < 8 or pos + sz > w.img.size:
            break
        seen.add(typ)
        pos += sz
    if not seen & {b"moov", b"mdat", b"meta"}:
        return 0, ""
    ext = ("mov" if brand == b"qt  " else "heic" if brand in (b"heic", b"heix", b"mif1", b"msf1", b"hevc") else
           "avif" if brand == b"avif" else "m4a" if brand in (b"M4A ", b"M4B ") else
           "3gp" if brand[:2] == b"3g" else "cr3" if brand == b"crx " else "mp4")
    return pos - off, ext


def _sz_riff(w, off, limit):
    h = w.get(off, 12)
    ext = {b"WAVE": "wav", b"AVI ": "avi", b"WEBP": "webp"}.get(h[8:12])
    sz = u32(h, 4) + 8
    return (sz + (sz & 1), ext) if ext and 12 < sz <= limit else (0, "")


def _sz_bmp(w, off, limit):
    h = w.get(off, 18)
    sz = u32(h, 2)
    if u32(h, 6) == 0 and 26 <= u32(h, 10) <= 2048 and u32(h, 14) in (12, 40, 52, 56, 108, 124) \
            and 54 <= sz <= min(limit, 512 << 20):
        return sz, "bmp"
    return 0, ""


def _sz_7z(w, off, limit):
    h = w.get(off, 32)
    sz = 32 + u64(h, 12) + u64(h, 20)
    return (sz, "7z") if h[6] == 0 and 32 < sz <= limit else (0, "")


def _sz_ole(w, off, limit):
    h = w.get(off, 512)
    ss, nfat = 1 << u16(h, 30), u32(h, 44)
    if u16(h, 30) not in (9, 12) or not 0 < nfat < 1 << 16 or u16(h, 28) != 0xFFFE:
        return 0, ""
    sz = min((nfat * (ss // 4) + 1) * ss, limit, max(0, w.img.size - off))
    body = w.img.read(off, min(sz, 32 << 20))
    ext = ("doc" if "WordDocument".encode("utf-16-le") in body else
           "xls" if "Workbook".encode("utf-16-le") in body or "Book".encode("utf-16-le") in body else
           "ppt" if "PowerPoint Document".encode("utf-16-le") in body else
           "msg" if "__substg1.0".encode("utf-16-le") in body else "ole")
    return sz, ext


def _sz_sqlite(w, off, limit):
    h = w.get(off, 32)
    ps = int.from_bytes(h[16:18], "big")
    ps = 65536 if ps == 1 else ps
    pages = int.from_bytes(h[28:32], "big")
    if ps < 512 or ps & (ps - 1) or not pages or ps * pages > limit:
        return 0, ""
    return ps * pages, "sqlite"


CARVERS = [   # (Lage der Kennung im Sektor, Kennung, Gruppe, Pruefer, groesste Datei)
    (0, b"\xff\xd8\xff", "jpg", _sz_jpg, 96 << 20), (0, b"\x89PNG\r\n\x1a\n", "png", _sz_png, 256 << 20),
    (0, b"GIF8", "gif", _sz_gif, 64 << 20), (0, b"%PDF-", "pdf", _sz_pdf, 1 << 30),
    (0, b"PK\x03\x04", "zip", _sz_zip, 4 << 30), (4, b"ftyp", "mp4", _sz_mp4, 64 << 30),
    (0, b"RIFF", "riff", _sz_riff, 4 << 30), (0, b"BM", "bmp", _sz_bmp, 512 << 20),
    (0, b"7z\xbc\xaf\x27\x1c", "7z", _sz_7z, 64 << 30), (0, b"\xd0\xcf\x11\xe0\xa1\xb1\x1a\xe1", "ole", _sz_ole, 2 << 30),
    (0, b"SQLite format 3\0", "sqlite", _sz_sqlite, 64 << 30),
]
CARVE_GROUPS = {"jpg": "jpg", "png": "png", "gif": "gif", "pdf": "pdf", "zip": "zip docx xlsx pptx odt ods odp epub apk jar",
                "mp4": "mp4 mov heic avif m4a 3gp cr3", "riff": "wav avi webp", "bmp": "bmp", "7z": "7z",
                "ole": "doc xls ppt msg", "sqlite": "sqlite"}


def free_ranges(vol):
    """Freie Bereiche eines NTFS-Volumes laut Belegungstabelle (auf 8 Cluster genau)."""
    import re
    bmp = vol.cluster_bitmap()
    if bmp is None:
        raise RuntimeError("Die Belegungstabelle ($Bitmap) ist nicht sicher lesbar - bitte ohne --nur-frei suchen.")
    top = vol.boot["clusters"]
    out = []
    for m in re.finditer(rb"\x00{2,}", bmp):
        a, e = m.start() * 8, min(m.end() * 8, top)
        if e > a:
            out.append((vol.lcn_off(a), vol.lcn_off(e)))
    return out


def carve(img, log, outdir, ranges=None, types=None):
    """Sucht Dateien an ihren Kennungen (jede 512-Byte-Grenze) und schreibt sie nach outdir/<typ>/.
    ranges: Liste (start, ende) der zu durchsuchenden Bereiche; None = ganze Quelle.
    Grenze des Verfahrens: zerstueckelt gespeicherte Dateien kommen unvollstaendig heraus, Namen gibt es nicht."""
    check_target(img, outdir)
    os.makedirs(outdir, exist_ok=True)
    active = [c for c in CARVERS if not types or c[2] in types or set(CARVE_GROUPS[c[2]].split()) & set(types)]
    if not active:
        raise RuntimeError("Unbekannter Dateityp. Moeglich: " + ", ".join(sorted(CARVE_GROUPS)))
    ranges = sorted(ranges) if ranges else [(0, img.size)]
    total = sum(e - a for a, e in ranges)
    log(f"Rohdateisuche in {human(total)} nach: {', '.join(c[2] for c in active)}")
    log(f"  Ziel: {outdir}   (Dateien ohne Namen, sortiert nach Typ; Liste in _rohdateien.csv)")
    w = _Win(img)
    CH = 8 << 20
    rows, counts, done, skip_until, full = [], {}, 0, 0, False
    for ra, re_ in ranges:
        pos = ra - ra % 512
        while pos < re_ and not full:
            n = min(CH, re_ - pos)
            b = img.read(pos, n)
            cand = []
            for k, (rel, sig, _, _, _) in enumerate(active):
                i = b.find(sig)
                while i >= 0:
                    if (pos + i - rel) % 512 == 0 and i >= rel:
                        cand.append((pos + i - rel, k))
                    i = b.find(sig, i + 1)
            for off, k in sorted(cand):
                if off < skip_until:
                    continue
                _, _, grp, fn, limit = active[k]
                try:
                    size, ext = fn(w, off, min(limit, img.size - off))
                except (struct.error, IndexError):
                    size = 0
                if size < 128 or off + size > img.size:
                    continue
                if types and ext not in types and grp not in types:
                    skip_until = off + size          # erkannt, aber nicht gewuenscht: Inneres nicht absuchen
                    continue
                counts[ext] = counts.get(ext, 0) + 1
                sub = os.path.join(outdir, ext)
                name = f"datei_{off:014d}.{ext}"
                try:
                    os.makedirs(sub, exist_ok=True)
                    with open(long_path(os.path.join(sub, name)), "wb") as f:
                        p2 = 0
                        while p2 < size:
                            f.write(img.read(off + p2, min(CHUNK, size - p2)))
                            p2 += CHUNK
                            log.check()
                except OSError as ex:
                    if ex.errno == errno.ENOSPC:
                        log("  ABBRUCH: Das Ziel ist voll.")
                        full = True
                        break
                    log(f"  Konnte {name} nicht schreiben: {ex.strerror}")
                    continue
                bad = img.bad_bytes(off, size)
                rows.append((off, size, ext, os.path.join(ext, name), f"{human(bad)} unlesbar (Nullen)" if bad else ""))
                skip_until = off + size
            done += n
            pos += n
            log.rate("carve", f"Rohdateisuche ({sum(counts.values())} Dateien gefunden) ...", done, total)
    log.end_progress()
    try:
        with open(os.path.join(outdir, "_rohdateien.csv"), "w", newline="", encoding="utf-8") as f:
            cw = csv.writer(f, delimiter=";")
            cw.writerow(["Position", "Groesse", "Typ", "Datei", "Hinweis"])
            cw.writerows(rows)
    except OSError:
        pass
    log(f"Rohdateisuche fertig: {sum(counts.values())} Dateien ({human(sum(r[1] for r in rows))})  -  "
        + ", ".join(f"{v} x {k}" for k, v in sorted(counts.items())))
    return counts


# --------------------------------------------------------------------------
# Image erstellen (eingebaut, wie ddrescue): Abbild + Mapdatei, fortsetzbar, schonend
# --------------------------------------------------------------------------

def _write_map(path, size, marks, pos=0):
    """ddrescue-kompatible Mapdatei schreiben. marks: Liste (start, ende, zeichen); alles andere gilt als gelesen (+)."""
    lines = ["# Mapfile. Created by ntfsrettung " + VERSION, "# current_pos  current_status  current_pass",
             f"0x{pos:08X}     {'+' if not marks else '?'}               1", "#      pos        size  status"]
    cur = 0
    for a, e, ch in sorted(marks):
        a, e = max(a, cur), min(e, size)
        if e <= a:
            continue
        if a > cur:
            lines.append(f"0x{cur:08X}  0x{a - cur:08X}  +")
        lines.append(f"0x{a:08X}  0x{e - a:08X}  {ch}")
        cur = e
    if cur < size:
        lines.append(f"0x{cur:08X}  0x{size - cur:08X}  +")
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        f.write("\n".join(lines) + "\n")
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def image_copy(src, dst, mapfile, log, retry=True):
    """Abbild der Quelle in eine Datei schreiben - die Quelle wird nur gelesen.
    1. Durchgang: alles Lesbare zuegig holen; hinter Fehlerserien wird uebersprungen (schont die Platte).
    2. Durchgang (retry): nur die uebersprungenen Stellen blockweise nachlesen.
    Die Mapdatei haelt fest, was fehlt; mit vorhandenem Abbild + Mapdatei wird fortgesetzt statt neu begonnen."""
    if is_device_path(dst):
        raise RuntimeError("Das Ziel muss eine Datei sein, keine Festplatte.")
    dst = os.path.abspath(dst)
    mapfile = mapfile or dst + ".map"
    if os.path.abspath(src) == dst:
        raise RuntimeError("Quelle und Ziel sind dieselbe Datei.")
    img = Image(src)
    try:
        folder = os.path.dirname(dst) or "."
        check_target(img, folder)
        os.makedirs(folder, exist_ok=True)
        media_report(img, log)
        size = img.size
        resume = os.path.exists(dst) and os.path.exists(mapfile)
        if os.path.exists(dst) and not resume:
            raise RuntimeError(f"{dst} gibt es schon (ohne Mapdatei). Bitte einen anderen Namen waehlen oder die Datei loeschen.")
        todo = load_ddrescue_map(mapfile) if resume else [(0, size)]
        todo = [(a, min(e, size)) for a, e in todo if a < size]
        need = sum(e - a for a, e in todo)
        free = shutil.disk_usage(folder).free
        if target_fs(folder).lower() in ("vfat", "fat32", "fat", "msdos") and size >= 4 * 1024 ** 3:
            raise RuntimeError("Das Ziel ist FAT32 - dort passen keine Dateien ueber 4 GB. Ziel mit NTFS, exFAT oder ext4 nehmen.")
        if free < need:
            log(f"  WARNUNG: Im Ziel sind {human(free)} frei, die Quelle hat {human(need)}. Leere Bereiche belegen im "
                "Abbild keinen Platz - ist die Quelle aber voll, reicht es nicht (dann bricht es ab und ist fortsetzbar).")
        log(f"Erstelle Abbild: {src}  ->  {dst}" + ("   (Fortsetzung)" if resume else ""))
        log(f"  Mapdatei: {mapfile}   Noch zu lesen: {human(need)} von {human(size)}")
        zero = bytes(CHUNK)
        done = 0
        last_save = time.time()

        def marks(rest):
            m = [(a, e, "-") for a, e in getattr(img, "tried_ranges", [])]
            m += [(a, e, "/") for a, e in getattr(img, "skipped_ranges", [])]
            return m + [(a, e, "?") for a, e in rest]
        bad, skipped = [], []
        prog = {"phase": 1, "k": 0, "pos": todo[0][0] if todo else 0, "im2": None}

        def pending():
            """Map-Eintraege fuer den aktuellen Stand - eine Stelle fuer alle Ausstiege (fertig, Abbruch, Fehler):
            versucht-defekt '-', uebersprungen '/', noch nicht gelesen '?' (1. Durchgang) bzw. '/' (2. Durchgang)."""
            k, pos = prog["k"], prog["pos"]
            if prog["phase"] == 1:
                return marks(([(pos, todo[k][1])] + todo[k + 1:]) if k < len(todo) else [])
            rest = ([(pos, skipped[k][1])] + skipped[k + 1:]) if prog["phase"] == 2 and k < len(skipped) else skipped
            im2 = prog["im2"]
            return (bad + [(x, y, "-") for x, y in (getattr(im2, "tried_ranges", []) if im2 else [])]
                    + [(x, y, "/") for x, y in rest])
        with open(long_path(dst), "r+b" if resume else "wb") as fo:
            if not resume:
                fo.truncate(size)
            try:
                for k, (a, e) in enumerate(todo):
                    pos = a
                    prog["k"], prog["pos"] = k, pos
                    while pos < e:
                        n = min(CHUNK, e - pos)
                        d = img.read(pos, n)
                        for q in range(0, n, 65536):          # leere 64-KB-Stuecke belegen im Abbild keinen Platz
                            piece = d[q:q + 65536]
                            if piece.count(0) != len(piece):
                                fo.seek(pos + q)
                                fo.write(piece)
                        pos += n
                        done += n
                        prog["pos"] = pos
                        if time.time() - last_save > 30:
                            fo.flush()
                            _write_map(mapfile, size, pending(), pos)
                            last_save = time.time()
                        log.rate("abbild", f"Abbild, 1. Durchgang ({human(img.zeroed_bytes + img.skipped_bytes)} "
                                           "nicht lesbar/uebersprungen):", done, need)
                prog["k"] = len(todo)
                log.end_progress()
                skipped = sorted(getattr(img, "skipped_ranges", []))
                bad = [(a, e, "-") for a, e in getattr(img, "tried_ranges", [])]
                prog["phase"] = 3
                _write_map(mapfile, size, pending())
                if skipped and retry:
                    log(f"  2. Durchgang: {human(sum(e - a for a, e in skipped))} uebersprungene Stellen blockweise nachlesen ...")
                    im2 = Image(src)
                    im2.skip_max = 0
                    prog.update(phase=2, k=0, pos=skipped[0][0], im2=im2)
                    try:
                        tot2, d2 = sum(e - a for a, e in skipped), 0
                        for k, (a, e) in enumerate(skipped):
                            pos = a
                            prog["k"], prog["pos"] = k, pos
                            while pos < e:
                                n = min(65536, e - pos)
                                d = im2.read(pos, n)
                                if d != zero[:n]:
                                    fo.seek(pos)
                                    fo.write(d)
                                pos += n
                                d2 += n
                                prog["pos"] = pos
                                log.rate("abbild2", "Abbild, 2. Durchgang (Nachlesen):", d2, tot2)
                        bad += [(a, e, "-") for a, e in getattr(im2, "tried_ranges", [])]
                        skipped = []
                        prog.update(phase=3, im2=None)
                    finally:
                        im2.close()
                    log.end_progress()
                fo.flush()
                os.fsync(fo.fileno())
            except BaseException as ex:
                _write_map(mapfile, size, pending(), prog["pos"])
                if not isinstance(ex, OSError):
                    raise
                raise RuntimeError("Schreiben des Abbilds fehlgeschlagen: " + ("Ziel voll" if ex.errno == errno.ENOSPC
                                   else (ex.strerror or str(ex))) + ". Mit demselben Ziel erneut starten setzt fort.")
        _write_map(mapfile, size, bad + [(a, e, "/") for a, e in skipped])
        lost = sum(e - a for a, e, _ in bad) + sum(e - a for a, e in skipped)
        log("")
        log("=== Abbild fertig ===")
        log(f"  {human(size - lost)} von {human(size)} gelesen" + (f", {human(lost)} unlesbar (im Abbild Nullen)." if lost
                                                                    else " - vollstaendig, keine Lesefehler."))
        log(f"  Weiterarbeiten: als Quelle das Abbild waehlen ({dst})" + (f" und die Mapdatei {mapfile}" if lost else "")
            + ". Die Original-Platte kann jetzt abgeklemmt werden.")
        return {"size": size, "lost": lost, "dst": dst, "map": mapfile}
    finally:
        img.close()


def pick_partition(parts, number=None):
    """Eine Regel fuer alle Wege: Nummer (1..n) pruefen, sonst die groesste gueltige NTFS-Partition,
    sonst die erste mit rettbarem anderen Dateisystem, sonst die erste."""
    if number is not None:
        if not 1 <= number <= len(parts):
            raise RuntimeError(f"Partition {number} gibt es nicht (gefunden: 1 bis {len(parts)}). "
                               "Liste mit:  partitionen QUELLE [--gruendlich]")
        return parts[number - 1]
    good = [q for q in parts if not q.fs and "NTFS" in q.state and "kein NTFS" not in q.state
            and "veraltet" not in q.state]
    if good:
        return max(good, key=lambda q: q.size)
    return next((q for q in parts if other_rescuer(q.fs)), next((q for q in parts if not q.fs), parts[0]))


class ForeignVol:
    """FAT/exFAT/ext in derselben Form wie ein NTFS-Volume fuer Ergebnis, Dateiliste, Vorschau und Export."""

    def __init__(self, img, part, log):
        self.part, self.fs, self.img = part, part.fs, img
        self.entries, self.diag, self.crosslinked = {}, None, set()
        self.findings = []
        lines, steps = other_check(img, part)
        self.n_steps = len(steps)
        self.step_texts = [d for _, d, _, _ in steps]
        for line in lines:
            lvl = "FEHLER" if line.startswith("FEHLER") else ("WARNUNG" if line.startswith("WARNUNG") else "INFO")
            txt = line.split(": ", 1)[1] if lvl != "INFO" and ": " in line else line
            self.findings.append(Finding(lvl, "FS_" + lvl, txt, "reparierbar" if steps and lvl != "INFO" else None))
        log(f"=== Pruefung {self.fs} ===")
        for line in lines:
            log("  " + line)
        self._rows = {}
        rows = self.rows(True, log)
        fl = [r for r in rows if not r[0].endswith("/")]
        self.label = getattr(self, "_label", "")
        self.stats = {"files": sum(not r[2] for r in fl), "dirs": sum(r[0].endswith("/") and not r[2] for r in rows),
                      "deleted": sum(r[2] for r in fl), "bytes": sum(r[1] for r in fl if not r[2])}
        log(f"  {self.stats['files']} Dateien ({human(self.stats['bytes'])}) in {self.stats['dirs']} Ordnern, "
            f"{self.stats['deleted']} geloeschte gefunden.")

    def rows(self, deleted, log=None):
        # einmal MIT geloeschten einlesen (waehrend der Analyse); ohne = dieselbe Liste gefiltert
        if True not in self._rows:
            log = log or Log(quiet=True)
            rows = other_rescuer(self.fs)(self.img, self.part, log, None, True, listing=True)
            self._rows[True] = self._check_heads(rows, log)
        return self._rows[True] if deleted else [r for r in self._rows[True] if not r[2]]

    def _check_heads(self, rows, log):
        """Wie bei NTFS: bei geloeschten Dateien mit (teilweise) freiem Bereich den ersten Cluster/Block ueber
        den reader der Zeile lesen - nur Nullen / passt nicht zur Endung / plausibel. Laeuft waehrend der Analyse
        (Quelle offen, Hintergrund-Job), begrenzt, nach Lage sortiert, abbrechbar."""
        out, todo = list(rows), []
        for i, row in enumerate(out):
            r, size, d, note, mt, reader, state, pos = row
            if r.endswith("/") or not d:
                continue
            if state == "intakt" and not note:
                note = TXT_FREE + " (nicht gelesen)"
                out[i] = (r, size, d, note, mt, reader, state, pos)
            if state in ("intakt", "teilweise") and reader and size > 0 and pos:
                todo.append((pos[0], i))
        todo.sort()
        for k, (_, i) in enumerate(todo):
            if k % 500 == 0:
                log.progress(f"Geloeschte Dateien pruefen (Anfang lesen): {k} / {len(todo)}")
            log.check()
            if k >= HEAD_CHECK_MAX:
                break
            r, size, d, note, mt, reader, state, pos = out[i]
            n = min(pos[1], size)
            head = reader(self.img, n)
            if self.img.bad and self.img.bad_bytes(pos[0], n):
                continue
            if note == TXT_FREE + " (nicht gelesen)":
                note = TXT_FREE
            state, note = head_result(state, note, head_verdict(head, r))
            out[i] = (r, size, d, note, mt, reader, state, pos)
        return out

    def items(self, deleted):
        out = []
        for r, size, d, note, mt, reader, state, _ in self.rows(deleted):
            isdir = r.endswith("/")
            if isdir:
                state = ""
            elif state == "leer" and not note:
                note = "Datei war leer (0 Byte) - es gibt keinen Inhalt zu retten"
            out.append({"rel": r.rstrip("/").replace("/", os.sep), "isdir": isdir, "size": size, "mtime": mt,
                        "note": note, "deleted": d, "rec": None, "reader": reader, "state": state})
        return out


def rescue_all(img, parts, log, ziel, deep, deleted, ads=False, system=False, winsafe=True, only=None):
    """Jede gefundene Partition (auch verlorene) in einen eigenen Unterordner retten."""
    done = []
    for i, q in enumerate(parts):
        if other_rescuer(q.fs):
            sub_ = os.path.join(ziel, f"Partition_{i + 1}_ab_Byte_{q.off}")
            log(f"\n== Partition {i + 1}: {q}\n   Ziel: {sub_}")
            try:
                other_rescuer(q.fs)(img, q, log, sub_, deleted, winsafe, only)
                done.append(i + 1)
            except (Cancelled, DiskFull):
                raise
            except (RuntimeError, OSError) as ex:
                log(f"   Partition {i + 1} nicht rettbar: {ex}")
            continue
        if q.fs:
            log(f"\n== Partition {i + 1}: {q} -> Dateisystem {q.fs}, mit diesem Tool nicht lesbar "
                "(BitLocker: erst mit dem Schluessel entsperren; ReFS/andere: photorec oder DMDE).")
            continue
        if q.sysname and q.size < 64 << 20:
            log(f"\n== Partition {i + 1}: {q} -> Systempartition ohne Benutzerdaten, uebersprungen.")
            continue
        if "veraltet" in q.state:
            log(f"\n== Partition {i + 1}: {q} -> alter Rest innerhalb einer anderen, lesbaren Partition - "
                f"uebersprungen (gezielt retten mit: retten QUELLE ZIEL --partition {i + 1} --tief).")
            continue
        sub_ = os.path.join(ziel, f"Partition_{i + 1}_ab_Byte_{q.off}")
        log(f"\n== Partition {i + 1}: {q}\n   Ziel: {sub_}")
        try:
            do_extract(img, q, log, sub_, deep or "kein NTFS" in q.state, deleted, ads, system, winsafe, only=only)
            done.append(i + 1)
        except Cancelled:
            raise
        except (RuntimeError, OSError) as ex:
            log(f"   Partition {i + 1} nicht rettbar: {ex}")
    log(f"\nFertig. Gerettet aus Partition(en): {', '.join(map(str, done)) or 'keiner'}")
    return done


def rohscan(img, log, out=None):
    """Liest JEDES Byte der Quelle (nur lesend) und listet jede gefundene Struktur mit Position auf."""
    CH = 8 << 20
    SIGS = [(3, b"NTFS    ", "NTFS-Bootsektor"), (3, b"EXFAT   ", "exFAT-Bootsektor"),
            (3, b"-FVE-FS-", "BitLocker-Bootsektor"), (0x52, b"FAT32   ", "FAT32-Bootsektor"),
            (0x36, b"FAT16   ", "FAT16-Bootsektor"), (0x36, b"FAT12   ", "FAT12-Bootsektor"),
            (0, b"EFI PART", "GPT-Kopf"), (0, b"PRIVHEAD", "LDM (dynamischer Datentraeger)"),
            (3, b"ReFS\0\0\0\0", "ReFS-Bootsektor"), (0, b"RSTR", "NTFS-$LogFile")]
    hits = []
    runs = []              # zusammenhaengende MFT-Bereiche: [start, ende, erste_nr, anzahl]
    used = {}              # GB -> Anzahl MFT-Eintraege
    baad = {}              # GB -> Anzahl von Windows als kaputt markierter MFT-Eintraege ("BAAD")
    pos = 0
    t0 = time.time()
    while pos < img.size:
        try:
            log.check()
        except Cancelled:
            log("  abgebrochen - Ergebnis bis hierhin:")
            break
        n = min(CH, img.size - pos)
        b = img.read(pos, n)
        for rel, sig, name in SIGS:
            i = b.find(sig)
            while i >= 0:
                o = i - rel
                if o >= 0 and o % 512 == 0 and (rel == 0 or b[o + 510:o + 512] == b"\x55\xaa" or name.startswith("ReFS")) \
                        and (not name.startswith("FAT") or _fat_boot_ok(b[o:o + 512])):
                    hits.append((pos + o, name, b[o:o + 512]))
                i = b.find(sig, i + 1)
        i = b.find(b"BAAD")
        while i >= 0:
            if i % 512 == 0 and b[i + 4:i + 6] in (b"\x30\x00", b"\x2a\x00"):
                baad[(pos + i) >> 30] = baad.get((pos + i) >> 30, 0) + 1
            i = b.find(b"BAAD", i + 1)
        i = b.find(b"FILE")
        while i >= 0:
            if i % 512 == 0 and i + 48 <= len(b) and b[i + 4:i + 6] in (b"\x30\x00", b"\x2a\x00"):
                a = pos + i
                nr = u32(b, i + 0x2C) if b[i + 4] == 0x30 else None
                used[a >> 30] = used.get(a >> 30, 0) + 1
                r = runs[-1] if runs else None
                if r and a - r[1] <= 64 * 1024:
                    r[1] = a; r[3] += 1
                else:
                    runs.append([a, a, nr, 1])
            i = b.find(b"FILE", i + 1)
        if b[510:512] == b"\x55\xaa" and pos == 0:
            hits.append((0, "MBR/Partitionstabelle", b[:512]))
        pos += n
        try:
            log.rate("roh", f"Rohanalyse ({len(hits)} Strukturen, {sum(used.values())} MFT-Eintraege):", pos, img.size)
        except Cancelled:
            log("  abgebrochen - Ergebnis bis hierhin:")
            break
    log("")
    L = []
    L.append(f"ROHANALYSE von {img.path}  ({img.size} Byte = {img.size / 1e9:.1f} GB)")
    L.append("=" * 70)
    L.append("A) Gefundene Strukturen (Byte-Position / Sektor 512 / Sektor 4096):")
    hits.sort(key=lambda h: h[0])
    for off, name, raw in hits:
        d = ""
        if name == "NTFS-Bootsektor":
            bt = parse_boot(raw)
            if bt:
                sz = bt["total_sectors"] * bt["bps"]
                d = ((f"  Groesse {sz / 1e9:.2f} GB, Cluster {bt['bps'] * bt['spc']} B, MFT-LCN {bt['mft_lcn']}"
                     f" -> MFT bei Byte {off + bt['mft_lcn'] * bt['bps'] * bt['spc']}")
                     + (f"; falls BACKUP: Partition begann bei Byte {off - sz}" if off - sz >= 0 else ""))
        elif name == "MBR/Partitionstabelle":
            for k in range(4):
                e = raw[446 + 16 * k:462 + 16 * k]
                if e[4]:
                    d += f"\n        Eintrag {k + 1}: Typ 0x{e[4]:02X}, Start {u32(e, 8)}, Anzahl {u32(e, 12)}"
        elif name == "GPT-Kopf":
            d = f"  eigene LBA {u64(raw, 0x18)}, Eintraege ab LBA {u64(raw, 0x48)}"
        L.append(f"  {off:>16}  {off // 512:>12}  {off / 4096:>14.1f}  {name}{d}")
    L.append("")
    L.append("B) Zusammenhaengende MFT-Bereiche (ab 16 Eintraegen):")
    for st, en, nr, cnt in runs:
        if cnt < 16:
            continue
        hint = ""
        if nr is not None:
            # Position von MFT-Eintrag 0 schaetzen (1024 Byte je Eintrag) - nur Hinweis
            hint = f", erster Eintrag Nr. {nr} -> MFT-Anfang ca. Byte {st - nr * 1024}"
        L.append(f"  Byte {st:>15} bis {en + 1024:>15}  ({(en - st) / 1e6:9.1f} MB, {cnt} Eintraege{hint})")
    L.append("")
    L.append("C) MFT-Eintraege je GB der Platte (wo liegen Dateiverwaltungsdaten?):")
    for g in sorted(used):
        L.append(f"  GB {g:>5}: {used[g]:>9}  " + "#" * min(60, used[g] // 2000 + 1))
    if baad:
        L.append("")
        L.append("D) Von Windows als beschaedigt markierte MFT-Eintraege ('BAAD') je GB:")
        for g in sorted(baad):
            L.append(f"  GB {g:>5}: {baad[g]:>9}")
    L.append("")
    L.append("Hinweis: Positionen sind exakt gemessen. 'MFT-Anfang ca.' ist eine Rechnung und nur ein Hinweis.")
    txt = "\n".join(L)
    for line in L:
        log(line)
    if out:
        try:
            with open(out, "w", encoding="utf-8") as f:
                f.write(txt + "\n")
            log(f"Gespeichert: {out}")
        except OSError as ex:
            log(f"Konnte {out} nicht speichern: {ex}")
    return hits, runs, used


def main():
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(errors="replace")
        except (AttributeError, ValueError):
            pass
    args = sys.argv[1:]
    if args in ([], ["--gui"]):
        if gui_possible():
            try:
                return run_gui()
            except Exception as ex:
                if args:
                    print(f"GUI nicht startbar: {ex}")
                    return
                print(f"(GUI nicht startbar: {ex} - starte Terminal-Menue)")
        elif args:
            print("GUI nicht verfuegbar: Tkinter fehlt (Linux: sudo apt install python3-tk) "
                  "oder kein Bildschirm.")
            return
        return interactive()
    if args == ["--terminal"]:
        return interactive()
    ap = argparse.ArgumentParser(description="NTFS-Analyse, Dateirettung und Reparatur (Reparatur nur auf Kopien).")
    sub = ap.add_subparsers(dest="cmd", required=True)
    su = sub.add_parser("rueckgaengig", help="Reparatur mit der Rueckgaengig-Datei zuruecksetzen")
    su.add_argument("ziel")
    su.add_argument("undodatei")
    su.add_argument("--erzwingen", action="store_true")
    su.add_argument("--festplatte", action="store_true")
    sx = sub.add_parser("raid", help="RAID-Mitglieder untersuchen und die passende Quell-Angabe ausgeben")
    sx.add_argument("mitglieder", nargs="+", help="Platten/Images des Verbunds")
    sx.add_argument("--raten", action="store_true", help="Aufbau ohne RAID-Kopf durch Probieren bestimmen (RAID 0/5)")
    si = sub.add_parser("abbild", help="Image der Quelle erstellen (eingebaut, mit Mapdatei, fortsetzbar)")
    si.add_argument("quelle"); si.add_argument("ziel", help="Image-Datei auf einer ANDEREN Platte")
    si.add_argument("--map", help="Mapdatei (Standard: ZIEL.map)")
    si.add_argument("--ohne-nachlesen", dest="ohne", action="store_true", help="uebersprungene Stellen nicht nachlesen")
    sm = sub.add_parser("smart", help="Art des Datentraegers und SMART-Zustand anzeigen")
    sm.add_argument("quelle")
    sc = sub.add_parser("rohdateien", help="Dateien ohne Dateisystem an ihrem Inhalt finden (ohne Namen)")
    sc.add_argument("quelle"); sc.add_argument("ziel"); sc.add_argument("--map")
    sc.add_argument("--partition", type=int, help="nur in dieser Partition suchen")
    sc.add_argument("--nur-frei", dest="nur_frei", action="store_true",
                    help="nur im freien Bereich einer NTFS-Partition suchen (findet Geloeschtes, keine Doppelten)")
    sc.add_argument("--typen", help="z. B. jpg,pdf,docx,mp4 (Standard: alle)")
    sr = sub.add_parser("rohanalyse", help="jedes Byte lesen und ALLE Strukturen mit Position auflisten")
    sr.add_argument("quelle"); sr.add_argument("--map"); sr.add_argument("--bericht", help="Textdatei fuer das Ergebnis")
    for name in ("analyse", "retten", "reparieren", "partitionen", "testdisk", "liste", "diagnose"):
        s = sub.add_parser(name)
        if name == "retten":
            s.add_argument("--alle-partitionen", dest="allep", action="store_true",
                           help="JEDE gefundene Partition (auch verlorene) retten, jede in einen eigenen Unterordner")
        if True:
            s.add_argument("--gruendlich", action="store_true",
                           help="alles ausserhalb zweifelsfrei intakter Partitionen nach verlorenen Partitionen absuchen")
            s.add_argument("--jeden-sektor", dest="jeden_sektor", action="store_true",
                           help="wie --gruendlich, liest aber wirklich jeden Sektor (auch in intakten Partitionen)")
            s.add_argument("--alles-lesen", dest="alles_lesen", action="store_true",
                           help="hinter Serien von Lesefehlern nichts ueberspringen (langsam, belastet defekte Platten)")
        s.add_argument("quelle", help="Image-Datei (oder Geraet; nicht bei 'reparieren')")
        s.add_argument("--map", help="ddrescue-Mapdatei")
        s.add_argument("--partition", type=int, help="Nummer der Partition (1, 2, ...)")
        s.add_argument("--tief", action="store_true", help="Tiefensuche nach MFT-Eintraegen")
        if name == "retten":
            s.add_argument("ziel", help="Zielordner")
            s.add_argument("--geloescht", action="store_true", help="geloeschte Dateien mitretten")
            s.add_argument("--ads", action="store_true", help="alternative Datenstroeme mitnehmen")
            s.add_argument("--system", action="store_true", help="NTFS-Systemdateien mitnehmen")
            s.add_argument("--linux-namen", action="store_true", help="Namen nicht Windows-tauglich machen")
            s.add_argument("--nur", action="append", help="nur diesen Pfad (Datei/Ordner) retten, mehrfach moeglich")
        if name == "liste":
            s.add_argument("--geloescht", action="store_true", help="geloeschte Dateien mit anzeigen")
        if name == "reparieren":
            s.add_argument("--kopie", help="Arbeitskopie hierhin anlegen und diese reparieren")
            s.add_argument("--direkt", "--ist-kopie", dest="ist_kopie", action="store_true", help="direkt im angegebenen Image reparieren")
            s.add_argument("--alle", action="store_true", help="auch optionale Schritte ausfuehren")
            s.add_argument("--ja", action="store_true", help="ohne Rueckfrage")
            s.add_argument("--festplatte", action="store_true", help="direktes Schreiben auf eine Festplatte erlauben")
            s.add_argument("--sicherung", help="wohin die Rueckgaengig-Datei gespeichert wird (Datei oder Ordner)")
    a = ap.parse_args()
    log = Log()
    try:
        if a.cmd == "rueckgaengig":
            do_undo(a.ziel, a.undodatei, log, force=a.erzwingen, allow_device=a.festplatte)
            return
        if a.cmd == "reparieren":
            if not a.kopie and not a.ist_kopie:
                raise RuntimeError("Bitte --direkt (im Image reparieren) oder --kopie PFAD angeben.")
            choice = (lambda steps: [k for k, _, _ in steps]) if a.alle else None
            conf = (lambda t, d: True) if a.ja else (
                lambda t, d: ask(f"In {t} schreiben? REPARIEREN eintippen") == "REPARIEREN")
            do_repair(a.quelle, a.map, (a.partition - 1) if a.partition else None, log,
                      a.kopie, a.tief, choice, conf, allow_device=a.festplatte, undo_path=a.sicherung,
                      thorough=a.gruendlich)
            return
        if a.cmd == "raid":
            raid_info(a.mitglieder, log, guess=a.raten)
            return
        if a.cmd == "abbild":
            image_copy(a.quelle, a.ziel, a.map, log, retry=not a.ohne)
            return
        if a.cmd == "smart":
            im = Image(a.quelle)
            media_report(im, log)
            if not im.is_device:
                log("  Das ist eine Image-Datei - SMART gibt es nur fuer Laufwerke.")
            return
        img = Image(a.quelle, a.map)
        if a.cmd == "rohdateien":
            ranges = None
            if a.partition or a.nur_frei:
                part = pick_partition(find_all_partitions(img, log), a.partition)
                ranges = [(part.off, part.off + part.size)]
                if a.nur_frei:
                    if part.fs or "kein NTFS" in part.state:
                        raise RuntimeError("--nur-frei geht nur bei einer NTFS-Partition.")
                    ranges = free_ranges(open_volume(img, part, Log(quiet=True), False))
            else:
                media_report(img, log)
            carve(img, log, a.ziel, ranges, [t.strip().lower() for t in a.typen.split(",")] if a.typen else None)
            return
        if getattr(a, "alles_lesen", False):
            img.skip_max = 0
        if a.cmd == "rohanalyse":
            rohscan(img, log, out=a.bericht or "rohanalyse.txt")
            return
        full = getattr(a, "jeden_sektor", False)
        parts = find_all_partitions(img, log, thorough=full or getattr(a, "gruendlich", False)
                                    or getattr(a, "allep", False), full=full)
        if not parts:
            p = Partition(0, img.size, "ganzes Image")
            p.state = "Tiefensuche"
            parts = [p]
            a.tief = True
        if a.cmd == "partitionen":
            for i, p in enumerate(parts):
                print(f"  {i + 1}) {p}")
            return
        if a.cmd == "retten" and a.allep:
            rescue_all(img, parts, log, a.ziel, a.tief, a.geloescht, a.ads, a.system, not a.linux_namen, a.nur)
            return
        part = pick_partition(parts, a.partition)
        resc = other_rescuer(part.fs)
        if resc and a.cmd != "reparieren":
            if a.cmd == "retten":
                resc(img, part, log, a.ziel, a.geloescht, not a.linux_namen, a.nur)
            elif a.cmd == "liste":
                for r, size, d, note, *_ in sorted(resc(img, part, log, None, a.geloescht, listing=True),
                                                   key=lambda x: x[0]):
                    print(f"{'<Ordner>' if r.endswith('/') else human(size):>12}  {r}"
                          f"{' [geloescht]' if d else ''}{'  (' + note + ')' if note else ''}")
            else:
                rows = resc(img, part, log, None, True, listing=True)
                fl = [r for r in rows if not r[0].endswith("/")]
                log(f"  Dateien: {sum(not r[2] for r in fl)}  ·  geloescht: {sum(r[2] for r in fl)}  ·  "
                    f"Ordner: {len(rows) - len(fl)}  ·  Summe: {human(sum(r[1] for r in fl if not r[2]))}")
                for line in other_check(img, part)[0]:
                    log("  " + line)
                log("  Retten: 'retten QUELLE ZIEL [--geloescht]'  ·  Reparieren: 'reparieren QUELLE --direkt'.")
            return
        deep = a.tief or "kein NTFS" in part.state
        if a.cmd in ("analyse", "testdisk"):
            do_analyse(img, part, log, deep)
        elif a.cmd == "diagnose":
            vol = open_volume(img, part, Log(quiet=True), deep)
            diagnose(vol, log)
        elif a.cmd == "liste":
            vol = open_volume(img, part, Log(quiet=True), deep)
            ex = Extractor(vol, ".", log, deleted=a.geloescht)
            items = ex.listing()
            for it in sorted(items, key=lambda x: x["rel"].lower()):
                kind = "<Ordner>" if it["isdir"] else human(it["size"])
                mark = " [geloescht]" if it["deleted"] else ""
                note = f"  ({it['note']})" if it["note"] else ""
                print(f"{kind:>12}  {it['rel']}{mark}{note}")
            print(f"\n{sum(not i['isdir'] for i in items)} Dateien, {sum(i['isdir'] for i in items)} Ordner. "
                  "Retten einzelner Pfade: retten QUELLE ZIEL --nur 'Pfad'")
        else:
            do_extract(img, part, log, a.ziel, deep, a.geloescht, a.ads, a.system, not a.linux_namen, only=a.nur)
    except RuntimeError as ex:
        print(f"FEHLER: {ex}", file=sys.stderr)
        sys.exit(1)
    except KeyboardInterrupt:
        print("\nAbgebrochen.", file=sys.stderr)
        sys.exit(130)


if __name__ == "__main__":
    main()
