# NTFS-Rettung

> [!CAUTION]
> ## 🛑 SO GUT WIE UNGETESTET – NUTZUNG AUF EIGENE GEFAHR
>
> Das Programm wurde nur stichprobenartig an wenigen kleinen, künstlichen Testimages
> ausprobiert, kaum an echten Datenträgern. Es kann Fehler enthalten, die zu
> **Datenverlust** führen. **Reparaturen schreiben auf den Datenträger** und können Daten
> unwiederbringlich zerstören. Arbeite nur mit einem Image und lege vorher eine Sicherung an.
> Der Code wurde großteils mit KI-Unterstützung erstellt.
> Siehe [HAFTUNGSAUSSCHLUSS.md](HAFTUNGSAUSSCHLUSS.md).

Analyse, Dateirettung und Reparatur für **NTFS, FAT12/16/32, exFAT und ext2/3/4**.
Läuft unter Linux (auch Live-Systeme) und Windows, mit grafischer Oberfläche oder als
Kommandozeile.

## Analyse und Retten sind keine Reparatur

- **Analyse** und **Retten** lesen nur. Am Datenträger wird nichts verändert, gerettete
  Dateien landen auf einem anderen Ziel.
- **Reparieren** schreibt direkt auf den Datenträger und kann Daten unwiederbringlich
  zerstören, auch trotz Rückgängig-Datei, etwa bei defekter Hardware.
- Reihenfolge: zuerst ein Image ziehen, dann Dateien retten, erst danach (wenn überhaupt)
  reparieren, und zwar am Image, nicht am Original.

## Funktionen

- **Analyse**: findet Partitionen (auch verlorene) und Fehler im Dateisystem; liest nur.
- **Retten**: kopiert Dateien mit Namen und Ordnerstruktur, auch gelöschte; liest nur.
- **Reparieren**: behebt Fehler nur nach ausdrücklicher Bestätigung, mit Rückgängig-Datei.
- **Abbild**: Image der Quelle erstellen, mit Mapdatei, fortsetzbar.
- **RAID (KOMPLETT UNGETESTET)** als Quelle (Linux-md 0/1/4/5/6/10/linear, automatisch, geraten oder von Hand).
- **Rohdateisuche** ohne Dateisystem, TestDisk-artige Übersicht, Datenträger-Art und SMART.

## Voraussetzungen

- Python 3 (nur die Standardbibliothek)
- Optional: [Pillow](https://python-pillow.org) für die Bildvorschau

## Start

```sh
python3 ntfsrettung.py            # Oberfläche
python3 ntfsrettung.py --help     # Kommandozeile
```

Für den Zugriff auf echte Datenträger sind Administrator- bzw. root-Rechte nötig.
Image-Dateien gehen ohne.

## Lizenz

[MIT](LICENSE) – deutsche Übersetzung: [LIZENZ-DE.md](LIZENZ-DE.md)
