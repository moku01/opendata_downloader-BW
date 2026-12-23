# OpenData Downloader BW

QGIS plugin to download open geodata for Baden-Wuerttemberg and Germany for an area of interest
(LGL, LUBW, FVA, BKG, BfN, BfG, DWD, iNaturalist). The user interface is in German.

- Requirements: QGIS 3.44 or 4.x, internet connection. No additional Python packages needed.
- Install: QGIS > Plugins > Manage and Install Plugins > search "OpenData Downloader BW".
- License: GPL-2.0-or-later (see LICENSE). Downloaded data is subject to each provider's terms.

## Kurzanleitung (Deutsch)

1. Menü "Erweiterungen" > "OpenData Downloader BW" oder das Symbol in der Werkzeugleiste anklicken.
2. Im Reiter "Basis" Untersuchungsgebiet, Produkte und Ausgabeordner wählen.
3. Optional im Reiter "Erweitert" weitere Einstellungen setzen (KM-Kacheln, ALKIS, WMS, iNaturalist).
4. "Ausführen" anklicken. Der Download läuft im Hintergrund.

Der Algorithmus steht auch im Verarbeitungs-Werkzeugkasten unter "OpenData Downloader BW".

## Kachelsuche

- INSPIRE-Kennungen mit den Präfixen 1kmE, 5kmE, 10kmE und 20kmE werden in EPSG:3035 dekodiert und der passenden UTM32-Rasterebene zugeordnet.
- Direkte LGL-UTM32-Kennungen (vollständig oder verkürzt, z. B. 3249-535) werden in den verfügbaren Rasterebenen gesucht.
