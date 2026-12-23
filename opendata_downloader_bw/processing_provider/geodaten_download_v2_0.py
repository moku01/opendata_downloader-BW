# -*- coding: utf-8 -*-

"""
LGL / LUBW / FVA / BKG / BfN / BfG / DWD / iNaturalist Geodaten Downloader
==============================

QGIS Processing Algorithm

Quellen
- LGL Open GeoData (opengeodata.lgl-bw.de): Kachel- und Landesdownloads
- LGL Geodatendienste (owsproxy.lgl-bw.de): WFS / WMS
- LUBW Umweltinformationssystem (rips-gdi.lubw.baden-wuerttemberg.de):
  WFS / WMS

Auswahl über globale Suche, Filter und Mehrfachauswahl:
1. Globale Suche mit Autovervollständigung und Synonymen
2. Dienstart, Anbieter und Themengruppe als optionale Filter
3. Mehrfachauswahl beliebig vieler Produkte / Dienste
4. Sequenzieller Sammeldownload mit Fortschritt und Fehlerfortsetzung

Grundsatz: Wo ein Thema als WFS angeboten wird, ist nur der WFS
aufgenommen; WMS nur für Themen ohne WFS (Karten, Luftbilder,
Schummerungen, Klima-/Energiekarten der LUBW).

Verarbeitung
- Download-Kacheln (Raster): Kacheln ermitteln, laden (vorhandene ZIPs
  werden wiederverwendet), entpacken, berührende Kacheln zu EINEM
  GeoTIFF zusammenführen, auf Rechteck/Polygon zuschneiden.
- Download-Kacheln (3D-Gebäude): CityGML entpacken, zusätzlich als
  GeoPackage (Versuch).
- Landesweite Dateien (Shape u. a.): laden, auf Gebiet zuschneiden,
  GeoPackage.
- ALKIS je Gemarkung (NAS oder Shape) -> GeoPackage.
- WFS: alle (oder gefilterte) Objektarten im Gebiet -> GeoPackage.
- WMS: Kartenbild des Gebiets als GeoTIFF und/oder Live-Layer.

CRS: EPSG:25832

Datenquellen: LGL, www.lgl-bw.de (dl-de/by-2-0);
LUBW, www.lubw.baden-wuerttemberg.de (Nutzungsbedingungen UIS)
"""

import os
import re
import math
import json
import time
import shutil
import inspect
import zipfile
import xml.etree.ElementTree as ET
from xml.sax.saxutils import escape as xml_escape

import requests
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry
from urllib.parse import quote, unquote


def _inat_debug_log(message):
    """Schreibt iNaturalist-Diagnose dauerhaft, auch bei hartem QGIS-Absturz."""
    try:
        log_dir = os.environ.get("TEMP") or os.path.expanduser("~")
        log_path = os.path.join(log_dir, "geodaten_downloader_inaturalist_debug.log")
        with open(log_path, "a", encoding="utf-8") as log_file:
            log_file.write(f"{time.strftime('%Y-%m-%d %H:%M:%S')} | {message}\n")
            log_file.flush()
            os.fsync(log_file.fileno())
    except Exception:
        pass

from osgeo import gdal, ogr
from qgis.PyQt.QtGui import QColor, QStandardItemModel, QStandardItem

from qgis.core import (
    Qgis,
    QgsProcessing,
    QgsProcessingAlgorithm,
    QgsProcessingContext,
    QgsCoordinateTransformContext,
    QgsProcessingParameterVectorLayer,
    QgsProcessingParameterFile,
    QgsProcessingParameterEnum,
    QgsProcessingParameterBoolean,
    QgsProcessingParameterString,
    QgsProcessingParameterDateTime,
    QgsProcessingParameterNumber,
    QgsProcessingOutputString,
    QgsProcessingException,
    QgsCoordinateReferenceSystem,
    QgsCoordinateTransform,
    QgsGeometry,
    QgsRectangle,
    QgsWkbTypes,
    QgsRasterLayer,
    QgsVectorLayer,
    QgsCategorizedSymbolRenderer,
    QgsRendererCategory,
    QgsFillSymbol,
    QgsLineSymbol,
    QgsMarkerSymbol,
    QgsSimpleMarkerSymbolLayer,
    QgsSvgMarkerSymbolLayer,
    QgsSingleSymbolRenderer
)

# Gefilterte Dropdowns (nur im normalen Werkzeugdialog). Fehlt das
# Modul (z. B. qgis_process), gibt es normale Dropdowns.
try:
    from qgis.PyQt.QtCore import Qt, QModelIndex, QSortFilterProxyModel, QSettings, QTimer
    from qgis.PyQt.QtWidgets import (
        QComboBox, QCompleter, QListWidget, QListWidgetItem, QLabel,
        QWidget, QVBoxLayout, QHBoxLayout, QCheckBox, QPushButton, QFileDialog
    )
    from processing.gui.wrappers import WidgetWrapper, DIALOG_STANDARD
    HAS_WRAPPER = True
except Exception:  # pragma: no cover
    HAS_WRAPPER = False


# Laufsteuerungsfenster (unabhängig von den optionalen Processing-Wrappern)
try:
    import threading
    from qgis.PyQt.QtCore import QObject, pyqtSignal, pyqtSlot, Qt
    from qgis.PyQt.QtWidgets import (
        QApplication, QDialog, QVBoxLayout, QHBoxLayout, QLabel, QPushButton,
        QTableWidget, QTableWidgetItem, QHeaderView, QAbstractItemView
    )
    HAS_QT_CONTROL = True
except Exception:  # pragma: no cover - z. B. qgis_process ohne GUI
    HAS_QT_CONTROL = False



# ============================================================
# KATALOG
# ============================================================

OPENGEODATA = "https://opengeodata.lgl-bw.de/data"
LGL_WFS = "https://owsproxy.lgl-bw.de/owsproxy/wfs/{}"
LGL_WMS = "https://owsproxy.lgl-bw.de/owsproxy/ows/{}"
LUBW_WFS = (
    "https://rips-gdi.lubw.baden-wuerttemberg.de/arcgis/services/wfs/"
    "{}/MapServer/WFSServer"
)
LUBW_WMS = (
    "https://rips-gdi.lubw.baden-wuerttemberg.de/arcgis/services/wms/"
    "{}/MapServer/WMSServer"
)

# Erster Filter: Dienstart. Reihenfolge = Reihenfolge im Dropdown.
SERVICES = [
    ("wfs", "WFS / ArcGIS REST – Vektordaten (GeoPackage)"),
    ("wms", "WMS – Kartendienst (GeoTIFF / Live-Layer)"),
    ("download", "Download – LGL Open GeoData (Kacheln/Dateien)"),
]

SOURCES = ["LGL", "LUBW", "FVA", "LGRB", "BKG", "BfN", "BfG", "DWD", "iNaturalist"]

# Themengruppen (Reihenfolge = Reihenfolge im Dropdown)
G_HOEHE = "Höhenmodelle & Geländedarstellung"
G_LUFT = "Luftbilder & Satellitenbilder"
G_KARTE = "Topographische & historische Karten"
G_ALKIS = "Liegenschaftskataster, Gebäude & Adressen"
G_DLM = "Landschaftsmodell, Landnutzung & Verkehr"
G_VERW = "Verwaltungs- & Katastergrenzen"
G_RASTER = "Blattschnitte, Kachelraster & Festpunkte"
G_NATUR = "Naturschutz & Schutzgebiete"
G_WASSER = "Wasser & Gewässer"
G_LANDSCH = "Naturräume, Saatgut & Gehölze"
G_KLIMA = "Klima, Luft & Lärm"
G_ENERGIE = "Energie"
G_SONST = "Abfall & Sonstiges"
G_WALD = "Wald, Forst & Wildtierökologie"
G_LAND = "Landbedeckung & Landnutzung (überregional)"
G_GEO = "Geologie, Rohstoffe & Böden"

GROUPS = [
    G_HOEHE, G_LUFT, G_KARTE, G_ALKIS, G_DLM, G_VERW, G_RASTER,
    G_NATUR, G_WASSER, G_LANDSCH, G_KLIMA, G_ENERGIE, G_SONST,
    G_WALD, G_LAND, G_GEO
]


def _key(text):
    text = (text.replace("ä", "ae").replace("ö", "oe").replace("ü", "ue")
            .replace("Ä", "Ae").replace("Ö", "Oe").replace("Ü", "Ue")
            .replace("ß", "ss"))
    return re.sub(r"[^A-Za-z0-9]+", "_", text).strip("_")


def _label(service, source, name):
    return f"[{service.upper()}] {source} – {name}"


def _tiles(group, name, key, url, res, kind, grid=2, split=False):
    """Kachelprodukt; url mit Platzhaltern {x} und {y} (km-Kennung)."""
    return {
        "service": "download", "source": "LGL", "group": group,
        "label": _label("download", "LGL", name), "name": name,
        "key": key, "mode": "tiles", "url": url, "res": res,
        "kind": kind, "grid": grid, "split": split
    }


def _state(group, name, key, url, kind="vector"):
    """Landesweite Datei (wird auf das Gebiet zugeschnitten)."""
    return {
        "service": "download", "source": "LGL", "group": group,
        "label": _label("download", "LGL", name), "name": name,
        "key": key, "mode": "state", "url": url, "kind": kind
    }


def _wfs(source, group, name, service_name, url=None):
    template = LGL_WFS if source == "LGL" else LUBW_WFS
    return {
        "service": "wfs", "source": source, "group": group,
        "label": _label("wfs", source, name), "name": name,
        "key": f"{source}_{_key(name)}",
        "url": url or template.format(quote(service_name, safe="_-"))
    }


def _wms(source, group, name, service_name, res, layers=None):
    template = LGL_WMS if source == "LGL" else LUBW_WMS
    return {
        "service": "wms", "source": source, "group": group,
        "label": _label("wms", source, name), "name": name,
        "key": f"{source}_{_key(name)}",
        "url": template.format(quote(service_name, safe="_-")),
        "res": res, "layers": layers
    }


def build_catalog():

    c = []

    # ---------------- LGL Download (Open GeoData) ----------------

    t = OPENGEODATA
    c += [
        _tiles(G_HOEHE, "DGM025 – Geländemodell 0,25 m", "DGM025",
               t + "/dgm025/dgm025_32_{x}_{y}_2_bw.zip", 0.25, "dem"),
        _tiles(G_HOEHE, "DGM1 – Geländemodell 1 m", "DGM1",
               t + "/dgm/dgm1_32_{x}_{y}_2_bw.zip", 1.0, "dem"),
        _tiles(G_HOEHE, "DOM1 – Oberflächenmodell 1 m (Laser)", "DOM1",
               t + "/dom1/dom1_32_{x}_{y}_2_bw.zip", 1.0, "dem"),
        _tiles(G_HOEHE, "nDOM1 – normalisiertes Oberflächenmodell 1 m",
               "NDOM1", t + "/ndom1/ndom1_32_{x}_{y}_2_bw.zip", 1.0,
               "dem"),
        _tiles(G_HOEHE, "DOM5 – Oberflächenmodell 5 m", "DOM5",
               t + "/dom/dom5_32_{x}_{y}_2_bw.zip", 5.0, "dem"),
        _tiles(G_LUFT, "DOP20 Luftbild RGB 0,2 m", "DOP20RGB",
               t + "/dop20/dop20rgb_32_{x}_{y}_2_bw.zip", 0.2, "image"),
        _tiles(G_LUFT, "DOP20 Luftbild RGBI / Color-Infrarot 0,2 m",
               "DOP20RGBI", t + "/dop20/dop20rgbi_32_{x}_{y}_2_bw.zip",
               0.2, "image"),
        _tiles(G_KARTE, "DTK10 – Topographische Karte 1:10 000",
               "DTK10", t + "/dtk10/dtk10_32{x}_{y}_5_bw.zip", None,
               "map", grid=5, split=True),
        _tiles(G_KARTE, "DTK25 – Topographische Karte 1:25 000",
               "DTK25", t + "/dtk25/dtk25_32{x}_{y}_5_bw.zip", None,
               "map", grid=5, split=True),
        _tiles(G_KARTE, "DTK50 – Topographische Karte 1:50 000",
               "DTK50", t + "/dtk50/dtk50_32{x}_{y}_5_bw.zip", None,
               "map", grid=5, split=True),
        _tiles(G_KARTE, "DTK100 – Topographische Karte 1:100 000",
               "DTK100", t + "/dtk100/dtk100_32{x}_{y}_5_bw.zip", None,
               "map", grid=5, split=True),
        _state(G_KARTE, "DTK100 Baden-Württemberg (landesweit, farbig)",
               "DTK100_BW", t + "/dtk100_bw_col/dtk100_bw.zip",
               kind="raster"),
        {
            "service": "download", "source": "LGL", "group": G_ALKIS,
            "label": _label("download", "LGL",
                            "ALKIS – Liegenschaftskataster je Gemarkung"),
            "name": "ALKIS – Liegenschaftskataster je Gemarkung",
            "key": "ALKIS", "mode": "alkis"
        },
        _tiles(G_ALKIS, "3D-Gebäudemodell LoD1 (CityGML)", "LoD1",
               t + "/lod1/LoD1_32_{x}_{y}_2_bw.zip", None, "raw"),
        _tiles(G_ALKIS, "3D-Gebäudemodell LoD2 (CityGML)", "LoD2",
               t + "/lod2/LoD2_32_{x}_{y}_2_bw.zip", None, "raw"),
        _state(G_ALKIS, "Hausumringe (landesweit)", "Hausumringe",
               t + "/hu/hu_bw.zip"),
        _state(G_ALKIS, "Hauskoordinaten (landesweit)", "Hauskoordinaten",
               t + "/hk/hk_bw.zip"),
        _state(G_DLM, "Basis-DLM (landesweit, Shape)", "Basis_DLM",
               t + "/bdlm/bdlm_bw_shp.zip"),
        _state(G_DLM, "Landnutzung LN (landesweit, Shape)", "Landnutzung",
               t + "/ln/ln_bw_shp.zip"),
        _state(G_DLM, "Landbedeckung (landesweit)", "Landbedeckung",
               t + "/lb/lb_bw.zip"),
        _state(G_VERW, "Verwaltungsgrenzen ALKIS (landesweit)",
               "Verwaltungsgrenzen_ALKIS",
               t + "/vg/Verw-Grenzen_ALKIS.zip"),
    ]

    # ---------------- LGL WFS ----------------

    L = "LGL"
    c += [
        _wfs(L, G_HOEHE, "DGM Aktualität", "WFS_LGL-BW_ATKIS_DGM_Aktualitaet"),
        _wfs(L, G_LUFT, "DOP20 Bildflugkacheln Aktualität",
             "WFS_LGL-BW_ATKIS_DOP_20_" "Bildflugkacheln_Aktualitaet"),
        _wfs(L, G_LUFT, "DOP20 Bildfluglose",
             "WFS_LGL-BW_ATKIS_DOP_20_Bildfluglose"),
        _wfs(L, G_LUFT, "DOP20 Bildflugplanung",
             "WFS_LGL-BW_ATKIS_" "DOP_20_Bildflugplanung"),
        _wfs(L, G_KARTE, "DTK Aktualität", "WFS_LGL-BW_ATKIS_DTK_Aktualitaet"),
        _wfs(L, G_ALKIS, "ALKIS (Flurstücke, Gebäude, Nutzung …)",
             "WFS_LGL-BW_ALKIS"),
        _wfs(L, G_ALKIS, "INSPIRE Flurstücke (ALKIS)",
             "WFS_INSP_BW_Flst_ALKIS"),
        _wfs(L, G_ALKIS, "INSPIRE Gebäude (ALKIS)",
             "WFS_INSP_BW_Gebaeude_ALKIS"),
        _wfs(L, G_ALKIS, "INSPIRE Adressen / Hauskoordinaten (ALKIS)",
             "WFS_INSP_BW_Adr_Hauskoord_ALKIS"),
        _wfs(L, G_ALKIS, "INSPIRE Boden / Bodenschätzung (ALKIS)",
             "WFS_INSP_BW_Boden_ALKIS"),
        _wfs(L, G_ALKIS, "LoD2 Aktualität", "",
             url="https://owsproxy.lgl-bw.de/owsproxy/ows/"
                 "WFS_LGL-BW_LoD2_Aktualitaet"),
        _wfs(L, G_DLM, "ATKIS Basis-DLM (GID 7.1)",
             "WFS_LGL-BW_ATKIS_Basis-DLM"),
        _wfs(L, G_DLM, "ATKIS Basis-DLM (GID 6)",
             "WFS_LGL-BW_ATKIS_GID6_Basis-DLM"),
        _wfs(L, G_DLM, "INSPIRE Bodennutzung (ALKIS)",
             "WFS_INSP_BW_Bodennutzung_ALKIS"),
        _wfs(L, G_DLM, "INSPIRE Bodennutzung (Basis-DLM)",
             "WFS_INSP_BW_Bodennutzung_ATKIS_Basis-DLM"),
        _wfs(L, G_DLM, "INSPIRE Bodenbedeckung (Basis-DLM)",
             "WFS_INSP_BW_Bodenbedeckung_" "ATKIS_Basis-DLM"),
        _wfs(L, G_DLM, "INSPIRE Verkehrsnetz (ALKIS)",
             "WFS_INSP_BW_Verkehrsnetz_ALKIS"),
        _wfs(L, G_DLM, "INSPIRE Verkehrsnetz (Basis-DLM)",
             "WFS_INSP_BW_Verkehrsnetz_ATKIS_BasisDLM"),
        _wfs(L, G_DLM, "INSPIRE Geografische Bezeichnungen (ALKIS)",
             "WFS_INSP_BW_Geogr_Bez_ALKIS"),
        _wfs(L, G_DLM, "INSPIRE Geografische Bezeichnungen (Basis-DLM)",
             "WFS_INSP_BW_Geogr_Bez_ATKIS_BasisDLM"),
        _wfs(L, G_WASSER, "INSPIRE Gewässer physisch (ALKIS)",
             "WFS_INSP_BW_Hydro_PhysGew_ALKIS"),
        _wfs(L, G_WASSER, "INSPIRE Gewässer physisch (Basis-DLM)",
             "WFS_INSP_BW_Hydro_PhysGew_ATKIS_BasisDLM"),
        _wfs(L, G_WASSER, "INSPIRE Gewässernetz (Basis-DLM)",
             "WFS_INSP_BW_Hydro_" "Netzwerk_ATKIS_BasisDLM"),
        _wfs(L, G_DLM, "INSPIRE DLM50 Bodenbedeckung",
             "WFS_INSP_BW_Bodenbedeckung_ATKIS_DLM50"),
        _wfs(L, G_DLM, "INSPIRE DLM50 Bodennutzung",
             "WFS_INSP_BW_Bodennutzung_ATKIS_DLM50"),
        _wfs(L, G_DLM, "INSPIRE DLM50 Geografische Bezeichnungen",
             "WFS_INSP_BW_Geogr_Bez_ATKIS_DLM50"),
        _wfs(L, G_DLM, "INSPIRE DLM50 Verkehrsnetz",
             "WFS_INSP_BW_Verkehrsnetz_ATKIS_DLM50"),
        _wfs(L, G_WASSER, "INSPIRE DLM50 Gewässernetz",
             "WFS_INSP_BW_Hydro_Netzwerk_ATKIS_DLM50"),
        _wfs(L, G_WASSER, "INSPIRE DLM50 Gewässer physisch",
             "WFS_INSP_BW_Hydro_PhysGew_ATKIS_DLM50"),
        _wfs(L, G_VERW, "Verwaltungs- und Katastergrenzen (ALKIS)",
             "WFS_LGL-BW_ALKIS_VGr_KatGr_E"),
        _wfs(L, G_VERW, "Verwaltungsgrenzen (Basis-DLM)",
             "WFS_LGL-BW_ATKIS_BasisDLM_VerwGr"),
        _wfs(L, G_VERW, "INSPIRE Verwaltungseinheiten (ALKIS)",
             "WFS_INSP_BW_Verwaltungseinheiten_ALKIS"),
        _wfs(L, G_VERW, "INSPIRE Verwaltungseinheiten (Basis-DLM)",
             "WFS_INSP_BW_Verwaltungseinheiten_" "ATKIS_BasisDLM"),
        _wfs(L, G_VERW, "INSPIRE Verwaltungseinheiten (DLM50)",
             "WFS_INSP_BW_" "Verwaltungseinheiten_ATKIS_DLM50"),
        _wfs(L, G_RASTER, "KM-Kacheln UTM32", "WFS_LGL-BW_KM_Kacheln_UTM32"),
        _wfs(L, G_RASTER, "KM-Kacheln Gauß-Krüger (GK3)",
             "WFS_LGL-BW_KM_Kacheln_GK3"),
        _wfs(L, G_RASTER, "TK-Blattschnitte", "WFS_LGL-BW_ATKIS_TK_Blattschnitte"),
        _wfs(L, G_RASTER, "Touristische Karten Blattschnitte",
             "WFS_LGL-BW_Touristische_Karten_Blattschnitte"),
        _wfs(L, G_RASTER, "Hist. Flurkarten Württemberg Rahmengitter",
             "WFS_LGL-BW_HIST_FK_Rahmengitter"),
        _wfs(L, G_RASTER, "DGK5 (Baden) Rahmengitter",
             "WFS_LGL-BW_DGK_5_Rahmengitter"),
        _wfs(L, G_RASTER, "Topographischer Atlas 1:50 000 Blattschnitte",
             "WFS_LGL-BW_HIST_TopAtlas_Blattschnitte"),
        _wfs(L, G_RASTER, "Höhenfestpunkte", "WFS_LGL-BW_AFIS_Hoehenfestpunkte"),
        _wfs(L, G_RASTER, "Schwerefestpunkte",
             "WFS_LGL-BW_AFIS_Schwerefestpunkte"),
    ]

    # ---------------- LGL WMS (nur Themen ohne WFS/Download) ----------

    c += [
        _wms(L, G_HOEHE, "DGM025 Schummerung",
             "WMS_LGL-BW_ATKIS_DGM_025_Schummerung", 0.5),
        _wms(L, G_HOEHE, "DOM1 Schummerung",
             "WMS_LGL-BW_ATKIS_DOM_1_Schummerung", 1.0),
        _wms(L, G_LUFT, "DOP20 Graustufen",
             "WMS_LGL-BW_ATKIS_DOP_20_GRAU", 0.2),
        _wms(L, G_LUFT, "Historische DOP20 RGB",
             "WMS_LGL-BW_ATKIS_HIST_DOP_20_RGB", 0.5),
    ]

    for decade in range(1950, 2030, 10):
        c.append(
            _wms(L, G_LUFT, f"Historische Luftbilder {decade}–{decade + 9}",
                 f"WMS_LGL-BW_HIST_DOP_{decade}-{decade + 9}", 0.5)
        )

    for year in range(2020, 2027):
        c.append(_wms(L, G_LUFT, f"Sentinel-2 {year} RGB 10 m",
                      f"WMS_LGL-BW_SAT_Sentinel-2_{year}_RGB_10m", 10.0))
        c.append(_wms(L, G_LUFT, f"Sentinel-2 {year} Color-Infrarot 10 m",
                      f"WMS_LGL-BW_SAT_Sentinel-2_{year}_CIR_10m", 10.0))

    c += [
        _wms(L, G_KARTE, "Historische Flurkarte Württemberg 1:2 500",
             "WMS_LGL-BW_HIST_FKWue_25_K", 0.25),
        _wms(L, G_KARTE, "Deutsche Grundkarte 1:5 000 (Baden)",
             "WMS_LGL-BW_DGK_5_E", 0.5),
    ]

    # ---------------- LUBW WFS ----------------

    U = "LUBW"
    lubw_wfs = [
        (G_NATUR, "Naturschutzgebiete", "Naturschutzgebiet"),
        (G_NATUR, "Landschaftsschutzgebiete", "Landschaftsschutzgebiet"),
        (G_NATUR, "FFH-Gebiete (Natura 2000)", "FFH_Gebiet"),
        (G_NATUR, "Vogelschutzgebiete SPA (Natura 2000)",
         "Vogelschutzgebiet_SPA"),
        (G_NATUR, "FFH-Mähwiesen", "FFH_Maehwiese"),
        (G_NATUR, "Biotopkartierung (geschützte Biotope)",
         "Biotopkartierung"),
        (G_NATUR, "Naturdenkmale flächenhaft", "Naturdenkmal_Flaechenhaft"),
        (G_NATUR, "Naturdenkmale Einzelgebilde",
         "Naturdenkmal_Einzelgebilde"),
        (G_NATUR, "Naturparke", "Naturpark"),
        (G_NATUR, "Nationalpark", "Nationalpark"),
        (G_NATUR, "Nationalpark Zonen", "Nationalpark_Zone"),
        (G_NATUR, "Biosphärengebiete", "Biosphaerengebiet"),
        (G_NATUR, "Biosphärengebiete Zonen", "Biosphaerengebiet_Zone"),
        (G_NATUR, "Ramsar-Gebiete", "Ramsar_Gebiet"),
        (G_NATUR, "Moorkataster", "Moorkataster"),
        (G_NATUR, "Streuobsterhebung (Fernerkundung)",
         "Streuobsterhebung_Fernerkundung"),
        (G_NATUR, "Fördergebiet Wolfsprävention",
         "Foerdergebiet_Wolfspraevention"),
        (G_WASSER, "Wasserschutzgebiete", "Wasserschutzgebiet"),
        (G_WASSER, "Quellenschutzgebiete", "Quellenschutzgebiet"),
        (G_WASSER, "Überschwemmungsgebiete", "Ueberschwemmungsgebiet"),
        (G_WASSER, "Gewässernetz (AWGN)", "Gewaessernetz_AWGN"),
        (G_WASSER, "Stehende Gewässer (AWGN)", "Stehendes_Gewaesser_AWGN"),
        (G_WASSER, "Gewässereinzugsgebiete (AWGN)",
         "Gewaessereinzugsgebiet_AWGN"),
        (G_WASSER, "Oberflächenwasserkörper (WRRL)",
         "Oberflaechenwasserkoerper"),
        (G_WASSER, "Gewässerstrukturkartierung (Feinverfahren)",
         "Gewaesserstrukturkartierung_nach_dem_Feinverfahren"),
        (G_WASSER, "Biozönotisch bedeutsamer Fließgewässertyp",
         "Biozoenotisch_Bedeutsamer_Fliessgewaessertyp"),
        (G_WASSER, "Fischgemeinschaften", "Fischgemeinschaft"),
        (G_WASSER, "Stauanlagen", "Stauanlage"),
        (G_WASSER, "Kommunale Kläranlagen", "Kommunale_Klaeranlagen"),
        (G_WASSER, "SchALVO-Teilbereiche (Nitratgebiete)",
         "Teilbereich_nach_SchALVO"),
        (G_WASSER, "Bojen, Stege, Slipanlagen (Bodensee)",
         "Boje_Steg_Slip_sonstige_Anlagen"),
        (G_LANDSCH, "Naturräume", "Naturraum"),
        (G_LANDSCH, "Ökologische Grundeinheiten", "Oekologische_Grundeinheit"),
        (G_LANDSCH, "Ursprungsgebiete gebietseigenes Saatgut",
         "Ursprungsgebiet_gebietseigenen_Saatguts"),
        (G_LANDSCH, "Produktionsräume gebietseigenes Saatgut",
         "Produktionsraum_gebietseigenen_Saatguts"),
        (G_LANDSCH, "Vorkommensgebiete gebietseigener Gehölze",
         "Vorkommensgebiet_gebietseigener_Gehoelze"),
        (G_LANDSCH, "Erntebestände gebietseigener Gehölze",
         "Erntebestand_gebietseigener_Gehoelze"),
        (G_KLIMA, "Ammoniak-Hintergrundkonzentration",
         "Ammoniak_Hintergrundkonzentration"),
        (G_KLIMA, "Globalstrahlung", "Globalstrahlung"),
        (G_KLIMA, "Umgebungslärm Straßenverkehr 24 h",
         "Umgebungslaermkartierung_Strassenenverkehrslaerm_24_Stunden"),
        (G_KLIMA, "Umweltzonen", "Umweltzone"),
        (G_ENERGIE, "Windkraftanlagen Bestand", "Windkraft_Bestand"),
        (G_ENERGIE, "Wasserkraft Bestand", "Wasserkraft_Bestand"),
        (G_ENERGIE, "Wasserkraft Potenzial", "Wasserkraft_Potenzial"),
        (G_SONST, "Abfalldeponien", "Abfalldeponie"),
        (G_RASTER, "UTM-Gitter", "UTM_Gitter"),
        (G_RASTER, "Blattschnitt DOP", "Blattschnitt_DOP"),
        (G_RASTER, "Blattschnitt Kilometerquadrant",
         "Blattschnitt_Kilometerquadrant"),
        (G_RASTER, "Blattschnitt DTK10", "Blattschnitt_DTK10"),
        (G_RASTER, "Blattschnitt DTK25", "Blattschnitt_DTK25"),
        (G_RASTER, "Blattschnitt DTK50", "Blattschnitt_DTK50"),
        (G_RASTER, "Blattschnitt DTK100", "Blattschnitt_DTK100"),
        (G_RASTER, "Blattschnitt DTK250", "Blattschnitt_DTK250"),
        (G_RASTER, "Blattschnitt DTK500", "Blattschnitt_DTK500"),
        (G_RASTER, "Blattschnitt TK25", "Blattschnitt_TK25"),
        (G_RASTER, "Blattschnitt TK25-Quadranten",
         "Blattschnitt_TK25_Quadrant"),
        (G_RASTER, "Blattschnitt TK50", "Blattschnitt_TK50"),
        (G_RASTER, "Blattschnitt TK100", "Blattschnitt_TK100"),
        (G_RASTER, "Blattschnitt TÜK200", "Blattschnitt_TUEK200"),
        (G_RASTER, "Blattschnitt ÜK500", "Blattschnitt_UEK500"),
    ]

    c += [_wfs(U, g, n, s) for g, n, s in lubw_wfs]

    # ---------------- LUBW WMS (nur Themen ohne WFS) ----------------

    lubw_wms = [
        (G_KLIMA, "Klimaatlas – Klimaanalysekarte",
         "Klimaatlas_Klimaanalysekarte", 5.0),
        (G_KLIMA, "Klimaatlas – Planungshinweiskarte",
         "Klimaatlas_Planungshinweiskarte", 5.0),
        (G_KLIMA, "Klimaatlas – erweiterte Parameter",
         "Klimaatlas_erweiterteParameter", 5.0),
        (G_KLIMA, "Windrosen (Messwerte)", "brsweb_windrosen_messwerte_wms",
         10.0),
        (G_KLIMA, "Solare Einstrahlung", "solareinstrahlung_wms", 5.0),
        (G_ENERGIE, "Agri- und Freiflächen-PV Potenzial",
         "Agri_und_Freiflaechen_Photovoltaik_Potenzial", 5.0),
        (G_ENERGIE, "Agri- und Freiflächen-PV Potenzial (Gebietsebene)",
         "Agri_und_Freiflaechen_Photovoltaik_Potenzial_Gebietsebene", 10.0),
        (G_ENERGIE, "Parkplatz-PV Potenzial",
         "Parkplatzflaechen_Photovoltaik_Potenzial", 2.0),
        (G_ENERGIE, "Parkplatz-PV Potenzial (Gebietsebene)",
         "Parkplatzflaechen_Photovoltaik_Potenzial_Gebietsebene", 10.0),
        (G_ENERGIE, "Batteriespeicher (aggregiert)",
         "Batteriespeicher_aggregiert", 10.0),
        (G_ENERGIE, "Batteriespeicher Industrie/Großspeicher",
         "Batteriespeicher_Industrie_Grossspeicher", 5.0),
        (G_ENERGIE, "Pumpspeicher", "Pumpspeicher", 10.0),
        (G_ENERGIE, "Netzausbauplan", "Netzausbauplan", 10.0),
        (G_ENERGIE, "110-kV-Verteilernetz", "110KV_Verteilernetz", 10.0),
        (G_ENERGIE, "Kommunale Wärmeplanung (Übersicht)",
         "Kommunale_Waermeplanung_Uebersicht", 10.0),
        (G_ENERGIE, "Wärmebedarf Straßenabschnitte",
         "Waermebedarf_Strassen", 2.0),
        (G_WASSER, "Wellenstatistik Bodensee", "Wellenstatistik_Bodensee",
         10.0),
        (G_SONST, "Fotostandorte", "fotostandorte_gesamt", 5.0),
    ]

    c += [_wms(U, g, n, s, r) for g, n, s, r in lubw_wms]

    # ---------------- LUBW UDO 4.0: Hochwasser / Überflutung ----------
    # WICHTIG: Die vier Überflutungsflächen sind im aktuellen RIPS-GDI-
    # ArcGIS-REST-Katalog als echte Polygon-Feature-Layer verfügbar.
    # Deshalb nicht mehr über den alten hochwasserdienste-WMS-Endpunkt
    # (der bei GetCapabilities HTTP 400 liefert) laden, sondern direkt
    # räumlich gefiltert über MapServer/<LayerID>/query abfragen.
    # Die Überflutungstiefen bleiben Raster-WMS.
    flood_extent_services = [
        ("Überflutungsflächen HQ10", "UIS_0100000026600001"),
        ("Überflutungsflächen HQ50", "UIS_0100000026600002"),
        ("Überflutungsflächen HQ100", "UIS_0100000026600003"),
        ("Überflutungsflächen HQextrem", "UIS_0100000026600004"),
    ]
    for name, service_id in flood_extent_services:
        c.append({
            "service": "wfs", "source": "LUBW", "group": G_WASSER,
            "label": _label("wfs", "LUBW", name), "name": name,
            "key": "LUBW_" + _key(name),
            "url": (
                "https://rips-gdi.lubw.baden-wuerttemberg.de/arcgis/rest/"
                "services/wms/" + service_id + "/MapServer"
            ),
            "mode": "arcgis_rest", "layers": [0]
        })

    flood_depth_services = [
        ("Überflutungstiefen HQ10", "UIS_0100000039300001", 1.0),
        ("Überflutungstiefen HQ50", "UIS_0100000039300002", 1.0),
        ("Überflutungstiefen HQ100", "UIS_0100000039300003", 1.0),
        ("Überflutungstiefen HQextrem", "UIS_0100000039300004", 1.0),
    ]
    for name, service_id, resolution in flood_depth_services:
        c.append({
            "service": "wms", "source": "LUBW", "group": G_WASSER,
            "label": _label("wms", "LUBW", name), "name": name,
            "key": "LUBW_" + _key(name),
            "url": (
                "https://rips-gdi.lubw.baden-wuerttemberg.de/arcgis/services/wms/"
                + service_id + "/MapServer/WMSServer"
            ),
            "res": resolution, "layers": None
        })

    # ---------------- FVA: öffentlich dokumentierte WMS ---------------
    # FVA-Seite weist darauf hin, dass Dienste zeitweise technische
    # Probleme haben können. URLs sind aus der offiziellen Linkliste.
    fva_wms = [
        (G_WALD, "FVA Waldbiotope", "WMS_FVA_Waldbiotope", 2.0),
        (G_WALD, "FVA Generalwildwegeplan", "WMS_FVA_Generalwildwegeplan", 5.0),
        (G_WALD, "FVA Waldfunktion – Bodenschutzwald", "WMS_FVA_Bodenschutzwald", 5.0),
        (G_WALD, "FVA Waldfunktion – Erholungswald Stufe 1 und 2", "WMS_FVA_Erholungswald_Stufe1und2", 5.0),
        (G_WALD, "FVA Waldfunktion – Klimaschutzwald", "WMS_FVA_Klimaschutzwald", 5.0),
        (G_WALD, "FVA Forstliche Standortskarte", "WMS_FVA_Forstliche_Standortskarte", 5.0),
        (G_WALD, "FVA Wildkatzennachweise", "WMS_FVA_Wildkatze", 5.0),
        (G_WALD, "FVA Auerhuhnverbreitung", "WMS_FVA_Auerhuhnverbreitung", 5.0),
        (G_WALD, "FVA Rotwildgebiete", "WMS_FVA_Rotwildgebiete", 5.0),
        (G_WALD, "FVA Wildruhegebiete", "WMS_FVA_Wildruhegebiete", 5.0),
        (G_WALD, "FVA Baumbedeckung", "WMS_FVA_Fernerkundung_Baumbedeckung", 2.0),
        (G_WALD, "FVA Laub-Nadelwaldkarte", "WMS_FVA_Fernerkundung_Laub_Nadelwald", 5.0),
        (G_WALD, "FVA Waldbedeckung", "WMS_FVA_Fernerkundung_Waldbedeckung", 5.0),
        (G_WALD, "FVA Waldhöhenstrukturkarte", "WMS_FVA_Fernerkundung_Waldhoehenstruktur", 5.0),
    ]
    for group, name, service_name, resolution in fva_wms:
        c.append({
            "service": "wms", "source": "FVA", "group": group,
            "label": _label("wms", "FVA", name), "name": name,
            "key": "FVA_" + _key(name),
            "url": "https://owsproxy.lgl-bw.de/owsproxy/ows/" + service_name,
            "res": resolution, "layers": None
        })

    # ---------------- BKG: CORINE / DLM bundesweit -------------------
    # Offizielle BKG-WFS, die im vorhandenen generischen WFS-Abruf
    # (GDAL/OGR) geladen und auf das Untersuchungsgebiet zugeschnitten
    # werden können.
    bkg_wfs = [
        ("CORINE Land Cover 5 ha 2021 (CLC5)", "https://sgx.geodatenzentrum.de/wfs_clc5_2021"),
        ("CORINE Land Cover 5 ha 2018 (CLC5)", "https://sgx.geodatenzentrum.de/wfs_clc5_2018"),
        ("CORINE Land Cover 5 ha 2015 (CLC5)", "https://sgx.geodatenzentrum.de/wfs_clc5_2015"),
        ("Digitales Landschaftsmodell 1:250 000 (DLM250)", "https://sgx.geodatenzentrum.de/wfs_dlm250"),
        ("Digitales Landschaftsmodell 1:1 000 000 (DLM1000)", "https://sgx.geodatenzentrum.de/wfs_dlm1000"),
    ]
    for name, service_url in bkg_wfs:
        c.append({
            "service": "wfs", "source": "BKG", "group": G_LAND,
            "label": _label("wfs", "BKG", name), "name": name,
            "key": "BKG_" + _key(name), "url": service_url
        })

    # ---------------- LGRB: Geologie, Boden und Erdbeben -------------
    # Direkte, auf den offiziellen Produktseiten veröffentlichte OGC-URLs.
    lgrb_wfs = [
        ("Erdbebenkatalog und Messstationen (INSPIRE LED)",
         "https://services.lgrb-bw.de/ms/lgrb_erd_wfs"),
        ("Bodenfunktionsbewertung (FESCH/ALKIS)",
         "https://services.lgrb-bw.de/bodschis/services/bs_d"),
    ]
    for name, service_url in lgrb_wfs:
        c.append({
            "service": "wfs", "source": "LGRB", "group": G_GEO,
            "label": _label("wfs", "LGRB", name), "name": name,
            "key": "LGRB_" + _key(name), "url": service_url
        })

    lgrb_wms = [
        ("Geologische Übersichtskarten Baden-Württemberg",
         "https://services.lgrb-bw.de/ms/lgrb_geola_geo_gen", 1000.0),
        ("Bodenfunktionsbewertung (FESCH/ALKIS)",
         "https://services.lgrb-bw.de/bodschis/services/bs_v", 25.0),
        ("Bodenerosionsgefährdung Starkregenrisiko",
         "https://services.lgrb-bw.de/ms/lgrb_bod_srrm", 25.0),
    ]
    for name, service_url, resolution in lgrb_wms:
        c.append({
            "service": "wms", "source": "LGRB", "group": G_GEO,
            "label": _label("wms", "LGRB", name), "name": name,
            "key": "LGRB_" + _key(name), "url": service_url,
            "res": resolution, "layers": None
        })

    # ---------------- BfN: bundesweite Schutzgebiete -----------------
    # Offizieller OGC-WFS des Bundesamtes für Naturschutz.
    c.append({
        "service": "wfs", "source": "BfN", "group": G_NATUR,
        "label": _label("wfs", "BfN", "Schutzgebiete Deutschland"),
        "name": "Schutzgebiete Deutschland (WFS)",
        "key": "BfN_Schutzgebiete_Deutschland",
        "url": "https://geodienste.bfn.de/ogc/wfs/schutzgebiet"
    })
    c.append({
        "service": "wfs", "source": "BfN", "group": G_NATUR,
        "label": _label("wfs", "BfN", "Marine Schutzgebiete"),
        "name": "Marine Schutzgebiete (WFS)",
        "key": "BfN_Marine_Schutzgebiete",
        "url": "https://geodienste.bfn.de/ogc/wfs/schutzgebiet_marin"
    })

    # ---------------- BfG: Gewässernetz ------------------------------
    # ArcGIS-REST Feature Service; wird über den vorhandenen REST-Adapter
    # räumlich abgefragt und anschließend ins GeoPackage geschrieben.
    c.append({
        "service": "wfs", "source": "BfG", "group": G_WASSER,
        "label": _label("wfs", "BfG", "Gewässernetz Deutschland"),
        "name": "Gewässernetz Deutschland (ArcGIS REST)",
        "key": "BfG_Gewaessernetz",
        "url": "https://geoportal.bafg.de/arcgis/rest/services/nHWGK-HWRK/Gew%C3%A4ssernetz/MapServer"
    })

    # ---------------- DWD: Niederschlagsradar ------------------------
    # DWD GeoServer WMS; RV-Radar-Layer wird explizit ausgewählt.
    c.append({
        "service": "wms", "source": "DWD", "group": G_KLIMA,
        "label": _label("wms", "DWD", "Niederschlagsradar"),
        "name": "Niederschlagsradar (WMS)",
        "key": "DWD_Niederschlagsradar",
        # DWD GeoServer: workspace-spezifischer WMS-Endpunkt.
        # Der RV-Radar-Layer ist der aktuelle 1-km-Niederschlagsradar.
        "url": "https://maps.dwd.de/geoserver/ows",
        "res": 1000.0, "layers": ["dwd:Radar_rv_product_1x1km_ger"]
    })

    # ---------------- iNaturalist: Beobachtungen im Gebiet ------------
    # Die API liefert Geo-Referenzierte Beobachtungen als JSON; der
    # Adapter wandelt diese in GeoJSON und anschließend GeoPackage um.
    c.append({
        "service": "download", "source": "iNaturalist", "group": G_NATUR,
        "label": _label("download", "iNaturalist", "Artenbeobachtungen im Gebiet"),
        "name": "Artenbeobachtungen im Gebiet (API)",
        "key": "iNaturalist_Beobachtungen",
        "mode": "inaturalist",
        "url": "https://api.inaturalist.org/v1/observations"
    })

    # Weitere Angebote mit dynamischen Katalogen oder Zugangsvoraussetzungen
    # (BKG LBM-DE2024, Copernicus, Raumordnung BW und DWD-CDC-Zeitreihen)
    # bleiben als Portalverweise dokumentiert. Die direkt nutzbaren Dienste
    # dieser Anbieter sind oben als Produkte eingetragen.

    # Sortierung: Dienstart, Gruppe, Anbieter, Name
    service_order = {s: i for i, (s, _) in enumerate(SERVICES)}
    group_order = {g: i for i, g in enumerate(GROUPS)}

    c.sort(key=lambda p: (
        service_order[p["service"]],
        group_order[p["group"]],
        SOURCES.index(p["source"]),
        _key(p["name"]).lower()
    ))

    return c


# Offizielle Kataloge und API-Einstiege für Daten, deren Abruf nicht
# als generischer WFS/WMS oder direkter Gebietsdaten-Download möglich ist.
# Die Links werden bewusst dokumentiert, aber nicht als ausführbare
# Produkte ausgegeben, solange kein belastbarer Importadapter existiert.
EXTERNAL_DATA_PORTALS = {
    "LUBW UDO 4.0": "https://umweltdaten.lubw.baden-wuerttemberg.de/",
    "LGRB Geodatenviewer": "https://geoportal.lgrb-bw.de/",
    "LGRB WMS-Katalog": "https://produkte.lgrb.de/informationssysteme/",
    "LGRB Geoportal / Produktkatalog": "https://geoportal.lgrb-bw.de/",
    "FVA Open Data": "https://www.fva-bw.de/daten-tools/geodaten/open-data",
    "FVA Geodatendienste": "https://www.fva-bw.de/daten-tools/geodaten/geodatendienste",
    "Geoportal Raumordnung BW": "https://www.geoportal-raumordnung-bw.de/client/",
    "BfN Karten und Daten": "https://www.bfn.de/thema/karten-und-daten",
    "BKG Geodatenzentrum": "https://gdz.bkg.bund.de/",
    "BKG LBM-DE2024": "https://gdz.bkg.bund.de/index.php/default/digitale-geodaten/digitale-landschaftsmodelle/digitales-landbedeckungsmodell-deutschland-stand-2024-lbm-de.html",
    "DWD Climate Data Center": "https://cdc.dwd.de/portal/",
    "DWD Open Data": "https://opendata.dwd.de/climate_environment/CDC/",
    "BfG Geoportal": "https://geoportal.bafg.de/ggina-portal/",
    "BfG Gewässernetz REST": "https://geoportal.bafg.de/arcgis/rest/services/nHWGK-HWRK/Gew%C3%A4ssernetz/MapServer",
    "DWD CDC Niederschlagsdaten": "https://opendata.dwd.de/climate_environment/CDC/observations_germany/",
    "Copernicus Land Monitoring": "https://land.copernicus.eu/en",
    "Copernicus CLMS API-Dokumentation": "https://land.copernicus.eu/en/how-to-guides/how-to-download-spatial-data/how-to-download-data-using-clms-api",
    "BGR Geoportal": "https://geoportal.bgr.de/mapapps/resources/apps/geoportal/index.html?lang=de#/",
    "BGR CSW-Metadatenkatalog": "https://geoportal.bgr.de/smartfindersdi-csw/api?Request=GetCapabilities&Service=CSW&Version=2.0.2",
    "UBA GISU-Katalog": "https://gis.uba.de/GISUcatalog/Start.do",
    "UBA Daten zur Umwelt": "https://www.umweltbundesamt.de/daten/datensuche",
    "Thünen Earth Observation (ThEO)": "https://eodata.thuenen.de/",
    "Thünen STAC API": "https://eodata.thuenen.de/stac/api/v1/",
    "E-OBS Klimadatensatz": "https://surfobs.climate.copernicus.eu/dataaccess/access_eobs.php",
    "E-OBS Download-Chunks": "https://surfobs.climate.copernicus.eu/dataaccess/access_eobs_chunks.php",
    "Geoportal Raumordnung BW – Daten-Download": "https://www.geoportal-raumordnung-bw.de/client/",
    "iNaturalist API": "https://www.inaturalist.org/api",
}

PRODUCTS = build_catalog()

SERVICE_FILTER_OPTIONS = ["Alle Dienstarten"] + [s[1] for s in SERVICES]
SOURCE_FILTER_OPTIONS = ["Alle Anbieter"] + SOURCES
GROUP_FILTER_OPTIONS = ["Alle Themengruppen"] + GROUPS


def product_matches(product, service_idx, source_idx, group_idx):
    """Filterlogik der Dropdowns (Index 0 = alle)."""

    if service_idx and product["service"] != SERVICES[service_idx - 1][0]:
        return False
    if source_idx and product["source"] != SOURCES[source_idx - 1]:
        return False
    if group_idx and product["group"] != GROUPS[group_idx - 1]:
        return False
    return True


# ============================================================
# GEFILTERTE DROPDOWNS
# ============================================================

P_INPUT = "INPUT"
P_SEARCH = "CATALOG_SEARCH"
P_FILTER_SERVICE = "FILTER_SERVICE"
P_FILTER_SOURCE = "FILTER_SOURCE"
P_FILTER_GROUP = "FILTER_GROUP"
P_PRODUCT = "PRODUCT"
P_OUTPUT_STRUCTURE = "OUTPUT_STRUCTURE"
P_COMBINED_GPKG = "COMBINED_GPKG"


def _as_index(value):

    """Wert aus Dialog/Modeller/Einstellungen in einen Index wandeln."""

    if hasattr(value, "staticValue"):
        value = value.staticValue()
    if isinstance(value, (list, tuple)):
        value = value[0] if value else None
    try:
        return int(value)
    except (TypeError, ValueError):
        return None


def _connect_wrapper_changed(wrapper, callback):
    """Verbinde Filter-Updates versionssicher mit einem Processing-Wrapper.

    Je nach QGIS-Version ist widgetValueHasChanged ein Qt-Signal oder eine
    normale Methode. Nur echte Signalobjekte besitzen connect().
    """
    changed = getattr(wrapper, "widgetValueHasChanged", None)
    connect = getattr(changed, "connect", None)
    if callable(connect):
        connect(callback)
        return True

    # Fallback für QGIS-C++-Wrapper: auf das eigentliche Eingabewidget hören.
    widget = getattr(wrapper, "widget", None)
    if callable(widget):
        try:
            widget = widget()
        except Exception:
            widget = None
    if widget is None:
        creator = getattr(wrapper, "createWrappedWidget", None)
        if callable(creator):
            try:
                widget = creator(None)
            except Exception:
                widget = None

    for signal_name in (
        "currentIndexChanged", "valueChanged", "toggled",
        "textChanged", "editingFinished", "stateChanged",
        "itemChanged", "selectionChanged"
    ):
        signal = getattr(widget, signal_name, None) if widget is not None else None
        signal_connect = getattr(signal, "connect", None)
        if callable(signal_connect):
            signal_connect(callback)
            return True
    return False



if HAS_WRAPPER:

    class _InatCheckableComboBox(QComboBox):
        """ComboBox, das seine Mehrfachauswahl-Anzeige erst nach dem
        vollständigen Schließen des Popup-Menüs aktualisiert.

        QComboBox setzt beim Loslassen der Maustaste intern nochmals den
        angeklickten Einzelindex. Ein Update im pressed-Signal wird dadurch
        überschrieben. hidePopup() ist der zuverlässige Zeitpunkt danach.
        """
        def hidePopup(self):
            super().hidePopup()
            callback = getattr(self, "_after_popup_hidden", None)
            if callable(callback):
                QTimer.singleShot(0, callback)


    class InatMonthMultiSelectWrapper(WidgetWrapper):
        """Mehrfachauswahl der iNaturalist-Beobachtungsmonate."""

        MONTHS = [
            ("Januar", 1), ("Februar", 2), ("März", 3), ("April", 4),
            ("Mai", 5), ("Juni", 6), ("Juli", 7), ("August", 8),
            ("September", 9), ("Oktober", 10), ("November", 11),
            ("Dezember", 12)
        ]

        def createWidget(self):
            combo = _InatCheckableComboBox()
            combo.setEditable(True)
            combo.lineEdit().setReadOnly(True)
            combo.setMinimumContentsLength(30)
            combo.setMaxVisibleItems(12)
            model = QStandardItemModel(combo)
            for label, month_number in self.MONTHS:
                item = QStandardItem(label)
                item.setData(month_number, Qt.ItemDataRole.UserRole)
                item.setFlags(Qt.ItemFlag.ItemIsEnabled | Qt.ItemFlag.ItemIsUserCheckable)
                item.setCheckState(Qt.CheckState.Unchecked)
                model.appendRow(item)
            combo.setModel(model)
            combo.view().pressed.connect(self._toggle_item)
            combo._after_popup_hidden = self._after_popup_hidden
            self._combo = combo
            self._update_text()
            return combo

        def _toggle_item(self, index):
            item = self._combo.model().itemFromIndex(index)
            if item is not None:
                item.setCheckState(
                    Qt.CheckState.Unchecked if item.checkState() == Qt.CheckState.Checked else Qt.CheckState.Checked
                )
                # Anzeige und Parameteränderung erst nach hidePopup():
                # vorher überschreibt QComboBox den Text mit dem Einzelwert.
                pass

        def _after_popup_hidden(self):
            self._update_text()
            self.widgetValueHasChanged.emit(self)

        def _selected(self):
            return [
                self._combo.model().item(i).data(Qt.ItemDataRole.UserRole)
                for i in range(self._combo.model().rowCount())
                if self._combo.model().item(i).checkState() == Qt.CheckState.Checked
            ]

        def _update_text(self):
            selected = set(self._selected())
            labels = [label for label, number in self.MONTHS if number in selected]
            text = ", ".join(labels) if labels else "Alle Monate"
            self._combo.setCurrentIndex(-1)
            self._combo.lineEdit().setText(text)

        def setValue(self, value):
            if not hasattr(self, "_combo"):
                return
            if isinstance(value, str):
                try:
                    values = {int(v.strip()) for v in value.split(",") if v.strip()}
                except (TypeError, ValueError):
                    values = set()
            elif isinstance(value, (list, tuple, set)):
                try:
                    values = {int(v) for v in value}
                except (TypeError, ValueError):
                    values = set()
            else:
                values = set()
            for i, (_, number) in enumerate(self.MONTHS):
                self._combo.model().item(i).setCheckState(
                    Qt.CheckState.Checked if number in values else Qt.CheckState.Unchecked
                )
            self._update_text()

        def value(self):
            return ",".join(str(v) for v in self._selected())


    class InatGroupMultiSelectWrapper(WidgetWrapper):
        """Mehrfachauswahl der iNaturalist-Artgruppen."""
        GROUPS = [
            ("Vögel", "Aves"), ("Säugetiere", "Mammalia"),
            ("Reptilien", "Reptilia"), ("Amphibien", "Amphibia"),
            ("Fische", "Actinopterygii"), ("Insekten", "Insecta"),
            ("Spinnentiere", "Arachnida"), ("Weichtiere", "Mollusca"),
            ("Pflanzen", "Plantae"), ("Pilze", "Fungi"),
            ("Sonstige Tiere", "Animalia")
        ]

        def createWidget(self):
            combo = _InatCheckableComboBox()
            combo.setEditable(True)
            combo.lineEdit().setReadOnly(True)
            combo.setMinimumContentsLength(28)
            model = QStandardItemModel(combo)
            for label, code in self.GROUPS:
                item = QStandardItem(label)
                item.setData(code, Qt.ItemDataRole.UserRole)
                item.setFlags(Qt.ItemFlag.ItemIsEnabled | Qt.ItemFlag.ItemIsUserCheckable)
                item.setCheckState(Qt.CheckState.Unchecked)
                model.appendRow(item)
            combo.setModel(model)
            combo.view().pressed.connect(self._toggle_item)
            combo._after_popup_hidden = self._after_popup_hidden
            self._combo = combo
            self._update_text()
            return combo

        def _toggle_item(self, index):
            item = self._combo.model().itemFromIndex(index)
            if item is not None:
                item.setCheckState(Qt.CheckState.Unchecked if item.checkState() == Qt.CheckState.Checked else Qt.CheckState.Checked)
                # Anzeige und Parameteränderung erst nach hidePopup().
                pass

        def _after_popup_hidden(self):
            self._update_text()
            self.widgetValueHasChanged.emit(self)

        def _selected(self):
            return [self._combo.model().item(i).data(Qt.ItemDataRole.UserRole)
                    for i in range(self._combo.model().rowCount())
                    if self._combo.model().item(i).checkState() == Qt.CheckState.Checked]

        def _update_text(self):
            labels = [label for label, code in self.GROUPS if code in self._selected()]
            text = ", ".join(labels) if labels else "Alle Artgruppen"
            self._combo.setCurrentIndex(-1)
            self._combo.lineEdit().setText(text)

        def setValue(self, value):
            if not hasattr(self, "_combo"):
                return
            values = [v.strip() for v in str(value or "").split(",") if v.strip()]
            for i, (_, code) in enumerate(self.GROUPS):
                self._combo.model().item(i).setCheckState(Qt.CheckState.Checked if code in values else Qt.CheckState.Unchecked)
            self._update_text()

        def value(self):
            return ",".join(self._selected())


    class CatalogComboWrapper(WidgetWrapper):

        """
        Combobox für Filter und Produktauswahl. Produkt- und Gruppen-
        Dropdown zeigen nur Einträge, die zu den gewählten Filtern
        passen. Gespeichert wird immer der Index der Gesamtliste, daher
        funktionieren processing.run() und Modelle unverändert.
        """

        def createWidget(self):

            self._filters = {}
            self._filtering = self.dialogType == DIALOG_STANDARD

            combo = QComboBox()
            combo.setMinimumContentsLength(30)
            combo.setSizeAdjustPolicy(
                QComboBox.SizeAdjustPolicy.AdjustToMinimumContentsLengthWithIcon
            )
            combo.setMaxVisibleItems(25)

            self._combo = combo
            self._fill()

            combo.currentIndexChanged.connect(self._changed)

            return combo

        # --- Inhalt --------------------------------------------------

        def _role(self):
            return self.parameterDefinition().name()

        def _filter_value(self, name):
            wrapper = self._filters.get(name)
            if wrapper is None:
                return 0
            value = _as_index(wrapper.value())
            return value or 0

        def _items(self):

            role = self._role()

            if role == P_FILTER_SERVICE:
                return list(enumerate(SERVICE_FILTER_OPTIONS))

            if role == P_FILTER_SOURCE:
                return list(enumerate(SOURCE_FILTER_OPTIONS))

            service = self._filter_value(P_FILTER_SERVICE)
            source = self._filter_value(P_FILTER_SOURCE)

            if role == P_FILTER_GROUP:

                items = [(0, GROUP_FILTER_OPTIONS[0])]

                for index, group in enumerate(GROUPS, start=1):
                    count = sum(
                        1 for p in PRODUCTS
                        if product_matches(p, service, source, index)
                    )
                    if count or not self._filtering:
                        items.append((index, f"{group} ({count})"))

                return items

            group = self._filter_value(P_FILTER_GROUP)

            return [
                (index, p["label"])
                for index, p in enumerate(PRODUCTS)
                if not self._filtering
                or product_matches(p, service, source, group)
            ]

        def _fill(self):

            combo = self._combo
            previous = combo.currentData()

            combo.blockSignals(True)
            combo.clear()

            for index, text in self._items():
                combo.addItem(text, index)
                if self._role() == P_PRODUCT:
                    p = PRODUCTS[index]
                    tip = p.get("url") or p["name"]
                    combo.setItemData(
                        combo.count() - 1,
                        f"{p['group']}\n{tip}",
                        Qt.ItemDataRole.ToolTipRole
                    )

            if combo.count() == 0:
                combo.addItem("– keine Einträge für diese Filter –", None)

            position = combo.findData(previous) if previous is not None else -1
            combo.setCurrentIndex(position if position >= 0 else 0)
            combo.blockSignals(False)

            if combo.currentData() != previous:
                self._changed()

        def _changed(self, *args):
            self.widgetValueHasChanged.emit(self)

        # --- Verknüpfung mit den Filtern -----------------------------

        def postInitialize(self, wrappers):

            if not self._filtering:
                return

            role = self._role()

            if role == P_FILTER_GROUP:
                watch = (P_FILTER_SERVICE, P_FILTER_SOURCE)
            elif role == P_PRODUCT:
                watch = (P_FILTER_SERVICE, P_FILTER_SOURCE, P_FILTER_GROUP)
            else:
                return

            for wrapper in wrappers:
                try:
                    name = wrapper.parameterDefinition().name()
                except Exception:
                    continue
                if name in watch:
                    self._filters[name] = wrapper
                    _connect_wrapper_changed(
                        wrapper, lambda *args: self._fill()
                    )

            self._fill()

        # --- Wert ----------------------------------------------------

        def setValue(self, value):

            index = _as_index(value)

            if index is None:
                return

            position = self._combo.findData(index)

            if position < 0 and self._role() == P_PRODUCT:
                # Gespeichertes Produkt passt nicht zu den Filtern:
                # Filter zurücksetzen, damit es sichtbar wird.
                for wrapper in self._filters.values():
                    try:
                        wrapper.setValue(0)
                    except Exception:
                        pass
                self._fill()
                position = self._combo.findData(index)

            if position >= 0:
                self._combo.setCurrentIndex(position)

        def value(self):
            return self._combo.currentData()


    class CatalogMultiSelectWrapper(WidgetWrapper):

        """Mehrfachauswahl mit dynamischer Filterung; Rückgabe globaler Katalogindizes."""

        def createWidget(self):
            self._filters = {}
            self._selected = []
            self._filtering = self.dialogType == DIALOG_STANDARD
            self._show_selected = False

            container = QWidget()
            layout = QVBoxLayout(container)
            layout.setContentsMargins(0, 0, 0, 0)
            layout.setSpacing(4)

            controls = QHBoxLayout()
            self._only_selected = QCheckBox("Nur ausgewählte anzeigen")
            self._only_selected.toggled.connect(self._toggle_selected_view)
            self._clear_selection = QPushButton("Auswahl aufheben")
            self._clear_selection.setToolTip(
                "Entfernt alle Elemente aus der aktuellen Mehrfachauswahl."
            )
            self._clear_selection.clicked.connect(self._clear_all_selection)
            self._save_selection = QPushButton("Auswahl speichern")
            self._save_selection.clicked.connect(self._save_selection_file)
            self._load_selection = QPushButton("Auswahl laden")
            self._load_selection.clicked.connect(self._load_selection_file)
            controls.addWidget(self._only_selected)
            controls.addWidget(self._save_selection)
            controls.addWidget(self._load_selection)
            controls.addStretch(1)
            controls.addWidget(self._clear_selection)
            layout.addLayout(controls)

            widget = QListWidget()
            widget.setMinimumHeight(145)
            widget.setToolTip(
                "Mehrere Produkte markieren. Einzelne Häkchen können zum "
                "Entfernen deaktiviert werden. Über die Suche lassen sich "
                "weitere Treffer hinzufügen."
            )
            widget.itemChanged.connect(self._changed)
            self._list = widget
            layout.addWidget(widget)
            self._container = container
            self._fill()
            return container

        def _toggle_selected_view(self, checked):
            self._show_selected = bool(checked)
            self._fill()

        def _clear_all_selection(self):
            self._selected = []
            self._fill()
            self.widgetValueHasChanged.emit(self)

        @staticmethod
        def _product_identity(index):
            product = PRODUCTS[index]
            return "|".join(str(product.get(key, "")) for key in ("source", "service", "key", "name"))

        def _save_selection_file(self):
            path, _ = QFileDialog.getSaveFileName(
                self._container, "Produktauswahl speichern", "geodaten_auswahl.json",
                "JSON-Dateien (*.json)"
            )
            if not path:
                return
            payload = {
                "format": 1,
                "products": [self._product_identity(i) for i in self._selected
                             if 0 <= i < len(PRODUCTS)]
            }
            try:
                with open(path, "w", encoding="utf-8") as stream:
                    json.dump(payload, stream, ensure_ascii=False, indent=2)
            except Exception as error:
                from qgis.PyQt.QtWidgets import QMessageBox
                QMessageBox.warning(self._container, "Auswahl speichern", str(error))

        def _load_selection_file(self):
            path, _ = QFileDialog.getOpenFileName(
                self._container, "Produktauswahl laden", "", "JSON-Dateien (*.json)"
            )
            if not path:
                return
            try:
                with open(path, "r", encoding="utf-8") as stream:
                    payload = json.load(stream)
                identities = set(payload.get("products", []))
                loaded = [i for i, product in enumerate(PRODUCTS)
                          if self._product_identity(i) in identities]
                self._selected = sorted(set(self._selected).union(loaded))
                self._fill()
                self.widgetValueHasChanged.emit(self)
            except Exception as error:
                from qgis.PyQt.QtWidgets import QMessageBox
                QMessageBox.warning(self._container, "Auswahl laden", str(error))

        def _role(self):
            return self.parameterDefinition().name()

        def _filter_value(self, name):
            wrapper = self._filters.get(name)
            if wrapper is None:
                return 0
            value = _as_index(wrapper.value())
            return value or 0

        def _items(self):
            # In der Nur-Auswahl-Ansicht alle gewählten Einträge zeigen,
            # unabhängig davon, welche Filter aktuell gesetzt sind.
            if self._show_selected:
                return [
                    (index, PRODUCTS[index]["label"])
                    for index in self._selected
                    if 0 <= index < len(PRODUCTS)
                ]
            service = self._filter_value(P_FILTER_SERVICE)
            source = self._filter_value(P_FILTER_SOURCE)
            group = self._filter_value(P_FILTER_GROUP)
            return [
                (index, p["label"])
                for index, p in enumerate(PRODUCTS)
                if (not self._filtering or
                    product_matches(p, service, source, group))
            ]

        def _fill(self):
            selected = set(self._selected)
            self._list.blockSignals(True)
            self._list.clear()
            for index, label in self._items():
                item = QListWidgetItem(label)
                item.setData(Qt.ItemDataRole.UserRole, index)
                item.setFlags(item.flags() | Qt.ItemFlag.ItemIsUserCheckable)
                item.setCheckState(Qt.CheckState.Checked if index in selected else Qt.CheckState.Unchecked)
                product = PRODUCTS[index]
                item.setToolTip(
                    f"{product['group']}\n{product['source']}\n"
                    f"{product.get('url', '')}"
                )
                self._list.addItem(item)
            if self._list.count() == 0:
                empty_text = (
                    "– noch keine Elemente ausgewählt –"
                    if self._show_selected
                    else "– keine Einträge für diese Filter –"
                )
                item = QListWidgetItem(empty_text)
                item.setFlags(Qt.ItemFlag.NoItemFlags)
                self._list.addItem(item)
            self._list.blockSignals(False)

        def _changed(self, item=None):
            visible_checked = set()
            for row in range(self._list.count()):
                current = self._list.item(row)
                index = current.data(Qt.ItemDataRole.UserRole)
                if index is not None and current.checkState() == Qt.CheckState.Checked:
                    visible_checked.add(int(index))
            visible_indices = {idx for idx, _ in self._items()}
            self._selected = sorted(
                (set(self._selected) - visible_indices) | visible_checked
            )
            self.widgetValueHasChanged.emit(self)

        def addSelection(self, index):
            index = int(index)
            if index not in self._selected:
                self._selected.append(index)
                self._selected.sort()
            self._fill()
            self.widgetValueHasChanged.emit(self)

        def postInitialize(self, wrappers):
            if not self._filtering:
                return
            for wrapper in wrappers:
                try:
                    name = wrapper.parameterDefinition().name()
                except Exception:
                    continue
                if name in (P_FILTER_SERVICE, P_FILTER_SOURCE, P_FILTER_GROUP):
                    self._filters[name] = wrapper
                    _connect_wrapper_changed(
                        wrapper, lambda *args: self._fill()
                    )
            self._fill()

        def setValue(self, value):
            if value is None:
                return
            if not isinstance(value, (list, tuple)):
                value = [value]
            self._selected = sorted({int(v) for v in value if v is not None})
            self._fill()

        def value(self):
            return list(self._selected)


    SEARCH_SYNONYMS = {
        "dgm": "digitales gelaendemodell terrain dtm hoehenmodell",
        "dom": "digitales oberflaechenmodell dsm laser lidar",
        "lidar": "laserscan punktwolke point cloud",
        "hochwasser": "ueberflutung ueberflutungsflaeche hochwassergefahrenkarte hw100 hq100",
        "hq100": "hochwasser ueberflutung ueberschwemmung",
        "hq10": "hochwasser ueberflutung ueberschwemmung",
        "hq50": "hochwasser ueberflutung ueberschwemmung",
        "hqextrem": "hochwasser ueberflutung ueberschwemmung",
        "dgm1": "digitales gelaendemodell hoehenmodell dtm",
        "dgm025": "digitales gelaendemodell hoehenmodell dtm",
        "dom1": "digitales oberflaechenmodell dsm lidar laser",
        "sentinel": "satellit copernicus satellitenbild fernerkundung",
        "copernicus": "sentinel land cover versiegelung vegetation",
        "clc5": "corine land cover landnutzung",
        "lbm": "landbedeckungsmodell land cover",
        "natura2000": "ffh spa vogelschutz schutzgebiet",
        "ffh": "natura2000 lebensraum schutzgebiet",
        "spa": "vogelschutz natura2000 schutzgebiet",
        "biotop": "lebensraum biotopverbund geschuetzte biotope",
        "niederschlag": "regen precipitation radar dwd",
        "temperatur": "klima hitze frost klimadaten",
        "boden": "bodenkunde bodenfunktion erosion geologie",
        "landnutzung": "landbedeckung corine clc5 dlm versiegelung imperviousness",
        "luftbild": "dop orthofoto aerial sentinel satellitenbild",
        "schutzgebiet": "naturschutz ffh natura2000 vogelschutz spa",
        "art": "artenbeobachtung iNaturalist biodiversitaet fauna flora",
        "gewässer": "gewaesser fluss bach wasser hydrologie",
        "gewasser": "gewaesser fluss bach wasser hydrologie",
        "raumordnung": "regionalplan planatlas arok flaechennutzungsplan xplanung",
        "versiegelung": "imperviousness land cover copernicus bodenversiegelung",
        "hoehenmodell": "dgm digitales gelaendemodell dtm relief",
        "oberflaechenmodell": "dom digitales oberflaechenmodell dsm",
        "orthofoto": "luftbild dop aerial orthophoto",
        "gebaeude": "building haus gebaeudeflaeche alkis 3d",
        "adresse": "hausnummer strasse georeferenzierung adressdaten",
        "flurstueck": "flurstück flurkarte alkis kataster parzelle",
        "gemeinde": "verwaltungsgrenze kommune kreis gemeindegrenze",
        "schutz": "naturschutz schutzgebiet natura2000 ffh spa",
        "arten": "art artenbeobachtung biodiversitaet fauna flora inaturalist",
        "artenbeobachtung": "art artenfund biodiversitaet iNaturalist fauna flora",
        "biotopverbund": "biotop lebensraum vernetzung naturschutz",
        "gewaesser": "gewässer fluss bach see hydrologie wasser",
        "grundwasser": "wasserstand hydrogeologie messstelle",
        "bodenkarte": "boden bodenkunde bodenfunktion bodentyp",
        "geologie": "gestein geologischer untergrund rohstoff lgrb bgr",
        "klima": "temperatur niederschlag hitze frost klimadaten dwd",
        "regen": "niederschlag precipitation radar dwd",
        "wald": "forst baum waldbedeckung baumarten forstwirtschaft",
        "landbedeckung": "landnutzung land cover clc5 corine copernicus",
        "strasse": "verkehrsnetz routen weg autobahn bundesstrasse",
        "bahn": "schiene eisenbahn gleis verkehr",
        "hochwassergefahrenkarte": "hochwasser überflutung hq100 hqextrem",
        "iNaturalist": "artenbeobachtung beobachtungen biodiversity species",
    }

    def _search_blob(product):
        service_label = dict(SERVICES).get(product.get("service", ""), "")
        parts = [product.get("label", ""), product.get("name", ""),
                 product.get("group", ""), product.get("source", ""),
                 product.get("key", ""), product.get("url", ""),
                 service_label]
        text = " ".join(str(part) for part in parts).lower()
        for term, aliases in SEARCH_SYNONYMS.items():
            # Synonyme nur bei vollständigen Begriffen aktivieren, nicht bei
            # zufälligen Teiltreffern innerhalb anderer Wörter (z. B. "art" in "Karten").
            if re.search(r"(?<!\w)" + re.escape(term) + r"(?!\w)", text, flags=re.UNICODE):
                text += " " + aliases
        return text


    class CatalogSearchProxy(QSortFilterProxyModel):
        """Filtert den Gesamtkatalog anhand von Namen UND Suchbegriffen."""

        def filterAcceptsRow(self, source_row, source_parent):
            model = self.sourceModel()
            index = model.index(source_row, 0, source_parent)
            blob = model.data(index, Qt.ItemDataRole.UserRole + 1) or ""
            query = (self.filterRegExp().pattern()
                     if hasattr(self, "filterRegExp")
                     else self.filterRegularExpression().pattern())
            terms = [term for term in query.lower().split() if term]
            return all(term in str(blob).lower() for term in terms)


    class CatalogSearchWrapper(WidgetWrapper):
        """Globale Katalogsuche; Treffer lassen sich zuverlässig hinzufügen."""

        def createWidget(self):
            self._wrappers = {}
            container = QWidget()
            outer = QVBoxLayout(container)
            outer.setContentsMargins(0, 0, 0, 0)
            outer.setSpacing(5)

            row = QHBoxLayout()
            row.setContentsMargins(0, 0, 0, 0)
            row.setSpacing(4)
            favorites_row = QHBoxLayout()
            favorites_row.setContentsMargins(0, 0, 0, 0)
            favorites_row.setSpacing(6)

            combo = QComboBox()
            combo.setEditable(True)
            combo.setInsertPolicy(QComboBox.InsertPolicy.NoInsert)
            combo.setMinimumContentsLength(48)
            combo.setSizeAdjustPolicy(QComboBox.SizeAdjustPolicy.AdjustToMinimumContentsLengthWithIcon)
            combo.setMaxVisibleItems(25)
            combo.lineEdit().setPlaceholderText(
                "Alle Dienste suchen … Name, Thema, Kürzel, Anbieter oder Synonym"
            )

            for index, product in enumerate(PRODUCTS):
                suggestion = (
                    f"{product['label']} — {product['group']} — {product['source']}"
                )
                combo.addItem(suggestion, index)
                combo.setItemData(
                    combo.count() - 1, _search_blob(product), Qt.ItemDataRole.UserRole + 1
                )
                combo.setItemData(
                    combo.count() - 1,
                    f"{product['group']}\n{product.get('url', '')}",
                    Qt.ItemDataRole.ToolTipRole
                )

            combo.setCurrentIndex(-1)
            combo.setEditText("")

            proxy = CatalogSearchProxy(combo)
            proxy.setSourceModel(combo.model())
            proxy.setFilterKeyColumn(0)
            proxy.setFilterCaseSensitivity(Qt.CaseSensitivity.CaseInsensitive)
            proxy.setDynamicSortFilter(True)

            completer = QCompleter(proxy, combo)
            completer.setCompletionMode(QCompleter.CompletionMode.PopupCompletion)
            completer.setCaseSensitivity(Qt.CaseSensitivity.CaseInsensitive)
            completer.setCompletionRole(Qt.ItemDataRole.UserRole + 1)
            try:
                completer.setFilterMode(Qt.MatchFlag.MatchContains)
            except Exception:
                pass
            combo.setCompleter(completer)
            combo.lineEdit().textEdited.connect(proxy.setFilterFixedString)

            try:
                completer.activated[QModelIndex].connect(
                    self._select_suggestion_index
                )
            except Exception:
                completer.activated.connect(self._select_suggestion_index)

            add_button = QPushButton("Hinzufügen")
            add_button.setToolTip(
                "Den ersten passenden Suchtreffer zur Mehrfachauswahl hinzufügen."
            )
            add_button.clicked.connect(self._add_current_search_result)
            combo.lineEdit().returnPressed.connect(self._add_current_search_result)

            self._favorite_combo = QComboBox()
            self._favorite_combo.setMinimumContentsLength(14)
            self._favorite_combo.setMaximumWidth(260)
            self._favorite_combo.setSizeAdjustPolicy(QComboBox.SizeAdjustPolicy.AdjustToMinimumContentsLengthWithIcon)
            self._favorite_combo.setToolTip("Favorisierte Datensätze")
            self._favorite_combo.addItem("Favoriten …", None)
            self._favorite_combo.view().setMinimumWidth(220)
            self._favorite_combo.view().setMaximumWidth(320)
            self._refresh_favorites()
            self._favorite_combo.activated.connect(self._add_favorite)

            self._favorite_button = QPushButton("☆ Zu Favoriten")
            self._favorite_button.setToolTip("Aktuellen Suchtreffer als Favorit markieren oder entfernen")
            self._favorite_button.clicked.connect(self._toggle_favorite)

            row.addWidget(combo, 1)
            row.addWidget(add_button)

            favorites_row.addWidget(self._favorite_button)
            favorites_row.addWidget(self._favorite_combo)

            outer.addLayout(row)
            outer.addLayout(favorites_row)

            self._container = container
            self._combo = combo
            self._proxy = proxy
            self._completer = completer
            combo.lineEdit().textEdited.connect(self._update_favorite_status)
            combo.currentIndexChanged.connect(self._update_favorite_status)
            self._update_favorite_status()
            return container

        def _favorite_ids(self):
            return QSettings("OpenAI", "QGISGeodatenDownloader").value("favorites", [], type=list)

        def _refresh_favorites(self):
            if not hasattr(self, "_favorite_combo"):
                return
            self._favorite_combo.blockSignals(True)
            self._favorite_combo.clear()
            self._favorite_combo.addItem("Favoriten …", None)
            favorite_ids = set(self._favorite_ids())
            for index, product in enumerate(PRODUCTS):
                identity = CatalogMultiSelectWrapper._product_identity(index)
                if identity in favorite_ids:
                    self._favorite_combo.addItem(product["name"], index)
            self._favorite_combo.blockSignals(False)

        def _update_favorite_status(self, *args):
            # Die separate Statusanzeige wurde entfernt; Favoriten-Schaltfläche
            # und deren ursprüngliches Verhalten bleiben erhalten.
            index = self._current_product_index()
            if index is None:
                self._favorite_button.setText("☆ Zu Favoriten")
                self._favorite_button.setEnabled(False)
                return

            identity = CatalogMultiSelectWrapper._product_identity(index)
            is_favorite = identity in set(self._favorite_ids())
            self._favorite_button.setEnabled(True)
            if is_favorite:
                self._favorite_button.setText("★ Aus Favoriten entfernen")
            else:
                self._favorite_button.setText("☆ Zu Favoriten hinzufügen")

        def _toggle_favorite(self):
            index = self._current_product_index()
            if index is None:
                return
            identity = CatalogMultiSelectWrapper._product_identity(index)
            favorites = set(self._favorite_ids())
            if identity in favorites:
                favorites.remove(identity)
            else:
                favorites.add(identity)
            QSettings("OpenAI", "QGISGeodatenDownloader").setValue("favorites", sorted(favorites))
            self._refresh_favorites()
            self._update_favorite_status()

        def _add_favorite(self, position):
            index = self._favorite_combo.itemData(position)
            if index is not None:
                self._add_product_to_selection(int(index))

        def _current_product_index(self):
            current = self._combo.currentIndex()
            if current >= 0:
                value = self._combo.itemData(current, Qt.ItemDataRole.UserRole)
                if value is not None:
                    return int(value)
            if self._proxy.rowCount() > 0:
                proxy_index = self._proxy.index(0, 0)
                source_index = self._proxy.mapToSource(proxy_index)
                value = source_index.data(Qt.ItemDataRole.UserRole)
                return int(value) if value is not None else None
            return None

        def postInitialize(self, wrappers):
            for wrapper in wrappers:
                try:
                    name = wrapper.parameterDefinition().name()
                except Exception:
                    continue
                if name in (
                    P_FILTER_SERVICE, P_FILTER_SOURCE, P_FILTER_GROUP, P_PRODUCT
                ):
                    self._wrappers[name] = wrapper

        def _product_index_from_model_index(self, model_index):
            """Löst den Trefferindex unabhängig vom Qt-Proxy-Modell auf."""
            try:
                if not model_index.isValid():
                    return None
                model = model_index.model()
                if model is self._proxy:
                    model_index = self._proxy.mapToSource(model_index)
                value = model_index.data(Qt.ItemDataRole.UserRole)
                if value is not None:
                    return int(value)
            except Exception:
                pass
            return None

        def _select_suggestion_index(self, model_index):
            product_index = self._product_index_from_model_index(model_index)
            if product_index is not None:
                self._add_product_to_selection(product_index)

        def _add_current_search_result(self):
            """Button/Enter: fügt den ersten aktuell passenden Treffer hinzu."""
            # Falls ein konkreter Combo-Eintrag gewählt wurde, hat dieser Vorrang.
            current = self._combo.currentIndex()
            if current >= 0:
                product_index = self._combo.itemData(current, Qt.ItemDataRole.UserRole)
                if product_index is not None:
                    self._add_product_to_selection(int(product_index))
                    return

            # Andernfalls den ersten Treffer der Such-Proxy-Liste verwenden.
            if self._proxy.rowCount() > 0:
                proxy_index = self._proxy.index(0, 0)
                source_index = self._proxy.mapToSource(proxy_index)
                product_index = source_index.data(Qt.ItemDataRole.UserRole)
                if product_index is not None:
                    self._add_product_to_selection(int(product_index))
                    return

        def _add_product_to_selection(self, product_index):
            if product_index < 0 or product_index >= len(PRODUCTS):
                return

            product = PRODUCTS[product_index]
            values = {
                P_FILTER_SERVICE: next(
                    i for i, item in enumerate(SERVICES, start=1)
                    if item[0] == product["service"]
                ),
                P_FILTER_SOURCE: SOURCES.index(product["source"]) + 1,
                P_FILTER_GROUP: GROUPS.index(product["group"]) + 1,
            }

            for name, value in values.items():
                wrapper = self._wrappers.get(name)
                if wrapper is not None:
                    wrapper.setValue(value)

            product_wrapper = self._wrappers.get(P_PRODUCT)
            if product_wrapper is not None:
                product_wrapper.addSelection(product_index)

            self._combo.setCurrentIndex(-1)
            self._combo.setEditText("")
            self._proxy.setFilterFixedString("")
            self.widgetValueHasChanged.emit(self)

        def setValue(self, value):
            if value is not None:
                self._combo.setEditText(str(value))
                self._proxy.setFilterFixedString(str(value))

        def value(self):
            return self._combo.currentText()


def _with_wrapper(param):
    if HAS_WRAPPER:
        param.setMetadata({"widget_wrapper": {"class": CatalogComboWrapper}})
    return param


def _with_search_wrapper(param):
    if HAS_WRAPPER:
        param.setMetadata({"widget_wrapper": {"class": CatalogSearchWrapper}})
    return param


if HAS_QT_CONTROL:
    class _DownloadControlDialog(QDialog):
        """Nicht-modales Fenster zur Steuerung eines laufenden Sammeldownloads."""

        def __init__(self, bridge, products, parent=None):
            super().__init__(parent)
            self.bridge = bridge
            self.products = products
            self.setWindowTitle("Geodaten-Download – Laufsteuerung")
            self.setMinimumSize(760, 420)
            # Kein WindowStaysOnTopHint: das Fenster darf nicht andere
            # QGIS-Dialoge überdecken oder den Eindruck eines Modalfensters
            # erzeugen. Es bleibt ein normales, frei bedienbares Fenster.
            self.setWindowFlags(self.windowFlags() & ~Qt.WindowType.WindowStaysOnTopHint)

            layout = QVBoxLayout(self)
            self.info_label = QLabel(
                "Der Download läuft im Hintergrund. Datensatz auswählen, "
                "um ihn abzubrechen oder erneut zu starten."
            )
            self.info_label.setWordWrap(True)
            layout.addWidget(self.info_label)

            self.table = QTableWidget(len(products), 3, self)
            self.table.setHorizontalHeaderLabels(["Datensatz", "Status", "Meldung"])
            self.table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
            self.table.setSelectionMode(QAbstractItemView.SelectionMode.SingleSelection)
            self.table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
            self.table.verticalHeader().setVisible(False)
            self.table.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeMode.Stretch)
            self.table.horizontalHeader().setSectionResizeMode(1, QHeaderView.ResizeMode.ResizeToContents)
            self.table.horizontalHeader().setSectionResizeMode(2, QHeaderView.ResizeMode.Stretch)
            for row, item in enumerate(products):
                name_item = QTableWidgetItem(str(item.get("label") or item.get("name") or "Datensatz"))
                name_item.setData(Qt.ItemDataRole.UserRole, int(item["index"]))
                self.table.setItem(row, 0, name_item)
                self.table.setItem(row, 1, QTableWidgetItem("wartend"))
                self.table.setItem(row, 2, QTableWidgetItem(""))
            layout.addWidget(self.table)

            buttons = QHBoxLayout()
            self.pause_button = QPushButton("Pausieren")
            self.pause_button.clicked.connect(self._toggle_pause)
            buttons.addWidget(self.pause_button)

            cancel_button = QPushButton("Ausgewählten Datensatz abbrechen")
            cancel_button.clicked.connect(self._cancel_selected)
            buttons.addWidget(cancel_button)

            retry_button = QPushButton("Ausgewählten erneut starten")
            retry_button.clicked.connect(self._retry_selected)
            buttons.addWidget(retry_button)

            hide_button = QPushButton("Fenster schließen")
            hide_button.setToolTip("Schließt nur dieses Fenster; der Download läuft weiter.")
            hide_button.clicked.connect(self.close)
            buttons.addWidget(hide_button)
            layout.addLayout(buttons)

        def _selected_product_index(self):
            row = self.table.currentRow()
            if row < 0 or self.table.item(row, 0) is None:
                return None
            return self.table.item(row, 0).data(Qt.ItemDataRole.UserRole)

        def _toggle_pause(self):
            paused = self.bridge.toggle_pause()
            self.pause_button.setText("Fortsetzen" if paused else "Pausieren")
            self.info_label.setText(
                "Download pausiert. Bereits laufende Netzwerkoperationen werden "
                "am nächsten Kontrollpunkt angehalten." if paused else
                "Download läuft weiter."
            )

        def _cancel_selected(self):
            index = self._selected_product_index()
            if index is None:
                self.info_label.setText("Bitte zuerst einen Datensatz auswählen.")
                return
            self.bridge.request_cancel(index)
            self.info_label.setText("Abbruch vorgemerkt; der Datensatz stoppt am nächsten Kontrollpunkt.")

        def _retry_selected(self):
            index = self._selected_product_index()
            if index is None:
                self.info_label.setText("Bitte zuerst einen Datensatz auswählen.")
                return
            status = self.table.item(self.table.currentRow(), 1).text().lower()
            if status not in ("fehlgeschlagen", "abgebrochen"):
                self.info_label.setText("Erneut starten ist nur für fehlgeschlagene oder abgebrochene Datensätze vorgesehen.")
                return
            self.bridge.request_retry(index)
            self.info_label.setText("Datensatz wurde zur erneuten Verarbeitung vorgemerkt.")

        def update_rows(self, statuses, paused):
            for row in range(self.table.rowCount()):
                index = self.table.item(row, 0).data(Qt.ItemDataRole.UserRole)
                item = statuses.get(str(index), {})
                self.table.item(row, 1).setText(str(item.get("status", "wartend")))
                self.table.item(row, 2).setText(str(item.get("message", "")))
            self.pause_button.setText("Fortsetzen" if paused else "Pausieren")

        def closeEvent(self, event):
            # Das Fenster darf regulär geschlossen werden. Der Bridge-/
            # Processing-Lauf bleibt unabhängig davon aktiv.
            event.accept()


    class _DownloadControlBridge(QObject):
        """Thread-sichere Verbindung zwischen Processing-Worker und QGIS-GUI."""
        show_requested = pyqtSignal(object)
        status_changed = pyqtSignal(object)
        close_requested = pyqtSignal()

        def __init__(self, products):
            super().__init__()
            self._lock = threading.RLock()
            self._pause = False
            self._cancel = set()
            self._retry = []
            self._dialog = None
            self._products = products
            self.show_requested.connect(self._show_dialog, Qt.ConnectionType.QueuedConnection)
            self.status_changed.connect(self._refresh_dialog, Qt.ConnectionType.QueuedConnection)
            self.close_requested.connect(self._close_dialog, Qt.ConnectionType.QueuedConnection)

        def show(self):
            app = QApplication.instance()
            if app is None:
                return False
            # Die Instanz wird vom Processing-Thread in den GUI-Thread verschoben.
            try:
                self.moveToThread(app.thread())
            except Exception:
                pass
            self.show_requested.emit(self._products)
            return True

        @pyqtSlot(object)
        def _show_dialog(self, products):
            if self._dialog is None:
                self._dialog = _DownloadControlDialog(self, products)
            self._dialog.show()
            self._dialog.raise_()
            self._dialog.activateWindow()

        @pyqtSlot(object)
        def _refresh_dialog(self, payload):
            if self._dialog is not None:
                self._dialog.update_rows(payload.get("datasets", {}), payload.get("paused", False))

        @pyqtSlot()
        def _close_dialog(self):
            if self._dialog is not None:
                self._dialog.close()
                self._dialog.deleteLater()
                self._dialog = None

        def toggle_pause(self):
            with self._lock:
                self._pause = not self._pause
                return self._pause

        def request_cancel(self, index):
            with self._lock:
                self._cancel.add(int(index))

        def consume_cancel(self, index):
            with self._lock:
                if int(index) in self._cancel:
                    self._cancel.discard(int(index))
                    return True
                return False

        def request_retry(self, index):
            with self._lock:
                self._retry.append(int(index))

        def consume_retries(self):
            with self._lock:
                values = list(self._retry)
                self._retry.clear()
                return values

        def snapshot(self):
            with self._lock:
                return {"pause": self._pause, "cancel": set(self._cancel)}

        def update_status(self, statuses, paused):
            self.status_changed.emit({"datasets": dict(statuses), "paused": bool(paused)})

        def close(self):
            self.close_requested.emit()


# ============================================================
# ALGORITHMUS
# ============================================================

class ProductDownloadCancelled(Exception):
    """Abbruch nur des aktuell bearbeiteten Produkts."""


class LGLGeodatenDownload(QgsProcessingAlgorithm):

    INPUT = P_INPUT
    SEARCH = P_SEARCH
    FILTER_SERVICE = P_FILTER_SERVICE
    FILTER_SOURCE = P_FILTER_SOURCE
    FILTER_GROUP = P_FILTER_GROUP
    PRODUCT = P_PRODUCT
    OUTPUT_STRUCTURE = P_OUTPUT_STRUCTURE
    COMBINED_GPKG = P_COMBINED_GPKG
    OUTPUT_FOLDER = "OUTPUT_FOLDER"
    CLIP_MODE = "CLIP_MODE"
    VECTOR_CLIP = "VECTOR_CLIP"
    LAYER_FILTER = "LAYER_FILTER"
    WMS_MODE = "WMS_MODE"
    WMS_RES = "WMS_RES"
    OUTPUT = "OUTPUT"
    ADD_TO_PROJECT = "ADD_TO_PROJECT"
    DELETE_TILES = "DELETE_TILES"
    ALKIS_FORMAT = "ALKIS_FORMAT"
    ALKIS_GEMARKUNGEN = "ALKIS_GEMARKUNGEN"
    INAT_DATE_FROM = "INAT_DATE_FROM"
    INAT_DATE_TO = "INAT_DATE_TO"
    INAT_MONTH = "INAT_MONTH"
    INAT_YEAR = "INAT_YEAR"
    INAT_AUTO_SYMBOLIZE = "INAT_AUTO_SYMBOLIZE"
    INAT_GROUPS = "INAT_GROUPS"
    UTM32_TILE_IDS = "UTM32_TILE_IDS"

    # Versatz des 2-km-Kachelrasters. Dokumentiert: Kennung = linke
    # untere Ecke in km (x ungerade, y gerade) -> Versatz 1000 m.
    # Wird zur Laufzeit an einer Kachel überprüft (calibrate_offsets).
    DEFAULT_OFFSET = 1000
    x_offset = DEFAULT_OFFSET
    y_offset = DEFAULT_OFFSET

    # WFS mit den ALKIS-Gemarkungsgrenzen (nur zur Ermittlung der
    # Gemarkungen im Untersuchungsgebiet; Layer per GetCapabilities)
    GEMARKUNG_WFS = (
        "https://owsproxy.lgl-bw.de/owsproxy/wfs/"
        "WFS_LGL-BW_ALKIS_VGr_KatGr_E"
        "?SERVICE=WFS&VERSION=2.0.0&REQUEST=GetCapabilities"
    )

    USER_AGENT = "QGIS-OpenData-Downloader-BW/3.5.4"

    # Dateien, die in diesem Lauf erzeugt wurden (für das Löschen)
    temp_files = None
    download_manifest = None

    # Layer, die nach Abschluss geladen werden
    load_layers = None
    force_load = False

    TARGET_CRS = "EPSG:25832"

    CUSTOMER_GROUP = "keine-angabe"

    # Obergrenze Kantenlänge WMS-Export (Pixel)
    MAX_WMS_PIXELS = 30000

    # --------------------------------------------------------
    # METADATEN
    # --------------------------------------------------------

    def name(self):
        return "geodaten_download_V3_2"

    def displayName(self):
        return "OpenData Downloader BW"

    def group(self):
        return "Geodaten Download BW / überregional"

    def groupId(self):
        return "lgl_geodaten"

    def shortHelpString(self):

        return f"""
        Lädt Geodaten des LGL, der LUBW sowie ergänzender Fachbehörden für ein Untersuchungsgebiet.
        Katalog: {len(PRODUCTS)} Produkte und Dienste (LGL, LUBW, FVA, BKG, BfN, BfG, DWD, iNaturalist).

        Auswahl und Sammeldownload:
        - Die globale Suche oberhalb von Filter 1 durchsucht Namen, Themen,
          Anbieter, Dienstart, URL, Kürzel und hinterlegte Synonyme.
        - Ein ausgewählter Suchtreffer setzt Dienstart, Anbieter und
          Themengruppe und fügt das Produkt zur Mehrfachauswahl hinzu.
        - Die Produktliste erlaubt mehrere gleichzeitige Auswahlen.
        - Die ausgewählten Produkte werden nacheinander abgearbeitet.
          Ein fehlgeschlagenes Produkt stoppt den Sammeldownload nicht;
          Fehler werden protokolliert und die übrigen Produkte fortgesetzt.
        - GET-Anfragen verwenden automatische Wiederholungen bei typischen
          Server-/Netzwerkfehlern (429, 500, 502, 503, 504).
        - Ausgabeordner können nach Anbieter und/oder Themengruppe sortiert
          werden. Ein JSON-Manifest dokumentiert Quelle, URL, Zeitstempel,
          Auswahlgebiet und erzeugte Dateien.
        Die bisherigen Filter bleiben erhalten; zusätzliche Filter für
        Datenauflösung, Maßstab oder Dateigröße werden bewusst nicht ergänzt.

        Dienstarten:
        - WFS: Objekte im Gebiet als GeoPackage (alle Objektarten des
          Dienstes oder per Layerfilter ausgewählte).
        - WMS: Kartenbild als GeoTIFF (Auflösung wählbar) und/oder
          Live-Layer. WMS nur für Themen, zu denen es keinen WFS gibt.
        - Download: LGL Open GeoData (Kacheln: DGM, DOM, nDOM, DOP,
          DTK, LoD1/LoD2; landesweite Dateien; ALKIS je Gemarkung) sowie
          iNaturalist-Beobachtungen über die API.
        - Ergänzend: FVA-WMS, LGRB-WFS/WMS (Erdbeben, Bodenfunktionen,
          Geologie und Bodenerosion), BKG-WFS (CLC5 2015/2018/2021,
          DLM250/DLM1000), BfN-Schutzgebiete (WFS), BfG-Gewässernetz
          (ArcGIS REST), DWD-Niederschlagsradar (WMS) und iNaturalist
          (API-Import als GeoPackage). Die FVA meldet zeitweise
          technische Nichtverfügbarkeit einzelner Geodatendienste.
        - Geoportal Raumordnung BW bietet datensatz- und regionsbezogene
          Dienst-URLs, die im Portal recherchiert werden müssen. Da die
          URLs je Plan/Region variieren, werden keine pauschalen Endpunkte
          erfunden. BKG LBM-DE2024 und Copernicus-Produkte benötigen teils
          große Flächendownloads bzw. Anmeldung/API-Zugriff und sind deshalb
          weiterhin über die offiziellen Portale dokumentiert.

        Weitere offizielle Datenportale / APIs:
        Einige Portale (z. B. BGR, UBA, Thünen, Copernicus, E-OBS und
        Raumordnung BW) verwenden dynamische Produktkataloge, Token/Login
        oder regionenabhängige Dienst-URLs. Sie sind deshalb als verifizierte
        Einstiegspunkte dokumentiert und werden nicht als vermeintlich
        funktionierende Direktdownloads ausgegeben. Copernicus CLMS-API
        erfordert einen API-Zugang; Raumordnungsdienste müssen je Region bzw.
        Plan aus dem Portal übernommen werden.
        {chr(10).join(name + ': ' + url for name, url in EXTERNAL_DATA_PORTALS.items())}

        Räumliche Begrenzung:
        0 = Layerausdehnung (Rechteck)
        1 = Tatsächliche Features (Polygonmaske)

        Raster: berührende Kacheln werden zu einem GeoTIFF
        zusammengeführt, getrennte Gruppen ergeben je ein GeoTIFF.
        DTK-Kacheln werden je Kartenvariante zusammengeführt.

        Sammeldownload: Einzelergebnisse bleiben je Produkt getrennt.
        Optional kann zusätzlich ein gemeinsames GeoPackage erstellt werden;
        dabei bleiben unterschiedliche Vektorlayer als getrennte Tabellen
        erhalten. Das Manifest download_manifest.json listet Ergebnisse.

        ALKIS: Gemarkungen werden automatisch ermittelt oder manuell
        eingetragen, z. B. 088355_Ringingen (auch Download-Link).

        CRS: EPSG:25832

        Datenquellen: LGL, LUBW, FVA, LGRB, BKG, BfN, BfG, DWD und iNaturalist;
        jeweilige Nutzungs- und Quellenhinweise der Anbieter beachten.
        """

    # --------------------------------------------------------
    # PARAMETER
    # --------------------------------------------------------

    def initAlgorithm(self, config=None):

        self.addParameter(
            QgsProcessingParameterVectorLayer(
                self.INPUT,
                "Quelllayer (Untersuchungsgebiet; optional bei gezielter KM-Kachelsuche)",
                types=[Qgis.ProcessingSourceType.VectorPolygon],
                optional=True
            )
        )

        self.addParameter(_with_search_wrapper(
            QgsProcessingParameterString(
                self.SEARCH,
                "Dienste suchen (automatische Vervollständigung)",
                defaultValue="",
                optional=True
            )
        ))

        self.addParameter(_with_wrapper(
            QgsProcessingParameterEnum(
                self.FILTER_SERVICE,
                "Filter 1: Dienstart",
                options=SERVICE_FILTER_OPTIONS,
                defaultValue=0
            )
        ))

        self.addParameter(_with_wrapper(
            QgsProcessingParameterEnum(
                self.FILTER_SOURCE,
                "Filter 2: Anbieter",
                options=SOURCE_FILTER_OPTIONS,
                defaultValue=0
            )
        ))

        self.addParameter(_with_wrapper(
            QgsProcessingParameterEnum(
                self.FILTER_GROUP,
                "Filter 3: Themengruppe",
                options=GROUP_FILTER_OPTIONS,
                defaultValue=0
            )
        ))

        product_parameter = QgsProcessingParameterEnum(
            self.PRODUCT,
            "Produkte / Dienste (Mehrfachauswahl)",
            options=[p["label"] for p in PRODUCTS],
            allowMultiple=True,
            defaultValue=[]
        )
        if HAS_WRAPPER:
            product_parameter.setMetadata({"widget_wrapper": {"class": CatalogMultiSelectWrapper}})
        self.addParameter(product_parameter)

        self.addParameter(
            QgsProcessingParameterEnum(
                self.OUTPUT_STRUCTURE,
                "Ausgabeordner strukturieren nach",
                options=["Ein Ordner", "Anbieter", "Themengruppe", "Anbieter und Themengruppe"],
                defaultValue=3
            )
        )

        self.addParameter(
            QgsProcessingParameterBoolean(
                self.COMBINED_GPKG,
                "Zusätzlich ein gemeinsames GeoPackage für alle Vektorergebnisse erstellen",
                defaultValue=False
            )
        )

        self.addParameter(
            QgsProcessingParameterEnum(
                self.CLIP_MODE,
                "Räumliche Begrenzung",
                options=[
                    "Layerausdehnung (Rechteck)",
                    "Tatsächliche Features (Polygonmaske)"
                ],
                defaultValue=1
            )
        )

        self.addParameter(
            QgsProcessingParameterFile(
                self.OUTPUT_FOLDER,
                "Ausgabeordner",
                behavior=Qgis.ProcessingFileParameterBehavior.Folder
            )
        )

        self.addParameter(
            QgsProcessingParameterBoolean(
                self.VECTOR_CLIP,
                "Vektordaten an der Gebietsgrenze zuschneiden "
                "(aus: ganze Objekte, die das Gebiet schneiden)",
                defaultValue=True
            )
        )

        self.addParameter(
            QgsProcessingParameterString(
                self.LAYER_FILTER,
                "Nur WFS/WMS: Layerfilter (optional, Teile von Layernamen "
                "oder -titeln, kommagetrennt; leer = alle)",
                optional=True
            )
        )

        self.addParameter(
            QgsProcessingParameterEnum(
                self.WMS_MODE,
                "Nur WMS: Ausgabe",
                options=[
                    "GeoTIFF des Gebiets exportieren",
                    "Nur als WMS-Layer zum Projekt hinzufügen",
                    "Beides"
                ],
                defaultValue=0
            )
        )

        self.addParameter(
            QgsProcessingParameterNumber(
                self.WMS_RES,
                "Nur WMS: Auflösung GeoTIFF in m/Pixel "
                "(0 = Vorgabe des Dienstes)",
                type=Qgis.ProcessingNumberParameterType.Double,
                minValue=0.0,
                defaultValue=0.0
            )
        )

        self.addParameter(
            QgsProcessingParameterEnum(
                self.ALKIS_FORMAT,
                "Nur ALKIS-Download: Datenformat der Gemarkungs-Downloads",
                options=["NAS (XML)", "Shape"],
                defaultValue=0
            )
        )

        self.addParameter(
            QgsProcessingParameterString(
                self.ALKIS_GEMARKUNGEN,
                "Nur ALKIS-Download: Gemarkungen manuell (optional, sonst "
                "automatisch). Eine pro Zeile, z. B. 088355_Ringingen "
                "oder Download-Link",
                multiLine=True,
                optional=True
            )
        )

        self.addParameter(
            QgsProcessingParameterBoolean(
                self.DELETE_TILES,
                "Einzelkacheln/Downloads nach der Verarbeitung löschen "
                "(ZIP und entpackte Dateien)",
                defaultValue=True
            )
        )

        self.addParameter(
            QgsProcessingParameterBoolean(
                self.ADD_TO_PROJECT,
                "Ergebnis zum Projekt hinzufügen",
                defaultValue=True
            )
        )

        self.addParameter(QgsProcessingParameterString(
            self.UTM32_TILE_IDS,
            "KM-Kachelsuche: INSPIRE 1km/5km/10km/20kmE…N… (EPSG:3035) oder LGL-UTM32-Kennung (eine pro Zeile)",
            defaultValue="", multiLine=True, optional=True
        ))
        # iNaturalist-Filter: werden im Tab "Erweitert" nur eingeblendet,
        # wenn mindestens ein iNaturalist-Produkt ausgewählt ist.
        self.addParameter(QgsProcessingParameterDateTime(
            self.INAT_DATE_FROM,
            "iNaturalist: Beobachtungsdatum von (optional)",
            type=Qgis.ProcessingDateTimeParameterDataType.Date,
            optional=True
        ))
        self.addParameter(QgsProcessingParameterDateTime(
            self.INAT_DATE_TO,
            "iNaturalist: Beobachtungsdatum bis (optional)",
            type=Qgis.ProcessingDateTimeParameterDataType.Date,
            optional=True
        ))
        month_parameter = QgsProcessingParameterString(
            self.INAT_MONTH,
            "iNaturalist: Beobachtungsmonate (Mehrfachauswahl möglich)",
            defaultValue="", optional=True
        )
        if HAS_WRAPPER:
            month_parameter.setMetadata({"widget_wrapper": {"class": InatMonthMultiSelectWrapper}})
        self.addParameter(month_parameter)
        self.addParameter(QgsProcessingParameterString(
            self.INAT_YEAR,
            "iNaturalist: Jahr zum Monatsfilter (optional; leer = alle Jahre)",
            defaultValue="", optional=True
        ))
        group_parameter = QgsProcessingParameterString(
            self.INAT_GROUPS,
            "iNaturalist: Artgruppen (Mehrfachauswahl; leer = alle)",
            defaultValue="", optional=True
        )
        if HAS_WRAPPER:
            group_parameter.setMetadata({"widget_wrapper": {"class": InatGroupMultiSelectWrapper}})
        self.addParameter(group_parameter)
        self.addParameter(QgsProcessingParameterBoolean(
            self.INAT_AUTO_SYMBOLIZE,
            "iNaturalist automatisch symbolisieren",
            defaultValue=False
        ))

        self.addOutput(
            QgsProcessingOutputString(
                self.OUTPUT,
                "Ausgabedateien"
            )
        )

    # --------------------------------------------------------
    # HILFSFUNKTIONEN
    # --------------------------------------------------------

    def new_session(self):

        session = requests.Session()
        session.headers.update({"User-Agent": self.USER_AGENT})
        retry_options = dict(
            total=4, connect=4, read=4, status=4,
            backoff_factor=0.8,
            status_forcelist=(429, 500, 502, 503, 504),
            respect_retry_after_header=True
        )
        try:
            retry = Retry(
                **retry_options,
                allowed_methods=frozenset(["GET", "HEAD"])
            )
        except TypeError:  # Kompatibilität mit älteren urllib3-Versionen in QGIS
            retry = Retry(
                **retry_options,
                method_whitelist=frozenset(["GET", "HEAD"])
            )
        adapter = HTTPAdapter(max_retries=retry, pool_connections=8, pool_maxsize=8)
        session.mount("https://", adapter)
        session.mount("http://", adapter)
        return session

    def queue_layer(self, layer, name, group):

        """Layer mit Anbieter-/Themengruppe vormerken; QGIS-Layerbaum bleibt übersichtlich."""

        if self.load_layers is not None and layer is not None:
            product = getattr(self, "_active_product", {}) or {}
            source = product.get("source", "Daten")
            theme = product.get("group", group or "Weitere Daten")
            # Ein konsistenter Gruppenname je Anbieter und Thema; bestehende
            # Datenablage und Processing-Parameter bleiben davon unberührt.
            group_name = f"{source} – {theme}"
            _inat_debug_log(
                f"queue_layer: name={name!r}; source={source!r}; theme={theme!r}; "
                f"layer_type={type(layer).__name__}; valid={layer.isValid() if isinstance(layer, QgsVectorLayer) else 'n/a'}"
            ) if source == "iNaturalist" else None
            if isinstance(layer, QgsVectorLayer) and layer.isValid():
                # Thematische Sonderdarstellungen bleiben erhalten.
                if theme != "Landnutzung" and group != "Landnutzung":
                    if source == "iNaturalist":
                        if getattr(self, "inat_auto_symbolize", False):
                            _inat_debug_log("queue_layer: vor iNaturalist-Symbolisierung")
                            self.style_inaturalist_layer(layer)
                            _inat_debug_log("queue_layer: nach iNaturalist-Symbolisierung")
                        else:
                            # Standardmäßig neutrale einfache Punktdarstellung.
                            self.style_default_vector_layer(layer)
                    else:
                        self.style_default_vector_layer(layer)
            if source == "iNaturalist":
                _inat_debug_log("queue_layer: vor append load_layers")
            self.load_layers.append((layer, name, group_name))
            if source == "iNaturalist":
                _inat_debug_log("queue_layer: nach append load_layers")

    def style_default_vector_layer(self, layer):
        """Einheitliche, zurückhaltende Standarddarstellung für Vektorlayer.

        Vorhandene thematische Sonderdarstellungen (insbesondere Landnutzung)
        haben Vorrang und werden nicht überschrieben.
        """
        try:
            if not layer or not layer.isValid() or layer.geometryType() == Qgis.GeometryType.Unknown:
                return
            if layer.name().lower().startswith("landnutzung"):
                return
            # Anbieter-/Themenfarbe stabil aus Layernamen ableiten.
            seed = sum(ord(ch) for ch in layer.name()) % 360
            color = QColor.fromHsv(seed, 125, 205)
            if layer.geometryType() == Qgis.GeometryType.Polygon:
                symbol = QgsFillSymbol.createSimple({
                    "color": f"{color.red()},{color.green()},{color.blue()},90",
                    "outline_color": f"{color.darker(145).red()},{color.darker(145).green()},{color.darker(145).blue()},255",
                    "outline_width": "0.18"
                })
            elif layer.geometryType() == Qgis.GeometryType.Line:
                symbol = QgsLineSymbol.createSimple({
                    "line_color": color.name(), "line_width": "0.45"
                })
            elif layer.geometryType() == Qgis.GeometryType.Point:
                symbol = QgsMarkerSymbol.createSimple({
                    "name": "circle", "color": color.name(),
                    "outline_color": "55,55,55,255", "size": "1.8"
                })
            else:
                return
            layer.setRenderer(QgsSingleSymbolRenderer(symbol))
            layer.triggerRepaint()
        except Exception:
            # Styling darf den eigentlichen Download niemals verhindern.
            return

    def style_inaturalist_layer(self, layer):
        """Kategorisierte iNaturalist-SVG-Symbolik; rote Kontur für RL 0-3.

        Verwendet getrennt erzeugte Symbol-Layer statt Symbol-Layer aus einem
        temporären Symbol zu klonen. Das reduziert native Qt/QGIS-Risiken.
        Die rote Kontur wird nur bei einer expliziten deutschen RL-Kategorie
        0 bis 3 gesetzt; IUCN-Status werden nicht umgedeutet.
        """
        try:
            if not layer or not layer.isValid() or layer.geometryType() != Qgis.GeometryType.Point:
                return
            if layer.fields().indexFromName("symbol_group") < 0:
                return
            root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
            icon_dir = os.path.join(root, "assets", "inaturalist")
            icons = {
                "Mammalia": ("saeugetiere.svg", "Säugetiere"),
                "Aves": ("voegel.svg", "Vögel"),
                "Reptilia": ("reptilien.svg", "Reptilien"),
                "Amphibia": ("amphibien.svg", "Amphibien"),
                "Actinopterygii": ("fische.svg", "Fische"),
                "Insecta": ("insekten.svg", "Insekten"),
                "Arachnida": ("spinnentiere.svg", "Spinnentiere"),
                "Plantae": ("pflanzen.svg", "Pflanzen"),
                "Fungi": ("pilze.svg", "Pilze"),
                "Mollusca": ("weichtiere.svg", "Weichtiere"),
                "Animalia": ("sonstige_tiere.svg", "Sonstige Tiere"),
            }
            present = sorted({
                str(f["iconic_taxon_name"] or "Sonstige")
                for f in layer.getFeatures()
                if f["iconic_taxon_name"] is not None
            }) if layer.fields().indexFromName("iconic_taxon_name") >= 0 else []
            categories = []
            for taxon_group in present:
                filename, label = icons.get(taxon_group, ("sonstige_tiere.svg", taxon_group or "Sonstige"))
                svg_path = os.path.join(icon_dir, filename)
                if not os.path.isfile(svg_path):
                    continue

                normal = QgsMarkerSymbol()
                normal.deleteSymbolLayer(0)
                normal_svg = QgsSvgMarkerSymbolLayer(svg_path)
                normal_svg.setSize(5.8 if taxon_group != "Animalia" else 5.2)
                normal.appendSymbolLayer(normal_svg)
                categories.append(QgsRendererCategory(taxon_group, normal, label))

                # Zweite Kategorie für ausdrücklich zugeordnete deutsche RL 0-3.
                threatened = QgsMarkerSymbol()
                threatened.deleteSymbolLayer(0)
                ring = QgsSimpleMarkerSymbolLayer()
                ring.setShape(Qgis.MarkerShape.Circle)
                ring.setSize(7.4)
                ring.setFillColor(QColor(255, 255, 255, 0))
                ring.setStrokeColor(QColor(220, 25, 35, 255))
                ring.setStrokeWidth(0.65)
                threatened.appendSymbolLayer(ring)
                threatened_svg = QgsSvgMarkerSymbolLayer(svg_path)
                threatened_svg.setSize(5.5)
                threatened.appendSymbolLayer(threatened_svg)
                categories.append(QgsRendererCategory(taxon_group + "|RL0-3", threatened, label + " – Rote Liste 0–3"))

            if categories:
                layer.setRenderer(QgsCategorizedSymbolRenderer("symbol_group", categories))
                layer.triggerRepaint()
        except Exception as error:
            _inat_debug_log(f"iNaturalist-Symbolisierung: {type(error).__name__}: {error}")
            # Ein Darstellungsfehler darf den Download nicht verhindern.
            return

    def load_queued_layers(self, context, feedback):

        for layer, name, group in self.load_layers or []:

            if not layer.isValid():
                feedback.pushWarning(f"Layer ungültig, nicht geladen: {name}")
                continue

            context.temporaryLayerStore().addMapLayer(layer)

            details = QgsProcessingContext.LayerDetails(
                name, context.project(), name
            )

            try:
                details.groupName = group
            except Exception:
                pass

            # QGIS 3.32+: höhere Sortierschlüssel werden oberhalb bereits
            # vorhandener Layer eingefügt. So liegen neue Ergebnisse auch
            # über vorhandenen Hintergrundkarten.
            try:
                details.layerSortKey = 1000
            except Exception:
                pass

            context.addLayerToLoadOnCompletion(layer.id(), details)

    def add_vector_outputs(self, gpkg, group):

        _inat_debug_log(f"add_vector_outputs: START; group={group!r}; gpkg={gpkg!r}") if group == "iNaturalist" else None
        try:
            _inat_debug_log("add_vector_outputs: vor gdal.OpenEx") if group == "iNaturalist" else None
            dataset = gdal.OpenEx(gpkg, gdal.OF_VECTOR)
            _inat_debug_log(f"add_vector_outputs: OpenEx-Ergebnis={'None' if dataset is None else 'Dataset'}") if group == "iNaturalist" else None
            names = [
                dataset.GetLayer(i).GetName()
                for i in range(dataset.GetLayerCount())
            ] if dataset is not None else []
            _inat_debug_log(f"add_vector_outputs: Layernamen={names!r}") if group == "iNaturalist" else None
            dataset = None
        except Exception as exc:
            _inat_debug_log(f"add_vector_outputs: GDAL-Ausnahme: {type(exc).__name__}: {exc}") if group == "iNaturalist" else None
            names = []

        for name in names:
            _inat_debug_log(f"add_vector_outputs: vor QgsVectorLayer; name={name!r}") if group == "iNaturalist" else None
            layer = QgsVectorLayer(f"{gpkg}|layername={name}", name, "ogr")
            _inat_debug_log(f"add_vector_outputs: QgsVectorLayer erstellt; valid={layer.isValid()}; provider={layer.providerType()!r}") if group == "iNaturalist" else None
            if group == "Landnutzung":
                self.style_landnutzung_layer(layer)
            _inat_debug_log("add_vector_outputs: vor queue_layer") if group == "iNaturalist" else None
            self.queue_layer(layer, name, group)
            _inat_debug_log("add_vector_outputs: nach queue_layer") if group == "iNaturalist" else None
        _inat_debug_log("add_vector_outputs: ENDE") if group == "iNaturalist" else None

    def style_landnutzung_layer(self, layer):

        """Kategorisierte Darstellung der zusammengeführten Landnutzung."""
        field_name = "NUTZUNG_TYP"
        field_index = layer.fields().indexFromName(field_name)
        if field_index < 0:
            return

        values = sorted({
            str(feature[field_name])
            for feature in layer.getFeatures()
            if feature[field_name] is not None and str(feature[field_name])
        })
        if not values:
            return

        categories = []
        for index, value in enumerate(values):
            color = QColor.fromHsv((index * 137) % 360, 150, 225)
            symbol = QgsFillSymbol.createSimple({
                "color": color.name(),
                "outline_color": "75,75,75,255",
                "outline_width": "0.10"
            })
            categories.append(
                QgsRendererCategory(value, symbol, value)
            )

        layer.setRenderer(
            QgsCategorizedSymbolRenderer(field_name, categories)
        )
        layer.triggerRepaint()

    def merge_landnutzung_layers(self, gpkg, feedback):

        """Führt die Teil-Shapefiles der LGL-Landnutzung in einen
        Polygonlayer zusammen. Die Herkunftsklasse bleibt in NUTZUNG_TYP
        erhalten und wird anschließend für die Kategorisierung genutzt."""

        source = ogr.Open(gpkg, 0)
        if source is None or source.GetLayerCount() == 0:
            raise QgsProcessingException(
                "Landnutzung: Das GeoPackage enthält keine Eingabelayer."
            )

        temp_path = gpkg[:-5] + "_zusammengefuehrt.gpkg"
        try:
            if os.path.exists(temp_path):
                os.remove(temp_path)

            driver = ogr.GetDriverByName("GPKG")
            target_ds = driver.CreateDataSource(temp_path)
            if target_ds is None:
                raise QgsProcessingException(
                    "Landnutzung: Zusammenführungs-GeoPackage konnte "
                    "nicht erstellt werden."
                )

            first_layer = source.GetLayer(0)
            srs = first_layer.GetSpatialRef()
            target = target_ds.CreateLayer(
                "Landnutzung", srs, ogr.wkbMultiPolygon
            )

            # Gemeinsames Feldschema aus allen Teil-Layern bilden.
            field_defs = {}
            for layer_index in range(source.GetLayerCount()):
                src_layer = source.GetLayer(layer_index)
                for field_index in range(src_layer.GetLayerDefn().GetFieldCount()):
                    definition = src_layer.GetLayerDefn().GetFieldDefn(field_index)
                    field_name = definition.GetName()
                    if field_name.upper() == "NUTZUNG_TYP":
                        continue
                    if field_name not in field_defs:
                        copied = ogr.FieldDefn(field_name, definition.GetType())
                        copied.SetWidth(definition.GetWidth())
                        copied.SetPrecision(definition.GetPrecision())
                        field_defs[field_name] = copied

            for definition in field_defs.values():
                target.CreateField(definition)
            target.CreateField(ogr.FieldDefn("NUTZUNG_TYP", ogr.OFTString))

            target_defn = target.GetLayerDefn()
            target_field_names = [
                target_defn.GetFieldDefn(i).GetName()
                for i in range(target_defn.GetFieldCount())
            ]
            total_written = 0

            for layer_index in range(source.GetLayerCount()):
                self._check_product_control(feedback)
                if feedback.isCanceled():
                    raise QgsProcessingException(
                        "Landnutzungs-Zusammenführung abgebrochen."
                    )
                src_layer = source.GetLayer(layer_index)
                src_defn = src_layer.GetLayerDefn()
                category = src_layer.GetName()
                feedback.pushInfo(
                    f"Landnutzung zusammenführen: {category}"
                )
                src_field_indices = [
                    (i, src_defn.GetFieldDefn(i).GetName())
                    for i in range(src_defn.GetFieldCount())
                ]

                src_layer.ResetReading()
                for src_feature in src_layer:
                    geom = src_feature.GetGeometryRef()
                    if geom is None:
                        continue
                    raw_geom_type = int(geom.GetGeometryType())
                    # GDAL-Python stellt das alte C-Makro wkbFlatten nicht
                    # in allen Builds bereit. GT_Flatten ist die offizielle
                    # Python-Bindung; QgsWkbTypes dient als kompatibler
                    # Fallback für QGIS/GDAL-Pakete mit abweichenden Bindings.
                    ogr_flatten = getattr(ogr, "GT_Flatten", None)
                    if callable(ogr_flatten):
                        geom_type = int(ogr_flatten(raw_geom_type))
                    else:
                        geom_type = int(QgsWkbTypes.flatType(raw_geom_type))
                    if geom_type not in (ogr.wkbPolygon, ogr.wkbMultiPolygon):
                        raise QgsProcessingException(
                            "Landnutzung enthält unerwartet Nicht-Polygon-"
                            f"Geometrien im Layer {category}."
                        )

                    out_feature = ogr.Feature(target_defn)
                    for source_index, field_name in src_field_indices:
                        if (field_name in target_field_names
                                and src_feature.IsFieldSet(source_index)):
                            out_feature.SetField(
                                field_name, src_feature.GetField(source_index)
                            )
                    out_feature.SetField("NUTZUNG_TYP", category)

                    out_geom = geom.Clone()
                    if geom_type == ogr.wkbPolygon:
                        multi = ogr.Geometry(ogr.wkbMultiPolygon)
                        multi.AddGeometry(out_geom)
                        out_geom = multi
                    out_feature.SetGeometry(out_geom)
                    if target.CreateFeature(out_feature) != ogr.OGRERR_NONE:
                        raise QgsProcessingException(
                            f"Landnutzung: Objekt aus {category} "
                            "konnte nicht geschrieben werden."
                        )
                    out_feature = None
                    total_written += 1

            target.SyncToDisk()
            target = None
            target_ds = None
            source = None

            if total_written == 0:
                raise QgsProcessingException(
                    "Landnutzung: Keine Flächen zum Zusammenführen gefunden."
                )

            os.replace(temp_path, gpkg)
            feedback.pushInfo(
                f"Landnutzung: {total_written} Flächen in einem Layer "
                "'Landnutzung' zusammengeführt. Trennmerkmal: NUTZUNG_TYP."
            )

        except Exception:
            source = None
            try:
                target_ds = None
            except Exception:
                pass
            try:
                if os.path.exists(temp_path):
                    os.remove(temp_path)
            except OSError:
                pass
            raise

    # --------------------------------------------------------
    # KACHELGEOMETRIE
    # --------------------------------------------------------

    def tile_size(self, product):
        return product["grid"] * 1000

    def get_tile_geometry(self, product, x_id, y_id):

        size = self.tile_size(product)

        if product["grid"] == 2:
            x_min = (x_id - 1) * 1000 + self.x_offset
            y_min = (y_id - 1) * 1000 + self.y_offset
        else:
            x_min = x_id * 1000
            y_min = y_id * 1000

        return QgsGeometry.fromRect(
            QgsRectangle(x_min, y_min, x_min + size, y_min + size)
        )

    def tile_url(self, product, tile):
        return product["url"].format(x=tile["x"], y=tile["y"])

    # --------------------------------------------------------
    # ERZEUGTE EINZELDATEIEN MERKEN / LÖSCHEN
    # --------------------------------------------------------

    def track(self, path):

        if self.temp_files is not None and path:
            self.temp_files.add(path)

    def cleanup_files(self, feedback, directories=(), remove_trees=()):

        """
        Löscht ausschließlich Dateien, die in diesem Lauf heruntergeladen
        oder entpackt wurden, und danach leere Ordner. Dateien aus
        früheren Läufen für andere Gebiete bleiben unberührt.
        """

        removed = 0

        for path in sorted(self.temp_files or []):

            try:
                os.remove(path)
                removed += 1
            except FileNotFoundError:
                pass
            except OSError as error:
                feedback.pushWarning(
                    f"Datei konnte nicht gelöscht werden: {path} ({error})"
                )

        for tree in remove_trees:
            shutil.rmtree(tree, ignore_errors=True)

        for directory in directories:
            try:
                os.rmdir(directory)
            except OSError:
                pass

        if self.temp_files is not None:
            self.temp_files.clear()

        feedback.pushInfo(f"Einzeldateien gelöscht ({removed} Dateien).")

    # --------------------------------------------------------
    # NUR POLYGONTEILE BEHALTEN
    # --------------------------------------------------------

    def only_polygons(self, geom):

        """
        Verschneidungen und makeValid() können GeometryCollections mit
        Linien/Punkten liefern. Diese bringen den GDAL-Zuschnitt
        durcheinander, daher werden nur Polygonteile behalten.
        """

        if geom is None or geom.isNull() or geom.isEmpty():
            return QgsGeometry()

        flat = QgsWkbTypes.flatType(geom.wkbType())

        if flat in (Qgis.WkbType.Polygon, Qgis.WkbType.MultiPolygon):
            return geom

        parts = [
            part for part in geom.asGeometryCollection()
            if not part.isEmpty()
            and QgsWkbTypes.geometryType(part.wkbType())
            == Qgis.GeometryType.Polygon
        ]

        if not parts:
            return QgsGeometry()

        return QgsGeometry.unaryUnion(parts)

    # --------------------------------------------------------
    # GEOMETRIEN LADEN UND TRANSFORMIEREN
    # --------------------------------------------------------

    def get_geometry(self, layer, context, feedback):

        transform = QgsCoordinateTransform(
            layer.crs(),
            QgsCoordinateReferenceSystem(self.TARGET_CRS),
            context.transformContext()
        )

        geometries = []

        for feature in layer.getFeatures():

            self._check_product_control(feedback)
            if feedback.isCanceled():
                break

            geom = feature.geometry()

            if geom is None or geom.isEmpty():
                continue

            geom = QgsGeometry(geom)

            if geom.transform(transform) != 0:
                raise QgsProcessingException(
                    "Koordinatentransformation fehlgeschlagen."
                )

            if not geom.isGeosValid():
                geom = geom.makeValid()

            geom = self.only_polygons(geom)

            if not geom.isEmpty():
                geometries.append(geom)

        if not geometries:
            raise QgsProcessingException(
                "Der Quelllayer enthält keine gültigen Geometrien."
            )

        geometry = QgsGeometry.unaryUnion(geometries)

        geometry = self.only_polygons(geometry)

        if geometry.isNull() or geometry.isEmpty():
            raise QgsProcessingException(
                "Geometrie konnte nicht vereinigt werden."
            )

        return geometry

    # --------------------------------------------------------
    # KACHELN ERMITTELN
    # --------------------------------------------------------

    def get_tiles(self, product, geometry, feedback):

        bounds = geometry.boundingBox()
        size = self.tile_size(product)

        # Keine zusätzliche Kachel, wenn das Maximum exakt
        # auf einer Kachelgrenze liegt.
        max_x = math.nextafter(bounds.xMaximum(), -math.inf)
        max_y = math.nextafter(bounds.yMaximum(), -math.inf)

        if product["grid"] == 2:
            x0 = self.x_offset
            y0 = 1000 + self.y_offset
        else:
            x0 = y0 = 0

        ix_min = math.floor((bounds.xMinimum() - x0) / size)
        ix_max = math.floor((max_x - x0) / size)

        iy_min = math.floor((bounds.yMinimum() - y0) / size)
        iy_max = math.floor((max_y - y0) / size)

        tiles = []

        for ix in range(ix_min, ix_max + 1):

            for iy in range(iy_min, iy_max + 1):

                self._check_product_control(feedback)
                if feedback.isCanceled():
                    return []

                if product["grid"] == 2:
                    x_id = 2 * ix + 1
                    y_id = 2 * iy + 2
                else:
                    x_id = product["grid"] * ix
                    y_id = product["grid"] * iy

                tile_geom = self.get_tile_geometry(product, x_id, y_id)

                if geometry.intersects(tile_geom):

                    # Kacheln, die das Gebiet nur an einer Kante oder
                    # Ecke berühren, werden nicht benötigt und würden
                    # sonst getrennte Gruppen fälschlich verbinden.
                    overlap = self.only_polygons(
                        geometry.intersection(tile_geom)
                    )

                    if not overlap.isEmpty() and overlap.area() > 1e-6:
                        tiles.append({"x": x_id, "y": y_id, "tifs": []})

        return tiles

    # --------------------------------------------------------
    # KACHELN ZU GRUPPEN ZUSAMMENFASSEN
    # --------------------------------------------------------

    def group_tiles(self, tiles, step):

        """
        Fasst Kacheln zusammen, die sich mit einer Kante berühren
        (4er-Nachbarschaft). step = Abstand der Kachelkennungen.
        """

        index = {(t["x"], t["y"]): t for t in tiles}

        seen = set()
        groups = []

        for key in index:

            if key in seen:
                continue

            seen.add(key)
            stack = [key]
            component = []

            while stack:

                cx, cy = stack.pop()
                component.append(index[(cx, cy)])

                for dx, dy in ((step, 0), (-step, 0), (0, step), (0, -step)):

                    neighbor = (cx + dx, cy + dy)

                    if neighbor in index and neighbor not in seen:
                        seen.add(neighbor)
                        stack.append(neighbor)

            groups.append(component)

        # Stabile Reihenfolge: von West nach Ost, dann Süd nach Nord
        groups.sort(
            key=lambda g: (
                min(t["x"] for t in g),
                min(t["y"] for t in g)
            )
        )

        return groups

    # --------------------------------------------------------
    # LAUFSTEUERUNG (QGIS-Fenster, thread-sicher)
    # --------------------------------------------------------

    def _write_run_status(self):
        bridge = getattr(self, "control_bridge", None)
        if bridge is not None:
            bridge.update_status(
                getattr(self, "dataset_status", {}),
                bool(getattr(self, "run_paused", False))
            )

    def _set_dataset_status(self, product_index, status, message=""):
        product = PRODUCTS[product_index]
        self.dataset_status[str(product_index)] = {
            "product": product.get("name", product.get("label", str(product_index))),
            "label": product.get("label", ""),
            "status": status,
            "message": str(message)[:2000],
            "updated_at": time.strftime("%Y-%m-%dT%H:%M:%S%z")
        }
        self._write_run_status()

    def _check_product_control(self, feedback):
        """Kooperative Pause und Einzelabbruch; Gesamt-Abbruch bleibt QGIS-Standard."""
        if feedback.isCanceled():
            raise QgsProcessingException("Sammeldownload durch QGIS abgebrochen.")

        bridge = getattr(self, "control_bridge", None)
        if bridge is None:
            return

        index = getattr(self, "_active_product_index", None)
        while True:
            if feedback.isCanceled():
                raise QgsProcessingException("Sammeldownload durch QGIS abgebrochen.")
            control = bridge.snapshot()
            if index is not None and index in control["cancel"]:
                bridge.consume_cancel(index)
                raise ProductDownloadCancelled(
                    f"Einzeldownload abgebrochen (Produktindex {index})."
                )

            paused = bool(control["pause"])
            if paused != bool(getattr(self, "run_paused", False)):
                self.run_paused = paused
                if index is not None:
                    self._set_dataset_status(index, "pausiert" if paused else "aktiv")
                else:
                    self._write_run_status()
                feedback.pushInfo("Download pausiert." if paused else "Download fortgesetzt.")

            if not paused:
                return
            time.sleep(0.25)

    def _pending_manual_retries(self):
        bridge = getattr(self, "control_bridge", None)
        if bridge is None:
            return []
        valid = set(getattr(self, "_selected_product_indices", []))
        return [idx for idx in bridge.consume_retries() if idx in valid]

    # --------------------------------------------------------
    # DOWNLOAD
    # --------------------------------------------------------

    def download_tile(self, product, tile, zip_dir, session, feedback):

        url = self.tile_url(product, tile)

        return self.download_file(
            url,
            os.path.join(zip_dir, os.path.basename(url)),
            session,
            feedback
        )

    def download_file(self, url, zip_path, session, feedback):

        filename = os.path.basename(zip_path)

        # Vorhandene ZIP-Datei prüfen
        if os.path.exists(zip_path):

            try:

                with zipfile.ZipFile(zip_path, "r") as archive:

                    if archive.testzip() is None:

                        feedback.pushInfo(
                            f"Vorhandene Datei verwendet: {filename}"
                        )

                        self.track(zip_path)

                        return zip_path

            except Exception:
                pass

            os.remove(zip_path)

        feedback.pushInfo(f"Download: {url}")

        temp_path = zip_path + ".part"

        try:

            for attempt in range(1, 4):

                try:

                    response = session.get(
                        url,
                        params={"customerGroup": self.CUSTOMER_GROUP},
                        stream=True,
                        timeout=(20, 180)
                    )

                    if response.status_code == 404:

                        response.close()

                        feedback.pushWarning(
                            f"Nicht verfügbar (404): {url}"
                        )

                        return None

                    response.raise_for_status()

                    with open(temp_path, "wb") as output:

                        for chunk in response.iter_content(
                            chunk_size=1024 * 1024
                        ):

                            self._check_product_control(feedback)

                            if chunk:
                                output.write(chunk)

                    with zipfile.ZipFile(temp_path, "r") as archive:

                        if archive.testzip() is not None:
                            raise zipfile.BadZipFile(
                                f"ZIP-Datei beschädigt: {filename}"
                            )

                    break

                except (
                    requests.RequestException,
                    zipfile.BadZipFile
                ) as error:

                    feedback.pushWarning(
                        f"Download-Versuch {attempt}/3 fehlgeschlagen "
                        f"({filename}): {error}"
                    )

                    if attempt == 3:
                        raise QgsProcessingException(
                            f"Download nach 3 Versuchen fehlgeschlagen: "
                            f"{url}\n{error}\n"
                            "Bereits geladene ZIPs bleiben erhalten; "
                            "ein erneuter Start setzt dort fort."
                        )

                    time.sleep(2 * attempt)

            os.replace(temp_path, zip_path)

            self.track(zip_path)

            return zip_path

        finally:

            if os.path.exists(temp_path):
                os.remove(temp_path)

    # --------------------------------------------------------
    # ZIP ENTPACKEN
    # --------------------------------------------------------

    def extract_member(self, archive, member, output_path):

        """Entpackt über .part, damit nie eine halbe Datei entsteht."""

        expected_size = archive.getinfo(member).file_size

        if (
            os.path.exists(output_path)
            and os.path.getsize(output_path) == expected_size
        ):
            return output_path

        part_path = output_path + ".part"

        with archive.open(member, "r") as src:
            with open(part_path, "wb") as dst:
                shutil.copyfileobj(src, dst)

        os.replace(part_path, output_path)

        return output_path

    def xyz_to_tif(self, xyz_path, tif_path):

        tmp_path = tif_path + ".tmp.tif"

        gdal.Translate(
            tmp_path,
            xyz_path,
            format="GTiff",
            outputSRS=self.TARGET_CRS,
            creationOptions=["TILED=YES", "COMPRESS=DEFLATE"]
        )

        # XYZ mit aufsteigenden y-Werten ergibt ein "auf dem Kopf"
        # liegendes Raster (positive Nord-Süd-Auflösung). BuildVRT
        # unterstützt das nicht, daher nach Norden ausrichten.
        ds = gdal.Open(tmp_path)
        gt = ds.GetGeoTransform()
        ds = None

        if gt[5] > 0:
            gdal.Warp(
                tif_path,
                tmp_path,
                format="GTiff",
                creationOptions=["TILED=YES", "COMPRESS=DEFLATE"]
            )
            os.remove(tmp_path)
        else:
            os.replace(tmp_path, tif_path)

    def extract_tile(self, zip_path, tif_dir, tile, feedback):

        extracted = []

        with zipfile.ZipFile(zip_path, "r") as archive:

            names = archive.namelist()

            tif_files = [
                n for n in names
                if n.lower().endswith((".tif", ".tiff"))
            ]

            xyz_files = [
                n for n in names
                if n.lower().endswith((".xyz", ".txt"))
                and "readme" not in n.lower()
                and "lizenz" not in n.lower()
            ]

            # GeoTIFFs direkt entpacken (inkl. .tfw, falls vorhanden)
            for member in tif_files:

                self._check_product_control(feedback)
                if feedback.isCanceled():
                    break

                basename = os.path.basename(member)

                if not basename:
                    continue

                prefix = f"{tile['x']}_{tile['y']}_"

                output_path = self.extract_member(
                    archive, member, os.path.join(tif_dir, prefix + basename)
                )

                stem = os.path.splitext(member)[0]

                for world in (stem + ".tfw", stem + ".TFW"):
                    if world in names:
                        world_path = os.path.join(
                            tif_dir,
                            prefix + os.path.splitext(basename)[0] + ".tfw"
                        )
                        self.extract_member(archive, world, world_path)
                        self.track(world_path)

                self.track(output_path)

                extracted.append(output_path)

            # Fallback: Rastergitter als XYZ (DGM1 älter, DOM5)
            if not tif_files:

                for member in xyz_files:

                    self._check_product_control(feedback)
                    if feedback.isCanceled():
                        break

                    basename = os.path.basename(member)

                    if not basename:
                        continue

                    stem = os.path.splitext(basename)[0]

                    xyz_path = os.path.join(
                        tif_dir,
                        f"{tile['x']}_{tile['y']}_{basename}"
                    )

                    tif_path = os.path.join(
                        tif_dir,
                        f"{tile['x']}_{tile['y']}_{stem}.tif"
                    )

                    if not os.path.exists(tif_path):

                        with archive.open(member, "r") as src:
                            with open(xyz_path, "wb") as dst:
                                shutil.copyfileobj(src, dst)

                        try:
                            self.xyz_to_tif(xyz_path, tif_path)
                        except Exception as error:
                            feedback.pushWarning(
                                f"XYZ-Konvertierung fehlgeschlagen "
                                f"({basename}): {error}"
                            )
                            continue
                        finally:
                            if os.path.exists(xyz_path):
                                os.remove(xyz_path)

                    if os.path.exists(tif_path):
                        self.track(tif_path)
                        extracted.append(tif_path)

            if not extracted:
                feedback.pushWarning(
                    f"Keine Rasterdatei in {os.path.basename(zip_path)}"
                )

        return extracted

    # --------------------------------------------------------
    # TATSÄCHLICHE AUSDEHNUNG EINER KACHEL
    # --------------------------------------------------------

    def tile_footprint(self, tifs, feedback=None):

        """
        Vereinigung der tatsächlichen Rasterausdehnungen der
        entpackten GeoTIFFs einer Kachel.
        """

        rects = []

        for path in tifs:

            try:
                ds = gdal.Open(path)
                gt = ds.GetGeoTransform()
                w = ds.RasterXSize
                h = ds.RasterYSize
                ds = None
            except Exception as error:
                if feedback is not None:
                    feedback.pushWarning(
                        f"Rasterdatei nicht lesbar "
                        f"({os.path.basename(path)}): {error}"
                    )
                continue

            x1 = gt[0]
            x2 = gt[0] + gt[1] * w
            y1 = gt[3]
            y2 = gt[3] + gt[5] * h

            rects.append(
                QgsGeometry.fromRect(
                    QgsRectangle(
                        round(min(x1, x2), 3),
                        round(min(y1, y2), 3),
                        round(max(x1, x2), 3),
                        round(max(y1, y2), 3)
                    )
                )
            )

        if not rects:
            return None

        return QgsGeometry.unaryUnion(rects)

    # --------------------------------------------------------
    # KACHELRASTER KALIBRIEREN (2-km-Raster)
    # --------------------------------------------------------

    def calibrate_offsets(
        self,
        product,
        geometry,
        zip_dir,
        tif_dir,
        session,
        feedback
    ):

        """
        Überprüft die Lage des 2-km-Kachelrasters an einer
        heruntergeladenen Kachel. Ein falscher Versatz führt zu
        falschen Kacheln, 404-Fehlern und abgeschnittenen Flächen.
        """

        self.x_offset = self.DEFAULT_OFFSET
        self.y_offset = self.DEFAULT_OFFSET

        tiles = self.get_tiles(product, geometry, feedback)

        center = geometry.boundingBox().center()

        def distance(tile):
            c = self.get_tile_geometry(
                product, tile["x"], tile["y"]
            ).boundingBox().center()
            return (c.x() - center.x()) ** 2 + (c.y() - center.y()) ** 2

        tiles.sort(key=distance)

        for tile in tiles[:8]:

            self._check_product_control(feedback)
            if feedback.isCanceled():
                return False

            zip_path = self.download_tile(
                product, tile, zip_dir, session, feedback
            )

            if zip_path is None:
                continue

            tifs = self.extract_tile(zip_path, tif_dir, tile, feedback)

            footprint = self.tile_footprint(tifs, feedback)

            if footprint is None:
                continue

            rect = footprint.boundingBox()

            # Nur vollständige 2x2-km-Kacheln eignen sich zur Kalibrierung
            if abs(rect.width() - 2000) > 2:
                continue

            if abs(rect.height() - 2000) > 2:
                continue

            # Auf 100 m runden (fängt Halbpixel-Versätze ab)
            self.x_offset = round(
                (rect.xMinimum() - (tile["x"] - 1) * 1000) / 100
            ) * 100

            self.y_offset = round(
                (rect.yMinimum() - (tile["y"] - 1) * 1000) / 100
            ) * 100

            feedback.pushInfo(
                f"Kachelraster geprüft: Versatz "
                f"x={self.x_offset} m, y={self.y_offset} m "
                f"(Referenz: Kachel {tile['x']}_{tile['y']})"
            )

            return True

        feedback.pushWarning(
            "Kachelraster konnte nicht geprüft werden "
            "(keine vollständige 2x2-km-Kachel gefunden). "
            "Es wird das dokumentierte Raster verwendet."
        )

        return False

    # --------------------------------------------------------
    # MASKDATEI ERSTELLEN
    # --------------------------------------------------------

    def create_mask(self, geometry, mask_path):

        geojson = {
            "type": "FeatureCollection",
            "name": "Maske",
            "crs": {
                "type": "name",
                "properties": {"name": "urn:ogc:def:crs:EPSG::25832"}
            },
            "features": [
                {
                    "type": "Feature",
                    "properties": {},
                    "geometry": json.loads(geometry.asJson(8))
                }
            ]
        }

        with open(mask_path, "w", encoding="utf-8") as file:
            json.dump(geojson, file, ensure_ascii=False)

    # --------------------------------------------------------
    # RASTERLISTE -> EIN GEOTIFF
    # --------------------------------------------------------

    def expand_palettes(self, tifs, work_dir):

        """
        Karten (DTK) sind oft Palettenbilder mit je Kachel
        unterschiedlicher Farbtabelle. Diese werden als RGB-VRT
        eingebunden, damit Mosaik und Zuschnitt korrekt sind.
        """

        result = []
        expanded = False

        for path in tifs:

            ds = gdal.Open(path)
            band = ds.GetRasterBand(1)
            has_palette = (
                ds.RasterCount == 1 and band.GetColorTable() is not None
            )
            ds = None

            if not has_palette:
                result.append(path)
                continue

            vrt_path = os.path.join(
                work_dir,
                os.path.splitext(os.path.basename(path))[0] + "_rgb.vrt"
            )

            gdal.Translate(vrt_path, path, format="VRT", rgbExpand="rgb")

            self.track(vrt_path)
            result.append(vrt_path)
            expanded = True

        return result, expanded

    def build_raster(
        self,
        product,
        tifs,
        area_geom,
        clip_mode,
        work_dir,
        output_tif,
        feedback
    ):

        if area_geom.isNull() or area_geom.isEmpty():
            feedback.pushWarning(
                "Gruppe ohne Überschneidung mit dem Gebiet, übersprungen."
            )
            return None

        kind = product.get("kind")

        if kind in ("map", "raster"):
            tifs, _ = self.expand_palettes(tifs, work_dir)

        bounds = area_geom.boundingBox()

        # Eigenschaften der Quelldaten
        src = gdal.Open(tifs[0])
        band = src.GetRasterBand(1)
        nodata = band.GetNoDataValue()
        band_count = src.RasterCount
        is_float = gdal.GetDataTypeName(
            band.DataType
        ).startswith("Float")
        src_gt = src.GetGeoTransform()
        has_srs = bool(src.GetProjection())
        src = None

        # Auflösung aus den Daten übernehmen, damit nichts
        # unbeabsichtigt neu gerastert wird.
        res_x = abs(src_gt[1]) or product.get("res") or 1.0
        res_y = abs(src_gt[5]) or product.get("res") or 1.0

        # Lücken im Mosaik (nicht gelieferte Kacheln) müssen als
        # NoData bzw. transparent erscheinen, sonst werden sie als
        # Höhe 0 bzw. schwarz dargestellt.
        vrt_options = {"resolution": "highest"}
        dem_nodata = None

        if kind == "dem":

            if nodata is not None:
                dem_nodata = nodata
            elif is_float:
                dem_nodata = -9999

            if dem_nodata is not None:
                vrt_options["VRTNodata"] = dem_nodata

        elif band_count == 3:

            vrt_options["addAlpha"] = True

        vrt_path = os.path.splitext(output_tif)[0] + ".vrt"

        if os.path.exists(vrt_path):
            os.remove(vrt_path)

        vrt = gdal.BuildVRT(vrt_path, tifs, **vrt_options)

        if vrt is None:
            raise QgsProcessingException(
                "VRT-Mosaik konnte nicht erstellt werden."
            )

        vrt.FlushCache()
        vrt = None

        try:
            if os.path.exists(output_tif):
                os.remove(output_tif)
        except OSError:
            raise QgsProcessingException(
                f"Ausgabedatei kann nicht überschrieben werden "
                f"(in QGIS geladen?): {output_tif}"
            )

        warp_options = {
            "format": "GTiff",
            "dstSRS": self.TARGET_CRS,
            "xRes": res_x,
            "yRes": res_y,
            "targetAlignedPixels": True,
            "resampleAlg": "near",
            "multithread": True,
            "creationOptions": [
                "TILED=YES",
                "COMPRESS=DEFLATE",
                "BIGTIFF=IF_SAFER",
                "NUM_THREADS=ALL_CPUS"
            ]
        }

        # Die Luftbild-TIFs enthalten teils kein Koordinatensystem, nur
        # eine Georeferenzierung. Ohne srcSRS kann GDAL die Maske
        # nicht berechnen ("Cannot find source SRS").
        if not has_srs or kind in ("dem", "image", "map"):
            warp_options["srcSRS"] = self.TARGET_CRS

        # Außerhalb der Maske / Daten: NoData bzw. Transparenz
        if kind == "dem":

            if dem_nodata is not None:
                warp_options["dstNodata"] = dem_nodata

        elif band_count in (1, 3):

            warp_options["dstAlpha"] = True

        mask_path = None

        if clip_mode == 0:

            warp_options["outputBounds"] = (
                bounds.xMinimum(),
                bounds.yMinimum(),
                bounds.xMaximum(),
                bounds.yMaximum()
            )

        else:

            mask_path = os.path.splitext(output_tif)[0] + "_Maske.geojson"

            self.create_mask(area_geom, mask_path)

            warp_options["cutlineDSName"] = mask_path
            warp_options["cropToCutline"] = True

        result = gdal.Warp(
            output_tif,
            vrt_path,
            options=gdal.WarpOptions(**warp_options)
        )

        if result is None:
            raise QgsProcessingException(
                f"GeoTIFF konnte nicht erstellt werden: {output_tif}"
            )

        result.FlushCache()
        result = None

        # Hilfsdateien aufräumen
        for path in (vrt_path, mask_path):
            if path and os.path.exists(path):
                os.remove(path)

        return output_tif

    # --------------------------------------------------------
    # DOWNLOAD-KACHELN: RASTER
    # --------------------------------------------------------

    def tif_variant(self, path):

        """Kartenvariante einer DTK-Datei (letzter Namensteil)."""

        stem = os.path.splitext(os.path.basename(path))[0]
        stem = re.sub(r"_rgb$", "", stem)
        return stem.rsplit("_", 1)[-1]

    def process_tiles(
        self,
        product,
        geometry,
        clip_mode,
        output_dir,
        delete_tiles,
        feedback
    ):

        product_dir = os.path.join(output_dir, product["key"].upper())
        zip_dir = os.path.join(product_dir, "ZIP")
        tif_dir = os.path.join(product_dir, "Kacheln")

        os.makedirs(zip_dir, exist_ok=True)
        os.makedirs(tif_dir, exist_ok=True)

        session = self.new_session()

        try:

            if product["grid"] == 2 and product["kind"] in ("dem", "image"):
                feedback.pushInfo("2: Kachelraster prüfen ...")
                self.calibrate_offsets(
                    product, geometry, zip_dir, tif_dir, session, feedback
                )
            else:
                self.x_offset = self.DEFAULT_OFFSET
                self.y_offset = self.DEFAULT_OFFSET

            feedback.pushInfo("   Benötigte Kacheln ermitteln ...")

            tiles = self.get_tiles(product, geometry, feedback)

            if not tiles:
                raise QgsProcessingException(
                    "Keine Kacheln im Untersuchungsgebiet gefunden."
                )

            feedback.pushInfo(f"{len(tiles)} Kacheln ermittelt.")

            if product["kind"] == "raw":
                return self.process_raw_tiles(
                    product, tiles, geometry, clip_mode, product_dir,
                    zip_dir, output_dir, delete_tiles, session, feedback
                )

            # ------------------------------------------------
            # 3. DOWNLOAD UND ENTPACKEN
            # ------------------------------------------------

            feedback.pushInfo("3: Kacheln herunterladen und entpacken ...")

            available = []
            missing_urls = []

            for index, tile in enumerate(tiles):

                self._check_product_control(feedback)
                if feedback.isCanceled():
                    break

                feedback.setProgress(int(index / len(tiles) * 60))

                zip_path = self.download_tile(
                    product, tile, zip_dir, session, feedback
                )

                if zip_path is None:
                    missing_urls.append(self.tile_url(product, tile))
                    continue

                tile["tifs"] = self.extract_tile(
                    zip_path, tif_dir, tile, feedback
                )

                tile["footprint"] = self.tile_footprint(
                    tile["tifs"], feedback
                )

                if tile["tifs"] and tile["footprint"] is not None:
                    available.append(tile)

        finally:
            session.close()

        self._check_product_control(feedback)
        if feedback.isCanceled():
            return None

        if not available:
            raise QgsProcessingException(
                "Keine Kacheln heruntergeladen. Prüfe die Download-URL "
                "des Produkts im Skript (Katalog)."
            )

        if missing_urls:
            feedback.pushWarning(
                f"{len(missing_urls)} Kacheln nicht verfügbar (404):"
            )
            for url in missing_urls:
                feedback.pushWarning(f"  {url}")

        # Abdeckungsprüfung
        covered = QgsGeometry.unaryUnion(
            [t["footprint"] for t in available]
        )

        uncovered = self.only_polygons(geometry.difference(covered))

        total_area = geometry.area()

        uncovered_area = (
            0.0 if uncovered.isEmpty() else uncovered.area()
        )

        if total_area > 0:

            share = 100.0 * uncovered_area / total_area

            feedback.pushInfo(
                f"Abdeckung des Gebiets durch Daten: {100.0 - share:.1f} %"
            )

            if share > 0.05:
                feedback.pushWarning(
                    f"{share:.1f} % des Gebiets "
                    f"({uncovered_area / 1e6:.3f} km²) haben keine Daten. "
                    "Mögliche Ursache: Produkt dort nicht verfügbar."
                )

        # ------------------------------------------------
        # 4. GRUPPIEREN: BERÜHRENDE KACHELN -> EIN GEOTIFF
        # ------------------------------------------------

        groups = self.group_tiles(available, product["grid"])

        # DTK: je Kartenvariante ein eigenes Mosaik
        if product.get("split"):
            variants = sorted({
                self.tif_variant(p) for t in available for p in t["tifs"]
            })
        else:
            variants = [None]

        feedback.pushInfo(
            f"4: {len(available)} Kacheln -> {len(groups)} "
            f"zusammenhängende Gruppe(n)"
            + (f", Varianten: {', '.join(variants)}"
               if variants != [None] else "")
            + "."
        )

        outputs = []
        jobs = [(v, n, g) for v in variants
                for n, g in enumerate(groups, start=1)]

        for job_number, (variant, number, group) in enumerate(jobs, 1):

            self._check_product_control(feedback)
            if feedback.isCanceled():
                break

            feedback.setProgress(60 + int(job_number / len(jobs) * 40))

            base = product["key"].upper()

            if variant:
                base += f"_{variant}"

            if len(groups) == 1:
                filename = f"{base}_Mosaik.tif"
            else:
                filename = f"{base}_Mosaik_{number:02d}.tif"

            tifs = list(dict.fromkeys(
                p for t in group for p in t["tifs"]
                if variant is None or self.tif_variant(p) == variant
            ))

            if not tifs:
                continue

            footprints = [
                t["footprint"] for t in group
                if t.get("footprint") is not None
            ]

            area_geom = self.only_polygons(
                geometry.intersection(QgsGeometry.unaryUnion(footprints))
            )

            output_tif = os.path.join(output_dir, filename)

            feedback.pushInfo(
                f"Gruppe {number}/{len(groups)}: "
                f"{len(group)} Kacheln -> {filename}"
            )

            result = self.build_raster(
                product,
                tifs,
                area_geom,
                clip_mode,
                tif_dir,
                output_tif,
                feedback
            )

            if result:
                outputs.append(result)

        if not outputs:
            raise QgsProcessingException("Es wurde kein GeoTIFF erzeugt.")

        self.report_rasters(outputs, feedback)

        if delete_tiles and not feedback.isCanceled():
            self.cleanup_files(
                feedback,
                directories=[zip_dir, tif_dir, product_dir]
            )

        return outputs

    def report_rasters(self, outputs, feedback):

        for path in outputs:

            raster = gdal.Open(path)

            if raster is not None:

                gt = raster.GetGeoTransform()

                feedback.pushInfo(
                    f"{os.path.basename(path)}: "
                    f"{raster.RasterXSize} x {raster.RasterYSize} px, "
                    f"{gt[1]} x {abs(gt[5])} m"
                )

                raster = None

            name = os.path.splitext(os.path.basename(path))[0]

            self.queue_layer(
                QgsRasterLayer(path, f"LGL {name}"), f"LGL {name}",
                "LGL / LUBW Download"
            )

    # --------------------------------------------------------
    # DOWNLOAD-KACHELN: 3D-GEBÄUDE (CityGML)
    # --------------------------------------------------------

    def process_raw_tiles(
        self,
        product,
        tiles,
        geometry,
        clip_mode,
        product_dir,
        zip_dir,
        output_dir,
        delete_tiles,
        session,
        feedback
    ):

        files_dir = os.path.join(output_dir, f"{product['key']}_CityGML")
        os.makedirs(files_dir, exist_ok=True)

        gml_files = []

        for index, tile in enumerate(tiles):

            self._check_product_control(feedback)
            if feedback.isCanceled():
                return None

            feedback.setProgress(int(index / len(tiles) * 70))

            zip_path = self.download_tile(
                product, tile, zip_dir, session, feedback
            )

            if zip_path is None:
                continue

            with zipfile.ZipFile(zip_path, "r") as archive:

                for member in archive.namelist():

                    basename = os.path.basename(member)

                    if not basename:
                        continue

                    target = self.extract_member(
                        archive, member, os.path.join(files_dir, basename)
                    )

                    if basename.lower().endswith((".gml", ".xml")):
                        gml_files.append(target)

        if not gml_files:
            raise QgsProcessingException(
                "Keine CityGML-Dateien heruntergeladen."
            )

        feedback.pushInfo(
            f"{len(gml_files)} CityGML-Dateien in {files_dir}"
        )

        # Zusätzlich GeoPackage (Grundrisse/Flächen); CityGML ist
        # komplex, daher nur ein Versuch ohne Abbruch bei Fehlern.
        gpkg = os.path.join(output_dir, f"{product['key']}.gpkg")

        self.remove_output(gpkg)

        written = 0

        for path in gml_files:
            written += self.convert_to_gpkg(
                path, gpkg, geometry, clip_mode, feedback,
                clip=False, force_srs=True, quiet=True
            )

        outputs = [files_dir]

        if written and os.path.exists(gpkg):
            if clip_mode == 1:
                self.filter_features(gpkg, geometry, feedback)
            self.drop_empty_layers(gpkg, feedback)
            self.add_vector_outputs(gpkg, product["key"])
            outputs.append(gpkg)
        else:
            feedback.pushWarning(
                "CityGML konnte nicht in ein GeoPackage umgewandelt "
                "werden; die CityGML-Dateien liegen im Ausgabeordner."
            )

        if delete_tiles:
            self.cleanup_files(feedback, directories=[zip_dir, product_dir])

        return outputs

    # --------------------------------------------------------
    # LANDESWEITE DATEIEN
    # --------------------------------------------------------

    VECTOR_EXTENSIONS = (".shp", ".gpkg", ".gml", ".geojson", ".json",
                         ".csv", ".xml", ".kml")

    def process_state_file(
        self,
        product,
        geometry,
        clip_mode,
        vector_clip,
        output_dir,
        delete_tiles,
        feedback
    ):

        cache_dir = os.path.join(output_dir, "_Landesweit")
        os.makedirs(cache_dir, exist_ok=True)

        session = self.new_session()

        try:
            feedback.pushInfo(
                "Landesweite Datei laden (einmalig, wird "
                "wiederverwendet, solange sie nicht gelöscht wird) ..."
            )
            zip_path = self.download_file(
                product["url"],
                os.path.join(cache_dir, os.path.basename(product["url"])),
                session,
                feedback
            )
        finally:
            session.close()

        if zip_path is None:
            raise QgsProcessingException(
                f"Datei nicht verfügbar: {product['url']}"
            )

        feedback.setProgress(50)

        with zipfile.ZipFile(zip_path, "r") as archive:
            members = [
                m for m in archive.namelist()
                if not m.endswith("/")
            ]

        vsi = lambda m: f"/vsizip/{zip_path}/{m}"

        # ---------------- Raster (DTK100 landesweit) ----------------

        if product["kind"] == "raster":

            tifs = [vsi(m) for m in members
                    if m.lower().endswith((".tif", ".tiff"))]

            if not tifs:
                raise QgsProcessingException("Keine GeoTIFFs in der Datei.")

            output_tif = os.path.join(
                output_dir, f"{product['key']}_Ausschnitt.tif"
            )

            work_dir = os.path.join(cache_dir, "work")
            os.makedirs(work_dir, exist_ok=True)

            result = self.build_raster(
                product, tifs, geometry, clip_mode, work_dir,
                output_tif, feedback
            )

            shutil.rmtree(work_dir, ignore_errors=True)

            outputs = [result] if result else []
            self.report_rasters(outputs, feedback)

        # ---------------- Vektor ----------------

        else:

            sources = [
                m for m in members
                if m.lower().endswith(self.VECTOR_EXTENSIONS)
                and not m.lower().endswith(".shp.xml")
            ]

            # .xml nur, wenn keine anderen Vektorformate vorhanden sind
            # (sonst meist Metadaten)
            if any(not m.lower().endswith(".xml") for m in sources):
                sources = [m for m in sources
                           if not m.lower().endswith(".xml")]

            if not sources:
                raise QgsProcessingException(
                    f"Keine Vektordaten in {os.path.basename(zip_path)} "
                    f"gefunden. Inhalt: {members[:20]}"
                )

            gpkg = os.path.join(output_dir, f"{product['key']}.gpkg")

            self.remove_output(gpkg)

            written = 0

            for number, member in enumerate(sources):

                self._check_product_control(feedback)
                if feedback.isCanceled():
                    return None

                feedback.setProgress(50 + int(number / len(sources) * 45))
                feedback.pushInfo(f"Zuschneiden: {member}")

                open_options = None

                if member.lower().endswith(".csv"):
                    open_options = [
                        "AUTODETECT_TYPE=YES",
                        "X_POSSIBLE_NAMES=*ost*,*rechts*,x,easting,*_x",
                        "Y_POSSIBLE_NAMES=*nord*,*hoch*,y,northing,*_y",
                        "KEEP_GEOM_COLUMNS=YES"
                    ]

                written += self.convert_to_gpkg(
                    vsi(member), gpkg, geometry, clip_mode, feedback,
                    clip=vector_clip, force_srs=True,
                    open_options=open_options,
                    layer_name=self.layer_name_for(member, len(sources))
                )

            if not written or not os.path.exists(gpkg):
                raise QgsProcessingException(
                    "Keine Objekte im Gebiet gefunden."
                )

            if clip_mode == 1 and not vector_clip:
                self.filter_features(gpkg, geometry, feedback)

            self.finish_gpkg(gpkg, feedback)
            if product["key"] == "Landnutzung":
                self.merge_landnutzung_layers(gpkg, feedback)
                self.finish_gpkg(gpkg, feedback)
            self.add_vector_outputs(gpkg, product["key"])

            outputs = [gpkg]

        if delete_tiles:
            self.cleanup_files(feedback, directories=[cache_dir])

        return outputs

    def layer_name_for(self, member, count):

        stem = os.path.splitext(os.path.basename(member))[0]
        return re.sub(r"[^\w.-]", "_", stem) if count > 1 else None

    # --------------------------------------------------------
    # VEKTOR -> GEOPACKAGE (Dateien, WFS)
    # --------------------------------------------------------

    def remove_output(self, path):

        try:
            if os.path.exists(path):
                os.remove(path)
        except OSError:
            raise QgsProcessingException(
                f"Ausgabedatei kann nicht überschrieben werden "
                f"(in QGIS geladen?): {path}"
            )

    def convert_to_gpkg(
        self,
        source,
        out_path,
        geometry,
        clip_mode,
        feedback,
        clip=True,
        force_srs=True,
        open_options=None,
        layer_names=None,
        layer_name=None,
        quiet=False
    ):

        """
        Schreibt Layer einer Quelle (Datei oder geöffneter Datensatz,
        z. B. WFS) räumlich gefiltert und optional zugeschnitten in das
        GeoPackage. Mehrere Quellen landen in denselben Layern.

        force_srs: Quelle liegt sicher in EPSG:25832 vor (Dateien des
        LGL ohne/mit unvollständiger .prj).
        """

        if isinstance(source, str):
            try:
                kwargs = {}
                if open_options:
                    kwargs["open_options"] = open_options
                dataset = gdal.OpenEx(source, gdal.OF_VECTOR, **kwargs)
            except Exception as error:
                if not quiet:
                    feedback.pushWarning(
                        f"Datei nicht lesbar "
                        f"({os.path.basename(source)}): {error}"
                    )
                return 0
        else:
            dataset = source

        if dataset is None:
            return 0

        base = {
            "format": "GPKG",
            "dstSRS": self.TARGET_CRS,
            "geometryType": "PROMOTE_TO_MULTI"
        }
        if geometry is not None:
            bounds = geometry.boundingBox()
            base.update({
                "spatFilter": (
                    bounds.xMinimum(),
                    bounds.yMinimum(),
                    bounds.xMaximum(),
                    bounds.yMaximum()
                ),
                "spatSRS": self.TARGET_CRS
            })

        if force_srs:
            base["srcSRS"] = self.TARGET_CRS

        if clip and geometry is not None:
            # Zuschnitt im Zielsystem (EPSG:25832), unabhängig vom
            # Koordinatensystem der Quelle
            base["clipDst"] = geometry.asWkt()

            if "makeValid" in inspect.signature(
                gdal.VectorTranslateOptions
            ).parameters:
                base["makeValid"] = True

        written = 0

        names = layer_names or [
            dataset.GetLayer(i).GetName()
            for i in range(dataset.GetLayerCount())
        ]

        for name in names:

            self._check_product_control(feedback)
            if feedback.isCanceled():
                break

            layer = dataset.GetLayerByName(name)

            if layer is None:
                continue

            # Beziehungstabelle der NAS-Daten ist sehr groß und
            # für die Karte nicht nötig; Tabellen ohne Geometrie würden
            # ohne Raumfilter vollständig geladen.
            if name.lower() == "alkis_beziehungen":
                continue

            if layer.GetGeomType() == ogr.wkbNone:
                continue

            target_name = layer_name or self.clean_layer_name(name)

            options = dict(base)
            options["layers"] = [name]
            options["layerName"] = target_name
            options["accessMode"] = (
                "append" if os.path.exists(out_path) else None
            )

            if options["accessMode"] is None:
                del options["accessMode"]

            try:
                result = gdal.VectorTranslate(
                    out_path,
                    dataset,
                    options=gdal.VectorTranslateOptions(**options)
                )
                if result is not None:
                    result.FlushCache()
                    result = None
                    written += 1
            except Exception as error:
                if not quiet:
                    feedback.pushWarning(
                        f"Layer {name} übersprungen: {error}"
                    )

        if isinstance(source, str):
            dataset = None

        return written

    def clean_layer_name(self, name):

        # Namensraum (z. B. "nora:" oder "Naturschutzgebiet:") entfernen
        name = name.split(":")[-1]
        return re.sub(r"[^\w.-]", "_", name)

    def filter_features(self, gpkg_path, geometry, feedback):

        """Entfernt Objekte, die das Polygon nicht schneiden
        (Raumfilter des Servers arbeitet nur mit dem Rechteck)."""

        try:

            area = ogr.CreateGeometryFromWkt(geometry.asWkt())

            dataset = gdal.OpenEx(
                gpkg_path, gdal.OF_VECTOR | gdal.OF_UPDATE
            )

            removed = 0

            for index in range(dataset.GetLayerCount()):

                layer = dataset.GetLayer(index)

                if layer.GetGeomType() == ogr.wkbNone:
                    continue

                outside = []

                layer.ResetReading()

                for feature in layer:
                    geom = feature.GetGeometryRef()
                    if geom is None or not geom.Intersects(area):
                        outside.append(feature.GetFID())

                if outside:
                    dataset.StartTransaction()
                    for fid in outside:
                        layer.DeleteFeature(fid)
                    dataset.CommitTransaction()
                    removed += len(outside)

            dataset = None

            if removed:
                feedback.pushInfo(
                    f"{removed} Objekte außerhalb des Polygons entfernt."
                )

        except Exception as error:
            feedback.pushWarning(
                f"Objekte außerhalb des Polygons konnten nicht entfernt "
                f"werden: {error}"
            )

    def drop_empty_layers(self, gpkg_path, feedback):

        try:

            dataset = gdal.OpenEx(
                gpkg_path,
                gdal.OF_VECTOR | gdal.OF_UPDATE
            )

            for index in reversed(range(dataset.GetLayerCount())):

                layer = dataset.GetLayer(index)

                if layer.GetFeatureCount() == 0:
                    dataset.DeleteLayer(index)

            dataset = None

        except Exception as error:
            feedback.pushWarning(
                f"Leere Layer konnten nicht entfernt werden: {error}"
            )

    # --------------------------------------------------------
    # WFS -> GEOPACKAGE
    # --------------------------------------------------------

    def filter_tokens(self, text):

        return [
            t.strip().lower()
            for t in re.split(r"[,;\n]+", text or "")
            if t.strip()
        ]

    def normalize_km_tile_ids(self, tile_ids, feedback=None):
        """Ordnet Kachelkennungen den passenden LGL-UTM32-Rasterebenen zu.

        INSPIRE-Kennungen 1kmE...N..., 5kmE...N..., 10kmE...N... und
        20kmE...N... enthalten die linke untere Ecke in EPSG:3035.
        Die E/N-Zahlen sind in 100-m-Schritten kodiert. Der Punkt wird nach
        EPSG:25832 transformiert und auf die passende UTM-Rastergröße gerundet.

        Direkte LGL-Kennungen (z. B. 32510-5365 oder verkürzt 3249-535)
        werden in allen vier Ebenen gesucht, da die Kennung selbst keine
        Rastergröße enthält.

        Rückgabe: (INSPIRE-IDs je Rastergröße, direkte LGL-IDs, Originalwerte).
        """
        inspire_by_grid = {1: [], 5: [], 10: [], 20: []}
        direct_ids = []
        exact_values = []
        source_crs = QgsCoordinateReferenceSystem("EPSG:3035")
        target_crs = QgsCoordinateReferenceSystem("EPSG:25832")
        transform = QgsCoordinateTransform(
            source_crs, target_crs, QgsCoordinateTransformContext()
        )

        for raw in tile_ids or []:
            value = str(raw).strip()
            if not value:
                continue

            # Vollständige direkte LGL-Kennung: 32510-5365 oder 510-5365.
            m = re.fullmatch(r"(?:32)?(\d{3})-(\d{4})", value, re.IGNORECASE)
            if m:
                east_km, north_km = int(m.group(1)), int(m.group(2))
                direct_ids.append(f"32{east_km:03d}-{north_km:04d}")
                exact_values.append(value)
                continue

            # Verkürzte LGL-Kennung: 3249-535 -> 32490-5350.
            short_m = re.fullmatch(r"(\d{4})-(\d{3})", value)
            if short_m:
                east_code = int(short_m.group(1)) * 10
                north_code = int(short_m.group(2)) * 10
                lgl_id = f"{east_code:05d}-{north_code:04d}"
                direct_ids.append(lgl_id)
                exact_values.append(value)
                if feedback is not None:
                    feedback.pushInfo(
                        f"Verkürzte LGL-Kennung {value} -> {lgl_id}; Suche in allen Rastergrößen."
                    )
                continue

            # INSPIRE-LAEA: Rastergröße ist Bestandteil des Präfixes.
            m = re.fullmatch(r"(1|5|10|20)kmE(\d{4,6})N(\d{4,6})", value, re.IGNORECASE)
            if m:
                grid_km = int(m.group(1))
                east_3035 = int(m.group(2)) * 100.0
                north_3035 = int(m.group(3)) * 100.0
                try:
                    point = transform.transform(east_3035, north_3035)
                    east_utm, north_utm = point.x(), point.y()
                except Exception as error:
                    raise QgsProcessingException(
                        f"INSPIRE-Kachel {value} konnte nicht von EPSG:3035 "
                        f"nach EPSG:25832 transformiert werden: {error}"
                    )
                if not (math.isfinite(east_utm) and math.isfinite(north_utm)):
                    raise QgsProcessingException(
                        f"INSPIRE-Kachel {value}: ungültige Koordinatentransformation."
                    )

                cell_size_m = grid_km * 1000.0
                east_lower_km = int(math.floor(east_utm / cell_size_m) * grid_km)
                north_lower_km = int(math.floor(north_utm / cell_size_m) * grid_km)
                lgl_id = f"32{east_lower_km:03d}-{north_lower_km:04d}"
                inspire_by_grid[grid_km].append(lgl_id)
                exact_values.append(value)
                if feedback is not None:
                    feedback.pushInfo(
                        f"INSPIRE {value} (EPSG:3035 {east_3035:.0f}/{north_3035:.0f}) "
                        f"-> UTM32 {east_utm:.1f}/{north_utm:.1f} "
                        f"-> {grid_km}-km-LGL-Kachel {lgl_id}"
                    )
                continue

            raise QgsProcessingException(
                f"Unbekannte Kachelkennung '{value}'. Unterstützt werden "
                "INSPIRE 1kmE…N…, 5kmE…N…, 10kmE…N… oder 20kmE…N… "
                "(EPSG:3035) sowie LGL-UTM32 32510-5365 bzw. 3249-535."
            )

        inspire_by_grid = {
            size: list(dict.fromkeys(values))
            for size, values in inspire_by_grid.items()
        }
        return inspire_by_grid, list(dict.fromkeys(direct_ids)), list(dict.fromkeys(exact_values))

    def process_wfs(
        self,
        product,
        geometry,
        clip_mode,
        vector_clip,
        layer_filter,
        output_dir,
        feedback,
        tile_ids=None
    ):

        url = product["url"]

        feedback.pushInfo(f"WFS: {url}")

        gdal.SetConfigOption("GDAL_HTTP_USERAGENT", self.USER_AGENT)
        gdal.SetConfigOption("GDAL_HTTP_TIMEOUT", "180")
        gdal.SetConfigOption("GDAL_HTTP_MAX_RETRY", "4")
        gdal.SetConfigOption("GDAL_HTTP_RETRY_DELAY", "1")

        try:
            source = gdal.OpenEx(
                "WFS:" + url + "?SERVICE=WFS&REQUEST=GetCapabilities",
                gdal.OF_VECTOR,
                open_options=["PAGING_ALLOWED=YES", "PAGE_SIZE=1000"]
            )
        except Exception as error:
            raise QgsProcessingException(
                f"WFS nicht erreichbar: {url}\n{error}"
            )

        if source is None:
            raise QgsProcessingException(f"WFS nicht erreichbar: {url}")

        names = [
            source.GetLayer(i).GetName()
            for i in range(source.GetLayerCount())
        ]

        feedback.pushInfo(
            f"{len(names)} Objektart(en) im Dienst: "
            + ", ".join(self.clean_layer_name(n) for n in names[:40])
            + (" …" if len(names) > 40 else "")
        )

        tokens = self.filter_tokens(layer_filter)

        if tokens:
            names = [n for n in names if any(t in n.lower() for t in tokens)]
            if not names:
                raise QgsProcessingException(
                    "Der Layerfilter passt zu keiner Objektart des Dienstes "
                    "(Namen siehe Protokoll)."
                )

        tile_filter_values_by_layer = {}
        tile_ids = [str(value).strip() for value in (tile_ids or []) if str(value).strip()]
        if tile_ids:
            grid_layer_tokens = {
                1: "1x1_km_kacheln_utm32",
                5: "5x5_km_kacheln_utm32",
                10: "10x10_km_kacheln_utm32",
                20: "20x20_km_kacheln_utm32",
            }
            inspire_by_grid, direct_ids, exact_values = self.normalize_km_tile_ids(
                tile_ids, feedback
            )
            # INSPIRE-Präfix bestimmt die Rasterebene. Direkte LGL-Kennungen
            # werden mangels Größenpräfix in allen vier Ebenen geprüft.
            requested_sizes = [size for size, values in inspire_by_grid.items() if values]
            if direct_ids:
                requested_sizes = [1, 5, 10, 20]
            if not requested_sizes:
                raise QgsProcessingException("Keine gültige Kachelkennung erkannt.")

            selected_names = []
            for grid_size in requested_sizes:
                token = grid_layer_tokens[grid_size]
                matching = [name for name in names if token in name.lower()]
                if not matching:
                    feedback.pushWarning(
                        f"Im LGL-WFS wurde keine {grid_size}x{grid_size}-km-Kachelebene gefunden."
                    )
                    continue
                for name in matching:
                    ogr_layer = source.GetLayerByName(name)
                    if ogr_layer is None:
                        continue
                    definition = ogr_layer.GetLayerDefn()
                    field_names = [
                        definition.GetFieldDefn(i).GetName()
                        for i in range(definition.GetFieldCount())
                    ]
                    matched_field = next(
                        (field for field in field_names if field.lower() == "kachelnr"),
                        None
                    )
                    if matched_field is not None:
                        filter_values = list(dict.fromkeys(
                            inspire_by_grid.get(grid_size, []) + direct_ids
                        ))
                    else:
                        # Rückwärtskompatibilität für Dienste, die Kennungen
                        # direkt als Attribut führen.
                        candidates = sorted(field_names, key=lambda field: (
                            0 if any(token in field.lower() for token in
                                     ("kachel", "kennung", "name", "blatt", "id")) else 1
                        ))
                        for _sample_index in range(100):
                            sample = ogr_layer.GetNextFeature()
                            if sample is None:
                                break
                            for field in candidates:
                                try:
                                    value = sample.GetField(field)
                                except Exception:
                                    value = None
                                if value is not None and str(value).strip() in exact_values:
                                    matched_field = field
                                    break
                            if matched_field is not None:
                                break
                        ogr_layer.ResetReading()
                        filter_values = exact_values if matched_field else []

                    if not matched_field or not filter_values:
                        feedback.pushWarning(
                            f"Kachelebene {name}: kein passendes Kennungsattribut gefunden."
                        )
                        continue
                    escaped_values = ", ".join(
                        "'" + value.replace("'", "''") + "'" for value in filter_values
                    )
                    where = f'"{matched_field}" IN ({escaped_values})'
                    if ogr_layer.SetAttributeFilter(where) != 0:
                        feedback.pushWarning(
                            f"Kachelebene {name}: Filter auf '{matched_field}' fehlgeschlagen."
                        )
                        ogr_layer.SetAttributeFilter(None)
                        continue
                    matched_count = ogr_layer.GetFeatureCount()
                    feedback.pushInfo(
                        f"{grid_size}-km-Kachelebene {name}: {matched_count} Treffer "
                        f"über '{matched_field}' ({', '.join(filter_values)})."
                    )
                    if matched_count > 0:
                        selected_names.append(name)
                        tile_filter_values_by_layer[name] = (matched_field, filter_values)
                    else:
                        ogr_layer.SetAttributeFilter(None)

            names = list(dict.fromkeys(selected_names))
            if not names:
                raise QgsProcessingException(
                    "Keine der eingegebenen Kacheln wurde in den passenden LGL-WFS-Ebenen gefunden. "
                    "Prüfe Rastergröße und Kennung."
                )

        gpkg = os.path.join(output_dir, f"{product['key']}.gpkg")

        self.remove_output(gpkg)

        written = 0

        for number, name in enumerate(names):

            self._check_product_control(feedback)
            if feedback.isCanceled():
                return None

            feedback.setProgress(int(number / max(len(names), 1) * 90))
            feedback.pushInfo(f"Lade {name} ...")
            if tile_ids:
                filtered_layer = source.GetLayerByName(name)
                if filtered_layer is not None and name in tile_filter_values_by_layer:
                    matched_field, filter_values = tile_filter_values_by_layer[name]
                    escaped_values = ", ".join(
                        "'" + value.replace("'", "''") + "'" for value in filter_values
                    )
                    filtered_layer.SetAttributeFilter(
                        f'"{matched_field}" IN ({escaped_values})'
                    )

            written += self.convert_to_gpkg(
                source, gpkg, geometry, clip_mode, feedback,
                clip=(vector_clip if geometry is not None else False),
                force_srs=False, layer_names=[name]
            )

        source = None

        if not written or not os.path.exists(gpkg):
            raise QgsProcessingException(
                "Keine Objekte im Gebiet geladen (Gebiet ohne Daten oder "
                "Dienst nicht erreichbar, siehe Protokoll)."
            )

        if geometry is not None and clip_mode == 1 and not vector_clip:
            self.filter_features(gpkg, geometry, feedback)

        self.finish_gpkg(gpkg, feedback)

        self.add_vector_outputs(gpkg, f"{product['source']} WFS")

        return [gpkg]

    def gpkg_counts(self, gpkg):

        """Objektzahl je Layer; {} bei leerem/ungültigem GeoPackage
        (ein GeoPackage ohne Vektortabellen erkennt GDAL nicht)."""

        try:
            dataset = gdal.OpenEx(gpkg, gdal.OF_VECTOR)
        except Exception:
            return {}

        if dataset is None:
            return {}

        counts = {}

        for i in range(dataset.GetLayerCount()):
            layer = dataset.GetLayer(i)
            counts[layer.GetName()] = layer.GetFeatureCount()

        dataset = None

        return counts

    def finish_gpkg(self, gpkg, feedback):

        """Leere Layer entfernen, Ergebnis melden; ohne Objekte
        sauber abbrechen statt mit GDAL-Fehler."""

        self.drop_empty_layers(gpkg, feedback)

        counts = self.gpkg_counts(gpkg)

        if not counts:
            try:
                os.remove(gpkg)
            except OSError:
                pass
            raise QgsProcessingException(
                "Im Untersuchungsgebiet wurden keine Objekte gefunden "
                "(der Dienst hat für das Gebiet 0 Objekte geliefert)."
            )

        for name, count in counts.items():
            feedback.pushInfo(f"  {name}: {count} Objekte")

    # --------------------------------------------------------
    # TECHNISCHE QUALITÄTSPRÜFUNG / DOWNLOAD-DASHBOARD
    # --------------------------------------------------------

    def validate_download_outputs(self, paths, aoi_geometry, feedback):
        """Prüft Dateiintegrität, lesbare GDAL-Layer, CRS und Geometrien."""
        import hashlib
        results = []
        for path in paths:
            record = {"path": path, "exists": os.path.exists(path), "size_bytes": 0,
                      "sha256": None, "readable": False, "crs": None,
                      "geometry_readable": None, "aoi_intersects": None, "layers": []}
            if not record["exists"]:
                feedback.pushWarning(f"Qualitätsprüfung: Datei fehlt: {path}")
                results.append(record)
                continue
            size = os.path.getsize(path)
            record["size_bytes"] = size
            if size <= 0:
                feedback.pushWarning(f"Qualitätsprüfung: Datei ist leer: {path}")
                results.append(record)
                continue
            digest = hashlib.sha256()
            with open(path, "rb") as stream:
                for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                    digest.update(chunk)
            record["sha256"] = digest.hexdigest()
            ext = os.path.splitext(path)[1].lower()
            if ext in (".gpkg", ".shp", ".geojson", ".json", ".gml"):
                dataset = gdal.OpenEx(path, gdal.OF_VECTOR)
                if dataset is not None:
                    record["readable"] = True
                    geometry_ok = True
                    for i in range(dataset.GetLayerCount()):
                        lyr = dataset.GetLayer(i)
                        layer_info = {"name": lyr.GetName(), "feature_count": int(lyr.GetFeatureCount())}
                        srs = lyr.GetSpatialRef()
                        if srs is not None:
                            try:
                                record["crs"] = srs.GetAuthorityName(None) + ":" + srs.GetAuthorityCode(None)
                            except Exception:
                                record["crs"] = srs.ExportToWkt()
                        # Geometrien tatsächlich lesen; nicht nur Metadaten öffnen.
                        lyr.ResetReading()
                        checked = 0
                        for feature in lyr:
                            geom = feature.GetGeometryRef()
                            if geom is not None:
                                try:
                                    geom.ExportToWkb()
                                except Exception:
                                    geometry_ok = False
                                    break
                            checked += 1
                            if checked >= 10000:
                                break
                        layer_info["geometry_readable"] = geometry_ok
                        record["layers"].append(layer_info)
                        try:
                            extent = lyr.GetExtent()
                            if extent and aoi_geometry is not None:
                                aoi_rect = aoi_geometry.boundingBox()
                                record["aoi_intersects"] = not (
                                    extent[1] < aoi_rect.xMinimum() or extent[0] > aoi_rect.xMaximum()
                                    or extent[3] < aoi_rect.yMinimum() or extent[2] > aoi_rect.yMaximum()
                                )
                        except Exception:
                            pass
                    record["geometry_readable"] = geometry_ok
                    dataset = None
                else:
                    feedback.pushWarning(f"Qualitätsprüfung: Vektordatei nicht lesbar: {path}")
            elif ext in (".tif", ".tiff", ".vrt", ".img"):
                dataset = gdal.Open(path, gdal.GA_ReadOnly)
                if dataset is not None:
                    record["readable"] = True
                    record["crs"] = dataset.GetProjection() or None
                    record["layers"] = [{"name": os.path.basename(path), "bands": dataset.RasterCount}]
                    dataset = None
            else:
                # Für sonstige Formate zumindest Existenz, Größe und Hash sichern.
                record["readable"] = True
            if record["aoi_intersects"] is False:
                feedback.pushWarning(f"Qualitätsprüfung: Ausdehnung überschneidet AOI nicht: {path}")
            if record["geometry_readable"] is False:
                feedback.pushWarning(f"Qualitätsprüfung: Geometrien nicht vollständig lesbar: {path}")
            if record["crs"]:
                feedback.pushInfo(f"  Prüf-CRS {os.path.basename(path)}: {record['crs']}")
            feedback.pushInfo(f"  SHA-256 {os.path.basename(path)}: {record['sha256']}")
            results.append(record)
        return results

    @staticmethod
    def write_download_dashboard(path, downloads, failures):
        import html
        rows = []
        for item in downloads:
            qa_by_path = {entry.get("path"): entry for entry in item.get("quality_checks", [])}
            for output in item.get("outputs", []):
                qa = qa_by_path.get(output, {})
                qa_summary = "Lesbar: {}; Größe: {} Byte; CRS: {}; SHA-256: {}".format(
                    qa.get("readable", "nicht geprüft"), qa.get("size_bytes", "?"),
                    qa.get("crs") or "nicht erkannt", qa.get("sha256") or "nicht verfügbar"
                )
                if qa.get("aoi_intersects") is False:
                    qa_summary += "; WARNUNG: Ausdehnung überschneidet AOI nicht"
                if qa.get("geometry_readable") is False:
                    qa_summary += "; WARNUNG: Geometrie-Lesefehler"
                rows.append("<tr><td>Erfolgreich</td><td>{}</td><td>{}<br><small>{}</small></td><td>{}</td></tr>".format(
                    html.escape(str(item.get("product", ""))),
                    html.escape(str(output)), html.escape(qa_summary),
                    html.escape(str(item.get("downloaded_at", "")))
                ))
        for name, error in failures:
            rows.append("<tr><td>Fehler</td><td>{}</td><td>{}</td><td>{}</td></tr>".format(
                html.escape(str(name)), html.escape(str(error)), ""
            ))
        document = """<!doctype html><html lang='de'><meta charset='utf-8'>
<title>Geodaten-Download Dashboard</title><style>
body{{font:14px sans-serif;margin:2rem;color:#222}}table{{border-collapse:collapse;width:100%}}
th,td{{border:1px solid #ccc;padding:.5rem;text-align:left}}th{{background:#eee}}
</style><h1>Geodaten-Download Dashboard</h1><p>Ergebnisse dieses Download-Laufs</p>
<table><thead><tr><th>Status</th><th>Datensatz</th><th>Datei / Meldung</th><th>Zeitpunkt</th></tr></thead>
<tbody>{}</tbody></table></html>""".format("".join(rows))
        with open(path, "w", encoding="utf-8") as stream:
            stream.write(document)

    @staticmethod
    def write_data_inventory(path, root):
        """Erstellt eine read-only Übersicht aller bereits vorhandenen Dateien."""
        import html
        rows = []
        for folder, dirs, files in os.walk(root):
            dirs[:] = [d for d in dirs if not d.startswith(".")]
            for filename in files:
                full = os.path.join(folder, filename)
                if os.path.abspath(full) == os.path.abspath(path):
                    continue
                try:
                    size = os.path.getsize(full)
                    modified = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(os.path.getmtime(full)))
                except OSError:
                    continue
                relative = os.path.relpath(full, root)
                rows.append("<tr><td>{}</td><td>{}</td><td>{}</td></tr>".format(
                    html.escape(relative), f"{size:,}".replace(",", "."), modified
                ))
        document = """<!doctype html><html lang='de'><meta charset='utf-8'>
<title>Lokaler Geodatenbestand</title><style>
body{{font:14px sans-serif;margin:2rem;color:#222}}table{{border-collapse:collapse;width:100%}}
th,td{{border:1px solid #ccc;padding:.5rem;text-align:left}}th{{background:#eee}}
</style><h1>Lokaler Geodatenbestand</h1><p>Vorhandene Dateien im Ausgabeordner: {}</p>
<table><thead><tr><th>Datei</th><th>Größe (Byte)</th><th>Zuletzt geändert</th></tr></thead>
<tbody>{}</tbody></table></html>""".format(len(rows), "".join(rows))
        with open(path, "w", encoding="utf-8") as stream:
            stream.write(document)

    # --------------------------------------------------------
    # LUBW: ARCGIS-REST STATT WFS
    # --------------------------------------------------------

    def arcgis_rest_base(self, url):

        """.../arcgis/services/wfs/X/MapServer/WFSServer
        -> .../arcgis/rest/services/wfs/X/MapServer"""

        base = url.replace("/arcgis/services/", "/arcgis/rest/services/")
        return base.rsplit("/WFSServer", 1)[0]

    def rest_json(self, session, url, data, what):

        for attempt in range(1, 4):

            try:
                response = session.post(url, data=data, timeout=(20, 300))
                response.raise_for_status()
                result = response.json()
                break
            except (requests.RequestException, ValueError) as error:
                if attempt == 3:
                    raise QgsProcessingException(
                        f"{what} fehlgeschlagen: {url}\n{error}"
                    )
                time.sleep(2 * attempt)

        if isinstance(result, dict) and "error" in result:
            raise QgsProcessingException(
                f"{what}: Fehlermeldung des Servers: {result['error']}"
            )

        return result

    def process_arcgis_rest(
        self,
        product,
        geometry,
        clip_mode,
        vector_clip,
        layer_filter,
        output_dir,
        feedback
    ):

        """
        LUBW-Vektordienste werden über ArcGIS REST abgefragt. Das umgeht
        unzuverlässige WFS-BBOX-Abfragen und unterstützt auch die HWGK-
        Überflutungsflächen, die als Polygon-Feature-Layer im MapServer
        veröffentlicht sind (Objekt-IDs im Gebiet, dann Objekte in Blöcken).
        """

        base = self.arcgis_rest_base(product["url"])

        feedback.pushInfo(f"LUBW-Dienst über ArcGIS-REST: {base}")

        session = self.new_session()

        try:

            info = self.rest_json(
                session, base, {"f": "json"}, "Dienstbeschreibung"
            )

            layers = [
                l for l in info.get("layers", [])
                if not l.get("subLayerIds")
            ]

            feedback.pushInfo(
                f"{len(layers)} Layer im ArcGIS-REST-Dienst: "
                + ", ".join(l.get("name", "?") for l in layers)
            )

            # Einige LUBW-Angebote sind zwar als ArcGIS-MapServer
            # veröffentlicht, stellen ihre Vektordaten aber über den
            # separaten OGC-WFS-Endpunkt bereit. Ist die REST-Layerliste
            # leer, nicht fälschlich "keine Objekte" melden, sondern
            # den im Produktkatalog hinterlegten WFSServer verwenden.
            if not layers:
                feedback.pushWarning(
                    "ArcGIS-REST enthält keine Feature-Layer. "
                    "Wechsle auf den offiziellen WFS-Endpunkt."
                )
                return self.process_wfs(
                    product, geometry, clip_mode, vector_clip,
                    layer_filter, output_dir, feedback
                )

            tokens = self.filter_tokens(layer_filter)

            if tokens:
                layers = [
                    l for l in layers
                    if any(t in l.get("name", "").lower() for t in tokens)
                ]
                if not layers:
                    raise QgsProcessingException(
                        "Der Layerfilter passt zu keinem Layer des Dienstes "
                        "(Namen siehe Protokoll)."
                    )

            gpkg = os.path.join(output_dir, f"{product['key']}.gpkg")

            self.remove_output(gpkg)

            temp_dir = os.path.join(output_dir, f"_{product['key']}_tmp")
            os.makedirs(temp_dir, exist_ok=True)

            bounds = geometry.boundingBox()

            written = 0

            try:

                for number, layer in enumerate(layers):

                    self._check_product_control(feedback)
                    if feedback.isCanceled():
                        return None

                    layer_url = f"{base}/{layer['id']}"
                    layer_name = self.clean_layer_name(
                        layer.get("name", f"Layer_{layer['id']}")
                    )

                    feedback.setProgress(
                        int(number / max(len(layers), 1) * 90)
                    )

                    meta = self.rest_json(
                        session, layer_url, {"f": "json"},
                        "Layerbeschreibung"
                    )

                    if not meta.get("geometryType"):
                        continue

                    id_query = {"where": "1=1", "returnIdsOnly": "true", "f": "json"}
                    if geometry is not None:
                        bounds = geometry.boundingBox()
                        id_query.update({
                            "geometry": (
                                f"{bounds.xMinimum()},{bounds.yMinimum()},"
                                f"{bounds.xMaximum()},{bounds.yMaximum()}"
                            ),
                            "geometryType": "esriGeometryEnvelope",
                            "inSR": "25832",
                            "spatialRel": "esriSpatialRelIntersects"
                        })
                    ids = self.rest_json(
                        session, layer_url + "/query", id_query,
                        "Abfrage der Objekt-IDs"
                    ).get("objectIds") or []

                    feedback.pushInfo(
                        f"{layer_name}: {len(ids)} Objekte " +
                        ("im Rechteck des Gebiets" if geometry is not None else "ohne räumliche Begrenzung")
                    )

                    if not ids:
                        continue

                    ids = sorted(ids)
                    chunk = max(
                        1, min(int(meta.get("maxRecordCount") or 1000), 500)
                    )

                    for start in range(0, len(ids), chunk):

                        self._check_product_control(feedback)
                        if feedback.isCanceled():
                            return None

                        page = self.rest_json(
                            session,
                            layer_url + "/query",
                            {
                                "objectIds": ",".join(
                                    str(i) for i in ids[start:start + chunk]
                                ),
                                "outFields": "*",
                                "outSR": "25832",
                                "returnGeometry": "true",
                                "f": "json"
                            },
                            "Abfrage der Objekte"
                        )

                        page_path = os.path.join(
                            temp_dir, f"{layer['id']}_{start}.json"
                        )

                        with open(page_path, "w", encoding="utf-8") as f:
                            json.dump(page, f)

                        written += self.convert_to_gpkg(
                            page_path, gpkg, geometry, clip_mode, feedback,
                            clip=vector_clip, force_srs=True,
                            layer_name=layer_name
                        )

                        os.remove(page_path)

            finally:
                shutil.rmtree(temp_dir, ignore_errors=True)

        finally:
            session.close()

        if not written or not os.path.exists(gpkg):
            raise QgsProcessingException(
                "Der Dienst hat keine Objekte geliefert (Gebiet ggf. ohne Daten oder "
                "unbegrenzte Abfrage ohne Treffer)."
            )

        if geometry is not None and clip_mode == 1 and not vector_clip:
            self.filter_features(gpkg, geometry, feedback)

        self.finish_gpkg(gpkg, feedback)

        self.add_vector_outputs(gpkg, product["source"])

        return [gpkg]

    # --------------------------------------------------------
    # iNaturalist API -> GEOJSON / GEOPACKAGE
    # --------------------------------------------------------

    def process_inaturalist(
        self, product, geometry, clip_mode, output_dir, context, feedback,
        inat_filters=None
    ):
        """Lädt Beobachtungen innerhalb der Gebietsausdehnung seitenweise."""
        _inat_debug_log("START process_inaturalist")
        from qgis.core import QgsCoordinateTransform

        source_crs = QgsCoordinateReferenceSystem("EPSG:25832")
        target_crs = QgsCoordinateReferenceSystem("EPSG:4326")
        transform = QgsCoordinateTransform(
            source_crs, target_crs, context.transformContext()
        )
        _inat_debug_log("vor Koordinatentransformation / BoundingBox")
        bbox = transform.transformBoundingBox(geometry.boundingBox())
        _inat_debug_log(
            f"BoundingBox WGS84: {bbox.xMinimum()},{bbox.yMinimum()},"
            f"{bbox.xMaximum()},{bbox.yMaximum()}"
        )
        params = {
            "swlat": bbox.yMinimum(), "swlng": bbox.xMinimum(),
            "nelat": bbox.yMaximum(), "nelng": bbox.xMaximum(),
            "per_page": 200, "page": 1,
            "order": "asc", "order_by": "observed_on",
            "geo": "true", "locale": "en"
        }
        inat_filters = inat_filters or {}
        for key in ("d1", "d2", "year"):
            value = inat_filters.get(key)
            if value not in (None, ""):
                params[key] = value
        groups = inat_filters.get("groups") or []
        iconic_ids = {
            "Animalia": 1, "Aves": 3, "Mammalia": 40151,
            "Reptilia": 26036, "Amphibia": 20978,
            "Actinopterygii": 47178, "Insecta": 47158,
            "Arachnida": 47119, "Mollusca": 47115,
            "Plantae": 47126, "Fungi": 47170
        }
        if groups:
            params["iconic_taxa"] = ",".join(str(iconic_ids[g]) for g in groups if g in iconic_ids)
        months = inat_filters.get("months") or []
        if months:
            # iNaturalist erwartet mehrere Monate kommasepariert, z. B. month=3,4,5.
            params["month"] = ",".join(str(int(month)) for month in sorted(set(months)))
        feedback.pushInfo(
            "iNaturalist-Filter: " + ", ".join(
                f"{key}={params[key]}" for key in ("d1", "d2", "month", "year")
                if key in params
            ) if any(key in params for key in ("d1", "d2", "month", "year"))
            else "iNaturalist-Filter: keine zeitliche Einschränkung."
        )
        _inat_debug_log(f"API-Abfrageparameter vorbereitet: {params}")
        session = self.new_session()
        features = []
        try:
            while params["page"] <= 50:
                self._check_product_control(feedback)
                if feedback.isCanceled():
                    break
                response = session.get(
                    product["url"], params=params, timeout=(20, 120)
                )
                response.raise_for_status()
                _inat_debug_log(
                    f"API-Seite {params['page']}: HTTP {response.status_code}, "
                    f"Antwort {len(response.content)} Bytes"
                )
                payload = response.json()
                results = payload.get("results", [])
                _inat_debug_log(f"API-Seite {params['page']}: {len(results)} Ergebnisse")
                if not results:
                    break
                for obs in results:
                    location = obs.get("location")
                    if not location:
                        continue
                    try:
                        lat, lon = [float(v) for v in location.split(",")]
                    except Exception:
                        continue
                    taxon = obs.get("taxon") or {}
                    user = obs.get("user") or {}
                    features.append({
                        "type": "Feature",
                        "geometry": {"type": "Point", "coordinates": [lon, lat]},
                        "properties": {
                            "observation_id": obs.get("id"),
                            "observed_on": obs.get("observed_on"),
                            "taxon_name": taxon.get("name"),
                            "common_name": (taxon.get("preferred_common_name") or ""),
                            "deutscher_name": "",
                            "familie": "",
                            "taxon_id": taxon.get("id"),
                            "iconic_taxon_name": taxon.get("iconic_taxon_name") or "",
                            "taxon_rank": taxon.get("rank") or "",
                            "rote_liste_de": None,
                            "rote_liste_quelle": "Deutsche Rote Liste noch nicht zugeordnet",
                            "iucn_status": ((taxon.get("conservation_status") or {}).get("status_name")
                                            or (taxon.get("conservation_status") or {}).get("status") or ""),
                            "rote_liste_status": "Nicht zugeordnet",
                            "quality_grade": obs.get("quality_grade"),
                            "user": user.get("login"),
                            "place_guess": obs.get("place_guess"),
                            "uri": obs.get("uri")
                        }
                    })
                feedback.pushInfo(
                    f"iNaturalist: Seite {params['page']}, "
                    f"{len(features)} Beobachtungen bisher"
                )
                if len(results) < params["per_page"]:
                    break
                params["page"] += 1
        except Exception as error:
            _inat_debug_log(f"FEHLER während API-Abfrage: {type(error).__name__}: {error}")
            raise QgsProcessingException(
                f"iNaturalist-API konnte nicht geladen werden: {error}"
            )
        finally:
            session.close()

        _inat_debug_log(f"API-Abfrage beendet; georeferenzierte Features: {len(features)}")
        if not features:
            raise QgsProcessingException(
                "iNaturalist lieferte für die Gebietsausdehnung keine "
                "georeferenzierten Beobachtungen."
            )
        # Deutsche Taxonnamen und Familiennamen explizit aus den lokalisierten
        # iNaturalist-Taxonnamen lesen. Englische Namen bleiben in common_name.
        _inat_debug_log("vor Taxa-/Namensauflösung")
        taxon_ids = sorted({str(f["properties"].get("taxon_id")) for f in features
                            if f["properties"].get("taxon_id")})
        german_names = {}
        family_ids = {}
        family_scientific = {}
        german_families = {}

        def _de_name(taxon_item):
            # Die API liefert lokalisierte Namen im names-Array; nicht blind
            # preferred_common_name übernehmen, da das sonst Englisch sein kann.
            for name_item in taxon_item.get("names") or []:
                locale = str(name_item.get("locale") or name_item.get("language") or
                             name_item.get("language_code") or "").strip().lower().replace("_", "-")
                lexicon = str(name_item.get("lexicon") or "").strip().lower()
                if locale in ("de", "de-de", "de-at", "de-ch") or locale.startswith("de-") or lexicon in ("german", "deutsch"):
                    candidate = str(name_item.get("name") or "").strip()
                    if candidate:
                        return candidate
            return ""

        if taxon_ids:
            name_session = self.new_session()
            try:
                for offset in range(0, len(taxon_ids), 30):
                    batch = taxon_ids[offset:offset + 30]
                    name_response = name_session.get(
                        "https://api.inaturalist.org/v1/taxa",
                        params={"id": ",".join(batch), "locale": "de",
                                "all_names": "true", "per_page": 200,
                                "include_ancestors": "true"},
                        timeout=(15, 60)
                    )
                    name_response.raise_for_status()
                    for taxon_item in name_response.json().get("results", []):
                        taxon_key = str(taxon_item.get("id"))
                        german = _de_name(taxon_item)
                        # preferred_common_name nur als zweite Wahl verwenden,
                        # wenn die API-Anfrage ausdrücklich locale=de hatte.
                        if not german:
                            preferred = str(taxon_item.get("preferred_common_name") or "").strip()
                            english = next((str(f["properties"].get("common_name") or "").strip()
                                            for f in features if str(f["properties"].get("taxon_id")) == taxon_key), "")
                            if preferred and preferred.casefold() != english.casefold():
                                german = preferred
                        if german:
                            german_names[taxon_key] = german
                        ancestors = taxon_item.get("ancestors") or []
                        family = next((a for a in ancestors if str(a.get("rank") or "").lower() == "family"), None)
                        if str(taxon_item.get("rank") or "").lower() == "family":
                            family = taxon_item
                        if family and family.get("id"):
                            fid = str(family["id"])
                            family_ids[taxon_key] = fid
                            family_scientific[fid] = str(family.get("name") or "")
                            family_de = _de_name(family)
                            if family_de:
                                german_families[fid] = family_de
                # Falls die Ancestor-Objekte keine names-Arrays enthalten,
                # Familien-Taxa separat mit locale=de nachladen.
                missing_family_ids = sorted(set(family_ids.values()) - set(german_families))
                for offset in range(0, len(missing_family_ids), 30):
                    batch = missing_family_ids[offset:offset + 30]
                    family_response = name_session.get(
                        "https://api.inaturalist.org/v1/taxa",
                        params={"id": ",".join(batch), "locale": "de",
                                "all_names": "true", "per_page": 200},
                        timeout=(15, 60)
                    )
                    family_response.raise_for_status()
                    for family_item in family_response.json().get("results", []):
                        fid = str(family_item.get("id"))
                        family_de = _de_name(family_item) or str(family_item.get("preferred_common_name") or "").strip()
                        if family_de:
                            german_families[fid] = family_de
            except Exception as name_error:
                _inat_debug_log(f"Taxa-Namensauflösung Fehler: {type(name_error).__name__}: {name_error}")
                feedback.pushInfo(f"Hinweis: Deutsche Taxonnamen konnten nicht vollständig nachgeladen werden: {name_error}")
            finally:
                name_session.close()

        for feature in features:
            props = feature["properties"]
            taxon_key = str(props.get("taxon_id") or "")
            props["deutscher_name"] = german_names.get(taxon_key, "")
            fid = family_ids.get(taxon_key, "")
            # Bei fehlender deutscher Familienbezeichnung bleibt zumindest
            # der wissenschaftliche Familienname sichtbar statt eines Leerfelds.
            props["familie"] = german_families.get(fid, family_scientific.get(fid, ""))

        _inat_debug_log(
            f"Taxa-Auflösung beendet: {len(german_names)} deutsche Namen, "
            f"{len(german_families)} deutsche Familien / {len(taxon_ids)} Taxa"
        )
        feedback.pushInfo(
            f"iNaturalist: Deutsche Artnamen für {len(german_names)} und "
            f"deutsche Familien für {len(german_families)} von {len(taxon_ids)} Taxa aufgelöst."
        )

        # Häufigkeit je Art im tatsächlich abgefragten/geladenen Gebiet.
        # Es handelt sich um Beobachtungsmeldungen, nicht um Individuenzahlen.
        taxon_counts = {}
        for feature in features:
            props = feature["properties"]
            key = props.get("taxon_id") or props.get("taxon_name") or "unbekannt"
            taxon_counts[key] = taxon_counts.get(key, 0) + 1
        for feature in features:
            props = feature["properties"]
            key = props.get("taxon_id") or props.get("taxon_name") or "unbekannt"
            props["anzahl_beobachtungen_art_region"] = taxon_counts.get(key, 0)
            rl = str(props.get("rote_liste_de") or "").strip().upper()
            props["symbol_group"] = str(props.get("iconic_taxon_name") or "Sonstige") + ("|RL0-3" if rl in {"0", "1", "2", "3"} else "")

        geojson = os.path.join(output_dir, product["key"] + ".geojson")
        gpkg = os.path.join(output_dir, product["key"] + ".gpkg")
        _inat_debug_log(f"vor GeoJSON-Schreiben: {len(features)} Features; Ziel={gpkg}")
        self.remove_output(gpkg)
        with open(geojson, "w", encoding="utf-8") as stream:
            json.dump({"type": "FeatureCollection", "features": features},
                      stream, ensure_ascii=False)
        _inat_debug_log(f"GeoJSON geschrieben: {os.path.getsize(geojson)} Bytes; vor convert_to_gpkg")
        count = self.convert_to_gpkg(
            geojson, gpkg, geometry, clip_mode, feedback,
            clip=True, force_srs=False, layer_name="Beobachtungen"
        )
        _inat_debug_log(f"convert_to_gpkg beendet; Rückgabewert={count}; gpkg_exists={os.path.exists(gpkg)}")
        try:
            os.remove(geojson)
        except OSError:
            pass
        if not count:
            raise QgsProcessingException(
                "iNaturalist-Daten konnten nicht in das GeoPackage geschrieben werden."
            )
        # convert_to_gpkg() liefert die Anzahl geschriebener Layer, nicht
        # die Anzahl der Beobachtungen. Die Feature-Anzahl separat ermitteln,
        # damit das Protokoll nicht fälschlich "1 Beobachtung" meldet.
        feature_count = 0
        layer_count = 0
        check_ds = ogr.Open(gpkg, 0)
        if check_ds is not None:
            layer_count = check_ds.GetLayerCount()
            for layer_index in range(layer_count):
                out_layer = check_ds.GetLayerByIndex(layer_index)
                if out_layer is not None:
                    feature_count += max(0, out_layer.GetFeatureCount())
            check_ds = None

        _inat_debug_log(f"vor finish_gpkg; Beobachtungen={feature_count}; Layer={layer_count}")
        self.finish_gpkg(gpkg, feedback)
        _inat_debug_log("finish_gpkg beendet; vor add_vector_outputs")
        self.add_vector_outputs(gpkg, "iNaturalist")
        _inat_debug_log("add_vector_outputs beendet; iNaturalist erfolgreich")
        feedback.pushInfo(
            f"iNaturalist: {feature_count} Beobachtungen in "
            f"{layer_count} GeoPackage-Layer(n) gespeichert."
        )
        return [gpkg]

    # --------------------------------------------------------
    # WMS -> GEOTIFF / LIVE-LAYER
    # --------------------------------------------------------

    def parse_wms_capabilities(self, content):

        root = ET.fromstring(content)

        for element in root.iter():
            if isinstance(element.tag, str) and "}" in element.tag:
                element.tag = element.tag.split("}", 1)[1]

        version = root.get("version", "1.3.0")

        capability = root.find("Capability")

        if capability is None:
            raise QgsProcessingException(
                "Ungültige WMS-Capabilities (kein <Capability>)."
            )

        formats = [
            f.text.strip()
            for f in capability.findall("Request/GetMap/Format")
            if f.text
        ]

        layers = []

        def walk(element, inherited, inherited_dimensions, depth):

            crs = set(inherited)
            dimensions = dict(inherited_dimensions)

            for tag in ("CRS", "SRS"):
                for item in element.findall(tag):
                    if item.text:
                        crs.update(item.text.upper().split())

            # WMS-Dimensionen werden häufig am übergeordneten Layer definiert
            # und gelten dann auch für untergeordnete Layer. Dimension/Extent
            # gemeinsam auswerten, da GeoServer beide Formen verwendet.
            for item in list(element):
                if item.tag not in ("Dimension", "Extent"):
                    continue
                dim_name = (item.get("name") or "").strip().lower()
                if not dim_name:
                    continue
                previous = dimensions.get(dim_name, {})
                dimensions[dim_name] = {
                    "default": item.get("default") or previous.get("default"),
                    "values": (item.text or previous.get("values") or "").strip(),
                }

            name = (element.findtext("Name") or "").strip() or None
            title = (element.findtext("Title") or "").strip() or name
            children = element.findall("Layer")

            layers.append({
                "name": name,
                "title": title,
                "crs": crs,
                "dimensions": dimensions,
                "leaf": not children,
                "depth": depth
            })

            for child in children:
                walk(child, crs, dimensions, depth + 1)

        top = capability.find("Layer")

        if top is not None:
            walk(top, set(), {}, 0)

        return version, formats, layers

    def choose_wms_layers(self, product, layers, layer_filter):

        named = [l for l in layers if l["name"]]

        if not named:
            raise QgsProcessingException("Der WMS enthält keine Layer.")

        tokens = self.filter_tokens(layer_filter)

        if tokens:
            chosen = [
                l for l in named
                if any(t in l["name"].lower() or t in (l["title"] or "")
                       .lower() for t in tokens)
            ]
            if not chosen:
                raise QgsProcessingException(
                    "Der Layerfilter passt zu keinem WMS-Layer. Vorhanden: "
                    + ", ".join(f"{l['name']} ({l['title']})"
                                for l in named[:40])
                )
            # Kartenreihenfolge: erster Layer liegt unten
            return list(reversed(chosen))

        if product.get("layers"):
            selected = [l for l in named if l["name"] in product["layers"]]
            if not selected:
                raise QgsProcessingException(
                    "Der im Produkt festgelegte WMS-Layer wurde im Dienst nicht gefunden. "
                    "Verfügbare Layer: " + ", ".join(l["name"] for l in named[:60])
                )
            return selected

        # Benannter Wurzellayer zeigt den ganzen Dienst
        if layers and layers[0]["name"]:
            return [layers[0]]

        leaves = [l for l in named if l["leaf"]]

        return list(reversed(leaves or named))

    def choose_wms_crs(self, chosen):

        common = None

        for layer in chosen:
            if layer["crs"]:
                common = (
                    set(layer["crs"]) if common is None
                    else common & layer["crs"]
                )

        if not common:
            return self.TARGET_CRS

        for candidate in (self.TARGET_CRS, "EPSG:3857", "EPSG:4258",
                          "EPSG:4326"):
            if candidate in common:
                return candidate

        return sorted(common)[0]

    def process_wms(
        self,
        product,
        geometry,
        clip_mode,
        layer_filter,
        wms_mode,
        wms_res,
        output_dir,
        context,
        feedback
    ):

        url = product["url"]

        feedback.pushInfo(f"WMS: {url}")

        session = self.new_session()

        # Nicht jeder ArcGIS-/GeoServer-Endpunkt verarbeitet WMS 1.3.0
        # zuverlässig. Zuerst 1.3.0, bei HTTP-/XML-Fehlern 1.1.1 testen.
        # Manche ArcGIS-Server liefern bei 1.3.0 HTTP 400, obwohl der
        # Dienst über WMS 1.1.1 erreichbar ist.
        content = None
        errors = []
        try:
            for requested_version in ("1.3.0", "1.1.1"):
                try:
                    response = session.get(
                        url,
                        params={"SERVICE": "WMS", "REQUEST": "GetCapabilities",
                                "VERSION": requested_version},
                        timeout=(20, 120),
                        headers={"Accept": "application/xml,text/xml,*/*"}
                    )
                    response.raise_for_status()
                    candidate = response.content
                    # Fehlerseiten und OGC-ServiceException nicht als
                    # gültige Capabilities akzeptieren.
                    root = ET.fromstring(candidate)
                    root_name = root.tag.split("}")[-1].lower()
                    if root_name not in ("wms_capabilities", "wmt_ms_capabilities"):
                        raise ValueError(
                            "Server lieferte kein WMS-Capabilities-XML "
                            f"(Root-Element: {root_name})"
                        )
                    content = candidate
                    feedback.pushInfo(
                        f"WMS-Capabilities erfolgreich mit Version {requested_version}."
                    )
                    break
                except (requests.RequestException, ET.ParseError, ValueError) as error:
                    errors.append(f"WMS {requested_version}: {error}")
                    continue
        finally:
            session.close()

        if content is None:
            raise QgsProcessingException(
                f"WMS nicht erreichbar bzw. GetCapabilities fehlgeschlagen: {url}\n"
                + "\n".join(errors)
            )

        try:
            version, formats, layers = self.parse_wms_capabilities(content)
        except ET.ParseError as error:
            raise QgsProcessingException(
                f"WMS-Capabilities nicht lesbar: {error}"
            )

        chosen = self.choose_wms_layers(product, layers, layer_filter)

        layer_names = [l["name"] for l in chosen]

        feedback.pushInfo(
            "WMS-Layer: " + ", ".join(
                f"{l['name']} ({l['title']})" for l in chosen
            )
        )

        # Zeitvariable WMS-Layer (insbesondere DWD-Radar) explizit mit
        # dem in GetCapabilities veröffentlichten Standardzeitpunkt abrufen.
        wms_time = None
        for selected_layer in chosen:
            time_dimension = (selected_layer.get("dimensions") or {}).get("time", {})
            candidate = (time_dimension.get("default") or "").strip()
            if candidate:
                wms_time = candidate
                break
        if wms_time:
            feedback.pushInfo(f"WMS-Zeitdimension TIME: {wms_time}")

        crs = self.choose_wms_crs(chosen)

        image_format = next(
            (f for f in ("image/png", "image/png; mode=8bit",
                         "image/jpeg") if f in formats),
            formats[0] if formats else "image/png"
        )

        outputs = []
        title = f"{product['source']} {product['name']}"

        # ---------------- Live-Layer ----------------

        if wms_mode in (1, 2):

            parts = [
                "contextualWMSLegend=0",
                f"crs={crs}",
                "dpiMode=7",
                f"format={image_format}"
            ]

            for name in layer_names:
                parts.append(f"layers={name}")
                parts.append("styles=")

            if wms_time:
                parts.append(f"time={wms_time}")

            parts.append(f"url={url}")

            uri = "&".join(parts)

            self.queue_layer(
                QgsRasterLayer(uri, title, "wms"),
                title,
                f"{product['source']} WMS"
            )

            outputs.append(uri)

            # Live-Layer wird immer geladen, unabhängig von der Option
            self.force_load = True

        # ---------------- GeoTIFF ----------------

        if wms_mode in (0, 2):

            res = wms_res if wms_res and wms_res > 0 else product["res"]

            bounds = geometry.boundingBox()

            width = math.ceil(bounds.width() / res)
            height = math.ceil(bounds.height() / res)

            if max(width, height) > self.MAX_WMS_PIXELS:
                factor = max(width, height) / self.MAX_WMS_PIXELS
                res *= factor
                width = math.ceil(bounds.width() / res)
                height = math.ceil(bounds.height() / res)
                feedback.pushWarning(
                    f"Gebiet zu groß für die gewählte Auflösung; "
                    f"Auflösung auf {res:.2f} m/Pixel vergröbert."
                )

            # Rechteck auf das Pixelraster ausrichten
            x_min = math.floor(bounds.xMinimum() / res) * res
            y_min = math.floor(bounds.yMinimum() / res) * res
            x_max = x_min + width * res
            y_max = y_min + height * res

            request_box = QgsRectangle(x_min, y_min, x_max, y_max)

            if crs != self.TARGET_CRS:
                transform = QgsCoordinateTransform(
                    QgsCoordinateReferenceSystem(self.TARGET_CRS),
                    QgsCoordinateReferenceSystem(crs),
                    context.transformContext()
                )
                request_box = transform.transformBoundingBox(request_box)
                feedback.pushInfo(
                    f"Dienst bietet kein {self.TARGET_CRS}; Abruf in {crs} "
                    "und Umprojektion."
                )

            xml_path = os.path.join(output_dir, f"{product['key']}_wms.xml")

            self.write_gdal_wms_xml(
                xml_path, url, version, crs, image_format, layer_names,
                request_box, width, height, wms_time
            )

            output_tif = os.path.join(output_dir, f"{product['key']}.tif")

            self.remove_output(output_tif)

            feedback.pushInfo(
                f"GeoTIFF: {width} x {height} px bei {res:g} m/Pixel ..."
            )

            warp_options = {
                "format": "GTiff",
                "dstSRS": self.TARGET_CRS,
                "xRes": res,
                "yRes": res,
                "targetAlignedPixels": True,
                "resampleAlg": "near" if crs == self.TARGET_CRS
                else "bilinear",
                "dstAlpha": True,
                "multithread": True,
                "creationOptions": [
                    "TILED=YES",
                    "COMPRESS=DEFLATE",
                    "BIGTIFF=IF_SAFER"
                ]
            }

            mask_path = None

            if clip_mode == 0:
                warp_options["outputBounds"] = (x_min, y_min, x_max, y_max)
            else:
                mask_path = os.path.join(
                    output_dir, f"{product['key']}_Maske.geojson"
                )
                self.create_mask(geometry, mask_path)
                warp_options["cutlineDSName"] = mask_path
                warp_options["cropToCutline"] = True

            def progress(complete, message, data):
                feedback.setProgress(int(complete * 100))
                return 0 if feedback.isCanceled() else 1

            warp_options["callback"] = progress

            try:
                result = gdal.Warp(
                    output_tif,
                    xml_path,
                    options=gdal.WarpOptions(**warp_options)
                )
                if result is None:
                    raise QgsProcessingException("GDAL-Warp ohne Ergebnis.")
                result.FlushCache()
                result = None
            except Exception as error:
                self._check_product_control(feedback)
                if feedback.isCanceled():
                    return None
                raise QgsProcessingException(
                    f"WMS-Export fehlgeschlagen: {error}"
                )
            finally:
                for path in (xml_path, mask_path):
                    if path and os.path.exists(path):
                        os.remove(path)

            outputs.append(output_tif)

            self.queue_layer(
                QgsRasterLayer(output_tif, f"{title} (GeoTIFF)"),
                f"{title} (GeoTIFF)",
                f"{product['source']} WMS"
            )

        return outputs

    def write_gdal_wms_xml(
        self,
        xml_path,
        url,
        version,
        crs,
        image_format,
        layer_names,
        box,
        width,
        height,
        time_value=None
    ):

        crs_tag = "CRS" if version >= "1.3" else "SRS"
        server_url = url + "?"
        if time_value:
            from urllib.parse import quote
            server_url = url + "?TIME=" + quote(str(time_value), safe="/:.,+-") + "&"

        xml = f"""<GDAL_WMS>
  <Service name="WMS">
    <Version>{xml_escape(version)}</Version>
    <ServerUrl>{xml_escape(server_url)}</ServerUrl>
    <{crs_tag}>{crs}</{crs_tag}>
    <ImageFormat>{xml_escape(image_format)}</ImageFormat>
    <Transparent>TRUE</Transparent>
    <Layers>{xml_escape(",".join(layer_names))}</Layers>
    <Styles>{"," * (len(layer_names) - 1)}</Styles>
  </Service>
  <DataWindow>
    <UpperLeftX>{box.xMinimum()!r}</UpperLeftX>
    <UpperLeftY>{box.yMaximum()!r}</UpperLeftY>
    <LowerRightX>{box.xMaximum()!r}</LowerRightX>
    <LowerRightY>{box.yMinimum()!r}</LowerRightY>
    <SizeX>{width}</SizeX>
    <SizeY>{height}</SizeY>
  </DataWindow>
  <Projection>{crs}</Projection>
  <BandsCount>4</BandsCount>
  <BlockSizeX>1024</BlockSizeX>
  <BlockSizeY>1024</BlockSizeY>
  <OverviewCount>0</OverviewCount>
  <MaxConnections>4</MaxConnections>
  <Timeout>120</Timeout>
  <UserAgent>{xml_escape(self.USER_AGENT)}</UserAgent>
  <ZeroBlockHttpCodes>204,404</ZeroBlockHttpCodes>
  <ZeroBlockOnServerException>true</ZeroBlockOnServerException>
</GDAL_WMS>
"""

        with open(xml_path, "w", encoding="utf-8") as file:
            file.write(xml)

    # --------------------------------------------------------
    # ALKIS: GEMARKUNGEN ERMITTELN
    # --------------------------------------------------------

    def parse_gemarkungen(self, text):

        """
        Liest manuelle Eingaben: '088355_Ringingen', '088355 Ringingen'
        oder einen kompletten Download-Link.
        """

        entries = []

        for token in re.split(r"[;\n]+", text or ""):

            token = token.strip()

            if not token:
                continue

            decoded = unquote(token)

            match = re.search(
                r"ALKIS-oE_(\d{6})_(.+?)_(?:nas|shp)\.zip",
                decoded
            )

            if match is None:
                match = re.match(r"^(\d{6})[\s_:\-]+(.+)$", decoded)

            if match is None:
                raise QgsProcessingException(
                    f"Gemarkung nicht erkannt: '{token}'. Erwartet: "
                    "Schlüssel und Name, z. B. 088355_Ringingen, "
                    "oder ein Download-Link."
                )

            entries.append((match.group(1), match.group(2).strip()))

        return list(dict.fromkeys(entries))

    def read_gemarkung_fields(self, feature):

        """
        Ermittelt Schlüssel (6-stellig, 08....) und Name einer Gemarkung
        aus den Attributen eines WFS-Objekts. Die Feldnamen des Dienstes
        sind nicht dokumentiert, daher wird nach Mustern gesucht.
        """

        definition = feature.GetDefnRef()

        values = {}

        for index in range(definition.GetFieldCount()):
            values[definition.GetFieldDefn(index).GetName()] = (
                feature.GetField(index)
            )

        def text_of(value):
            return "" if value is None else str(value).strip()

        key = None

        for name, value in values.items():
            if re.fullmatch(r"08\d{4}", text_of(value)):
                key = text_of(value)
                break

        if key is None:
            for name, value in values.items():
                lowered = name.lower()
                if (
                    "gemarkung" in lowered
                    and any(
                        t in lowered
                        for t in ("nummer", "nr", "schl", "id")
                    )
                    and re.fullmatch(r"\d{1,4}", text_of(value))
                ):
                    key = "08" + text_of(value).zfill(4)
                    break

        gemarkung_name = None

        for preferred in ("gemarkungsname", "gmk_name", "gemarkung",
                          "bezeichnung", "name"):

            for name, value in values.items():

                candidate = text_of(value)

                if (
                    preferred in name.lower()
                    and candidate
                    and not re.fullmatch(r"[\d\s]+", candidate)
                    and "gemeinde" not in name.lower()
                ):
                    gemarkung_name = candidate
                    break

            if gemarkung_name:
                break

        if key is None or gemarkung_name is None:
            raise QgsProcessingException(
                "Schlüssel/Name der Gemarkung konnten aus den WFS-"
                f"Attributen nicht gelesen werden: {values}\n"
                "Bitte die Gemarkungen manuell eintragen, "
                "z. B. 088355_Ringingen."
            )

        return key, gemarkung_name, values

    def find_gemarkungen(self, geometry, context, feedback):

        feedback.pushInfo(
            "ALKIS: Gemarkungen im Gebiet über den WFS ermitteln ..."
        )

        manual_hint = (
            "Bitte die Gemarkungen manuell eintragen, "
            "z. B. 088355_Ringingen."
        )

        try:
            source = gdal.OpenEx(
                "WFS:" + self.GEMARKUNG_WFS,
                gdal.OF_VECTOR,
                open_options=["PAGING_ALLOWED=YES", "PAGE_SIZE=1000"]
            )
        except Exception as error:
            raise QgsProcessingException(
                f"Gemarkungsgrenzen-WFS nicht erreichbar: {error}\n"
                + manual_hint
            )

        names = [
            source.GetLayer(i).GetName()
            for i in range(source.GetLayerCount())
        ]

        candidates = [
            n for n in names
            if "gemarkung" in n.lower() and "label" not in n.lower()
        ]

        if not candidates:
            raise QgsProcessingException(
                f"Kein Gemarkungs-Layer im WFS gefunden ({names}). "
                + manual_hint
            )

        candidates.sort(key=lambda n: 0 if "vertrieb" in n.lower() else 1)

        for layer_name in candidates:

            layer = source.GetLayerByName(layer_name)

            spatial_ref = layer.GetSpatialRef()

            if spatial_ref is not None:
                layer_crs = QgsCoordinateReferenceSystem.fromWkt(
                    spatial_ref.ExportToWkt()
                )
            else:
                layer_crs = QgsCoordinateReferenceSystem(self.TARGET_CRS)

            area = QgsGeometry(geometry)

            transform = QgsCoordinateTransform(
                QgsCoordinateReferenceSystem(self.TARGET_CRS),
                layer_crs,
                context.transformContext()
            )

            if area.transform(transform) != 0:
                raise QgsProcessingException(
                    "Koordinatentransformation fehlgeschlagen."
                )

            box = area.boundingBox()

            layer.SetSpatialFilterRect(
                box.xMinimum(),
                box.yMinimum(),
                box.xMaximum(),
                box.yMaximum()
            )

            area_size = area.area()

            found = {}

            for feature in layer:

                ogr_geom = feature.GetGeometryRef()

                if ogr_geom is None:
                    continue

                overlap = self.only_polygons(
                    QgsGeometry.fromWkt(ogr_geom.ExportToWkt())
                    .intersection(area)
                )

                # Gemarkungen, die das Gebiet nur berühren, ignorieren
                if overlap.isEmpty() or overlap.area() < area_size * 1e-5:
                    continue

                key, gemarkung_name, values = self.read_gemarkung_fields(
                    feature
                )

                if key not in found:
                    feedback.pushInfo(
                        f"Gemarkung gefunden: {key} {gemarkung_name}"
                    )
                    found[key] = gemarkung_name

            if found:
                return list(found.items())

        raise QgsProcessingException(
            "Im WFS wurde keine Gemarkung für das Gebiet gefunden "
            "(Gebiet außerhalb Baden-Württembergs?). " + manual_hint
        )

    # --------------------------------------------------------
    # ALKIS (VEKTOR) -> GEOPACKAGE
    # --------------------------------------------------------

    def process_alkis(
        self,
        geometry,
        clip_mode,
        vector_clip,
        alkis_format,
        manual_text,
        output_dir,
        delete_tiles,
        context,
        feedback
    ):

        file_format = "nas" if alkis_format == 0 else "shp"

        if file_format == "nas" and gdal.GetDriverByName("NAS") is None:
            raise QgsProcessingException(
                "Dein GDAL hat keinen NAS-Treiber. "
                "Bitte das Format 'Shape' wählen."
            )

        if (manual_text or "").strip():
            entries = self.parse_gemarkungen(manual_text)
            feedback.pushInfo(
                f"{len(entries)} Gemarkung(en) manuell angegeben."
            )
        else:
            entries = self.find_gemarkungen(geometry, context, feedback)

        if not entries:
            raise QgsProcessingException("Keine Gemarkung angegeben.")

        alkis_dir = os.path.join(output_dir, "ALKIS")
        zip_dir = os.path.join(alkis_dir, "ZIP")
        work_dir = os.path.join(alkis_dir, "Entpackt")

        os.makedirs(zip_dir, exist_ok=True)
        os.makedirs(work_dir, exist_ok=True)

        out_path = os.path.join(output_dir, "ALKIS.gpkg")

        self.remove_output(out_path)

        session = self.new_session()

        extensions = (
            (".shp",) if file_format == "shp" else (".xml", ".gml")
        )

        written = 0

        try:

            for number, (key, name) in enumerate(entries):

                self._check_product_control(feedback)
                if feedback.isCanceled():
                    break

                feedback.setProgress(int(number / len(entries) * 90))

                url = (
                    f"{OPENGEODATA}/alkis/"
                    f"ALKIS-oE_{key}_{quote(name)}_{file_format}.zip"
                )

                safe_name = re.sub(r"[^\w.-]", "_", name)

                zip_path = self.download_file(
                    url,
                    os.path.join(
                        zip_dir,
                        f"ALKIS-oE_{key}_{safe_name}_{file_format}.zip"
                    ),
                    session,
                    feedback
                )

                if zip_path is None:
                    continue

                target = os.path.join(work_dir, key)

                os.makedirs(target, exist_ok=True)

                with zipfile.ZipFile(zip_path, "r") as archive:

                    for member in archive.namelist():

                        base = os.path.basename(member)

                        if not base:
                            continue

                        with archive.open(member, "r") as src:
                            with open(
                                os.path.join(target, base), "wb"
                            ) as dst:
                                shutil.copyfileobj(src, dst)

                sources = sorted(
                    f for f in os.listdir(target)
                    if f.lower().endswith(extensions)
                )

                if not sources:
                    feedback.pushWarning(
                        f"Keine {file_format.upper()}-Datei in "
                        f"{os.path.basename(zip_path)}"
                    )

                for filename in sources:

                    feedback.pushInfo(
                        f"Konvertiere {key} {name}: {filename}"
                    )

                    written += self.convert_to_gpkg(
                        os.path.join(target, filename),
                        out_path,
                        geometry,
                        clip_mode,
                        feedback,
                        clip=vector_clip,
                        force_srs=True
                    )

        finally:
            session.close()

        self._check_product_control(feedback)
        if feedback.isCanceled():
            return None

        if written == 0 or not os.path.exists(out_path):
            raise QgsProcessingException(
                "Es konnten keine ALKIS-Daten geladen werden. "
                "Prüfe Gemarkungsschlüssel und -name (404-Hinweise im "
                "Log) oder wähle das andere Datenformat."
            )

        if clip_mode == 1 and not vector_clip:
            self.filter_features(out_path, geometry, feedback)

        self.finish_gpkg(out_path, feedback)

        self.add_vector_outputs(out_path, "LGL ALKIS")

        if delete_tiles:
            self.cleanup_files(
                feedback,
                directories=[zip_dir, alkis_dir],
                remove_trees=[work_dir]
            )

        return [out_path]

    def create_combined_vector_gpkg(self, paths, output_path, feedback):
        """Kopiert Vektorlayer aus Einzel-GeoPackages in ein gemeinsames GPKG.

        Die einzelnen Layer bleiben getrennte Tabellen; Geometrietypen und
        Attributschemata werden dadurch nicht unzulässig vermischt.
        """
        vector_paths = [
            path for path in paths
            if isinstance(path, str) and path.lower().endswith(".gpkg")
            and os.path.isfile(path) and os.path.abspath(path) != os.path.abspath(output_path)
        ]
        if not vector_paths:
            feedback.pushInfo("Gemeinsames GeoPackage: keine Vektor-GeoPackages vorhanden.")
            return None
        self.remove_output(output_path)
        driver = ogr.GetDriverByName("GPKG")
        target_ds = driver.CreateDataSource(output_path)
        if target_ds is None:
            raise QgsProcessingException(
                "Gemeinsames GeoPackage konnte nicht erstellt werden."
            )
        copied = 0
        used_names = set()
        try:
            for gpkg in vector_paths:
                source_ds = ogr.Open(gpkg, 0)
                if source_ds is None:
                    feedback.pushWarning(f"Nicht lesbares GeoPackage übersprungen: {gpkg}")
                    continue
                for layer_index in range(source_ds.GetLayerCount()):
                    source_layer = source_ds.GetLayer(layer_index)
                    base_name = _key(os.path.splitext(os.path.basename(gpkg))[0])
                    layer_name = _key(source_layer.GetName())
                    candidate = (base_name + "_" + layer_name)[:60]
                    suffix = 1
                    unique_name = candidate
                    while unique_name.lower() in used_names:
                        suffix += 1
                        unique_name = f"{candidate[:54]}_{suffix}"
                    result = target_ds.CopyLayer(source_layer, unique_name)
                    if result is None:
                        feedback.pushWarning(
                            f"Layer konnte nicht in gemeinsames GeoPackage kopiert werden: "
                            f"{source_layer.GetName()} ({gpkg})"
                        )
                        continue
                    used_names.add(unique_name.lower())
                    copied += 1
                source_ds = None
            target_ds = None
        except Exception:
            target_ds = None
            try:
                if os.path.exists(output_path):
                    os.remove(output_path)
            except OSError:
                pass
            raise
        if copied == 0:
            try:
                os.remove(output_path)
            except OSError:
                pass
            feedback.pushWarning("Gemeinsames GeoPackage enthält keine kopierten Layer.")
            return None
        feedback.pushInfo(
            f"Gemeinsames GeoPackage erstellt: {copied} Layer in {output_path}"
        )
        return output_path

    # --------------------------------------------------------
    # HAUPTVERARBEITUNG
    # --------------------------------------------------------

    def _preflight_product(self, product, aoi_geometry, feedback):
        """Prüft Erreichbarkeit und – falls Metadaten vorhanden – AOI-Abdeckung.

        Die Prüfung ist bewusst nicht blockierend: einige Dienste beantworten
        Capabilities-Anfragen anders als ihre eigentlichen Download-Endpunkte.
        """
        url = product.get("url", "")
        mode = product.get("mode", "")
        result = {"availability": "nicht geprüft", "coverage": "nicht prüfbar",
                  "http_status": None, "etag": None, "last_modified": None,
                  "checked_at": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
                  "message": ""}
        if mode in ("tiles", "alkis") or not url:
            result["availability"] = "Downloadpfad vorhanden"
            result["message"] = "Kachel-/Gemarkungsdownload; konkrete Datei-URLs entstehen aus dem Bearbeitungsgebiet."
            return result

        session = self.new_session()
        try:
            if product.get("service") == "wfs":
                if product.get("source") in ("LUBW", "BfG") or mode == "arcgis_rest":
                    rest_url = self.arcgis_rest_base(url) if "/WFSServer" in url else url.rstrip("/")
                    response = session.get(rest_url, params={"f": "json"}, timeout=(12, 30))
                    response.raise_for_status()
                    data = response.json()
                    result["coverage"] = self._extent_intersects_aoi(data.get("fullExtent"), aoi_geometry, data.get("fullExtent", {}).get("spatialReference", {}))
                else:
                    response = session.get(url, params={"SERVICE": "WFS", "REQUEST": "GetCapabilities"}, timeout=(12, 30))
                    response.raise_for_status()
                    result["coverage"] = self._ogc_capabilities_coverage(response.content, "wfs", aoi_geometry)
            elif product.get("service") == "wms":
                response = session.get(url, params={"SERVICE": "WMS", "REQUEST": "GetCapabilities", "VERSION": "1.1.1"}, timeout=(12, 30))
                response.raise_for_status()
                result["coverage"] = self._ogc_capabilities_coverage(response.content, "wms", aoi_geometry)
            elif mode == "inaturalist":
                response = session.get(url, params={"per_page": 1}, timeout=(12, 30))
                response.raise_for_status()
                result["coverage"] = "gebietsbasiert über API-Abfrage"
            else:
                # Direkte Datei-URLs: HEAD liefert häufig ETag/Last-Modified.
                response = session.head(url, allow_redirects=True, timeout=(12, 30))
                if response.status_code in (403, 405):
                    response = session.get(url, stream=True, allow_redirects=True, timeout=(12, 30))
                response.raise_for_status()
                result["coverage"] = "wird beim räumlichen Zuschnitt geprüft"
            result["availability"] = "erreichbar"
            result["http_status"] = response.status_code
            result["etag"] = response.headers.get("ETag")
            result["last_modified"] = response.headers.get("Last-Modified")
            result["message"] = "Dienst/Quelle antwortet."
        except Exception as error:
            result["availability"] = "Warnung"
            result["message"] = str(error)[:500]
            feedback.pushWarning(f"Vorprüfung {product.get('name')}: {error}")
        finally:
            session.close()
        return result

    def _extent_intersects_aoi(self, extent, aoi_geometry, spatial_ref=None):
        try:
            if not extent:
                return "keine Ausdehnung in Metadaten"
            xmin, ymin = float(extent["xmin"]), float(extent["ymin"])
            xmax, ymax = float(extent["xmax"]), float(extent["ymax"])
            wkid = (spatial_ref or {}).get("latestWkid") or (spatial_ref or {}).get("wkid") or 25832
            source_crs = QgsCoordinateReferenceSystem(f"EPSG:{int(wkid)}")
            target_crs = QgsCoordinateReferenceSystem(self.TARGET_CRS)
            rect = QgsRectangle(xmin, ymin, xmax, ymax)
            if source_crs.isValid() and source_crs != target_crs:
                transform = QgsCoordinateTransform(source_crs, target_crs, QgsCoordinateTransformContext())
                rect = transform.transformBoundingBox(rect)
            return "im Gebiet" if aoi_geometry.boundingBox().intersects(rect) else "außerhalb des Gebiets"
        except Exception:
            return "Ausdehnung vorhanden, Vergleich nicht möglich"

    def _ogc_capabilities_coverage(self, content, service, aoi_geometry):
        try:
            root = ET.fromstring(content)
            boxes = []
            if service == "wfs":
                for node in root.iter():
                    tag = node.tag.split("}")[-1].lower()
                    if tag == "wgs84boundingbox":
                        lower = next((x.text for x in node if x.tag.split("}")[-1].lower() == "lowercorner"), None)
                        upper = next((x.text for x in node if x.tag.split("}")[-1].lower() == "uppercorner"), None)
                        if lower and upper:
                            lo, hi = list(map(float, lower.split()[:2])), list(map(float, upper.split()[:2]))
                            boxes.append((lo[0], lo[1], hi[0], hi[1], 4326))
                    elif tag == "latlongboundingbox":
                        attrs = {k.lower(): float(v) for k, v in node.attrib.items() if k.lower() in ("minx", "miny", "maxx", "maxy")}
                        if len(attrs) == 4:
                            boxes.append((attrs["minx"], attrs["miny"], attrs["maxx"], attrs["maxy"], 4326))
            else:
                for node in root.iter():
                    if node.tag.split("}")[-1].lower() == "ex_geographicboundingbox":
                        vals = {}
                        for child in node:
                            vals[child.tag.split("}")[-1].lower()] = float(child.text)
                        if len(vals) == 4:
                            boxes.append((vals["westboundlongitude"], vals["southboundlatitude"], vals["eastboundlongitude"], vals["northboundlatitude"], 4326))
            if not boxes:
                return "keine Ausdehnung in Capabilities"
            aoi = QgsGeometry(aoi_geometry)
            target = QgsCoordinateReferenceSystem(self.TARGET_CRS)
            wgs84 = QgsCoordinateReferenceSystem("EPSG:4326")
            transform = QgsCoordinateTransform(wgs84, target, QgsCoordinateTransformContext())
            for xmin, ymin, xmax, ymax, wkid in boxes:
                rect = QgsRectangle(xmin, ymin, xmax, ymax)
                rect = transform.transformBoundingBox(rect)
                if aoi.boundingBox().intersects(rect):
                    return "im Gebiet"
            return "außerhalb des Gebiets (laut Dienstmetadaten)"
        except Exception:
            return "Ausdehnung vorhanden, Vergleich nicht möglich"

    def _run_preflight(self, product_indices, geometry, output_root, feedback):
        """Vorabprüfung plus Vergleich mit dem letzten Downloadmanifest."""
        previous = {}
        manifest_path = os.path.join(output_root, "download_manifest.json")
        try:
            with open(manifest_path, "r", encoding="utf-8") as stream:
                manifest = json.load(stream)
            for entry in manifest.get("downloads", []):
                previous[(entry.get("catalog_label"), entry.get("source_url"))] = entry
        except Exception:
            pass
        checks = []
        feedback.pushInfo("Vorprüfung: Erreichbarkeit und räumliche Abdeckung ...")
        for idx in product_indices:
            self._check_product_control(feedback)
            product = PRODUCTS[idx]
            check = self._preflight_product(product, geometry, feedback)
            old = previous.get((product.get("label"), product.get("url")))
            if old:
                old_validator = old.get("source_validator") or {}
                current_validator = {"etag": check.get("etag"), "last_modified": check.get("last_modified")}
                if current_validator.get("etag") and old_validator.get("etag") == current_validator.get("etag"):
                    check["update"] = "Quelle unverändert laut ETag; Daten werden trotzdem neu abgerufen"
                elif current_validator.get("last_modified") and old_validator.get("last_modified") == current_validator.get("last_modified"):
                    check["update"] = "Quelle unverändert laut Last-Modified; Daten werden trotzdem neu abgerufen"
                elif current_validator.get("etag") or current_validator.get("last_modified"):
                    check["update"] = "Änderung möglich – Aktualisierung wird heruntergeladen"
                else:
                    check["update"] = "kein verlässlicher Versionsindikator – erneuter Download"
            else:
                check["update"] = "Erstdownload / kein Vergleichsstand"
            check.update({"index": idx, "product": product.get("name"), "label": product.get("label"),
                          "source_url": product.get("url")})
            checks.append(check)
            status = "bereit" if check["availability"] in ("erreichbar", "Downloadpfad vorhanden") else "Warnung"
            self._set_dataset_status(idx, status, f"Quelle: {check['availability']}; Abdeckung: {check['coverage']}; {check['update']}")
        # HTML-Bericht ist ein technisches Protokoll, keine fachliche Auswertung.
        report_path = os.path.join(output_root, "download_preflight.html")
        import html
        rows = []
        for item in checks:
            rows.append("<tr><td>{}</td><td>{}</td><td>{}</td><td>{}</td><td>{}</td></tr>".format(
                html.escape(str(item.get("product", ""))), html.escape(str(item.get("availability", ""))),
                html.escape(str(item.get("coverage", ""))), html.escape(str(item.get("update", ""))),
                html.escape(str(item.get("message", "")))))
        doc = "<!doctype html><html lang='de'><meta charset='utf-8'><title>Download-Vorprüfung</title><style>body{{font:14px sans-serif;margin:2rem}}table{{border-collapse:collapse;width:100%}}td,th{{border:1px solid #ccc;padding:.5rem;text-align:left}}th{{background:#eee}}</style><h1>Download-Vorprüfung</h1><p>Technische Erreichbarkeit und verfügbare Dienst-Ausdehnungen für das ausgewählte Bearbeitungsgebiet.</p><table><tr><th>Datensatz</th><th>Quelle</th><th>Abdeckung</th><th>Aktualität</th><th>Hinweis</th></tr>{}</table></html>".format("".join(rows))
        with open(report_path, "w", encoding="utf-8") as stream:
            stream.write(doc)
        feedback.pushInfo(f"Vorprüfungsbericht: {report_path}")
        return checks

    def processAlgorithm(self, parameters, context, feedback):

        gdal.UseExceptions()
        layer = self.parameterAsVectorLayer(parameters, self.INPUT, context)
        if layer is not None and layer.geometryType() != Qgis.GeometryType.Polygon:
            raise QgsProcessingException("Der Quelllayer muss ein Polygonlayer sein.")

        try:
            product_indices = self.parameterAsEnums(parameters, self.PRODUCT, context)
        except Exception:
            product_indices = []
        if not product_indices:
            raw_selection = parameters.get(self.PRODUCT, [])
            if isinstance(raw_selection, (list, tuple)):
                product_indices = [int(v) for v in raw_selection]
            elif raw_selection not in (None, ""):
                product_indices = [int(raw_selection)]
        product_indices = list(dict.fromkeys(
            int(i) for i in product_indices
            if 0 <= int(i) < len(PRODUCTS)
        ))
        if not product_indices:
            raise QgsProcessingException(
                "Bitte mindestens ein Produkt / einen Dienst auswählen."
            )

        selected_products = [PRODUCTS[index] for index in product_indices]
        clip_mode = self.parameterAsEnum(parameters, self.CLIP_MODE, context)
        output_root = self.parameterAsString(parameters, self.OUTPUT_FOLDER, context)
        if not output_root:
            raise QgsProcessingException("Kein Ausgabeordner angegeben.")
        os.makedirs(output_root, exist_ok=True)

        # Laufsteuerung als eigenes, nicht-modales Fenster in QGIS.
        self.dataset_status = {}
        self._selected_product_indices = list(product_indices)
        for idx in product_indices:
            product = PRODUCTS[idx]
            self.dataset_status[str(idx)] = {
                "product": product.get("name", product.get("label", str(idx))),
                "label": product.get("label", ""), "status": "wartend", "message": ""
            }
        self.run_paused = False
        self._active_product_index = None
        self.control_bridge = None
        if HAS_QT_CONTROL and QApplication.instance() is not None:
            app = QApplication.instance()
            self.control_bridge = _DownloadControlBridge([
                {"index": idx, "name": PRODUCTS[idx].get("name", ""),
                 "label": PRODUCTS[idx].get("label", "")} for idx in product_indices
            ])
            self.control_bridge.show()
        self._write_run_status()

        add_to_project = self.parameterAsBoolean(parameters, self.ADD_TO_PROJECT, context)
        delete_tiles = self.parameterAsBoolean(parameters, self.DELETE_TILES, context)
        vector_clip = self.parameterAsBoolean(parameters, self.VECTOR_CLIP, context)
        layer_filter = self.parameterAsString(parameters, self.LAYER_FILTER, context)
        utm32_tile_ids_text = self.parameterAsString(parameters, self.UTM32_TILE_IDS, context)
        utm32_tile_ids = [value.strip() for value in re.split(r"[,;\n]+", utm32_tile_ids_text or "") if value.strip()]
        invalid_tile_ids = [
            value for value in utm32_tile_ids
            if not (
                re.fullmatch(r"(?:1|5|10|20)kmE\d{4,6}N\d{4,6}", value, re.IGNORECASE)
                or re.fullmatch(r"(?:32)?\d{3}-\d{4}", value, re.IGNORECASE)
                or re.fullmatch(r"\d{4}-\d{3}", value)
            )
        ]
        if invalid_tile_ids:
            raise QgsProcessingException(
                "Ungültige Kachelkennung(en). Unterstützt werden INSPIRE "
                "1kmE…N…, 5kmE…N…, 10kmE…N…, 20kmE…N… (EPSG:3035) "
                "oder LGL-UTM32 32510-5365 bzw. 3249-535: "
                + ", ".join(invalid_tile_ids)
            )
        if layer is None and any(p.get("name") == "KM-Kacheln UTM32" for p in selected_products) and not utm32_tile_ids:
            raise QgsProcessingException(
                "Für KM-Kacheln UTM32 ohne Bearbeitungsgebiet bitte mindestens "
                "eine Kachelkennung (z. B. 1kmE…N…, 5kmE…N…, 10kmE…N…, "
                "20kmE…N… oder 3249-535) eingeben."
            )
        wms_mode = self.parameterAsEnum(parameters, self.WMS_MODE, context)
        wms_res = self.parameterAsDouble(parameters, self.WMS_RES, context)
        alkis_format = self.parameterAsEnum(parameters, self.ALKIS_FORMAT, context)
        alkis_manual = self.parameterAsString(parameters, self.ALKIS_GEMARKUNGEN, context)
        output_structure = self.parameterAsEnum(parameters, self.OUTPUT_STRUCTURE, context)
        create_combined_gpkg = self.parameterAsBoolean(
            parameters, self.COMBINED_GPKG, context
        )
        inat_date_from = self.parameterAsDateTime(parameters, self.INAT_DATE_FROM, context)
        inat_date_to = self.parameterAsDateTime(parameters, self.INAT_DATE_TO, context)
        inat_month_value = self.parameterAsString(parameters, self.INAT_MONTH, context).strip()
        try:
            inat_months = [int(value) for value in inat_month_value.split(",") if value.strip()]
        except (TypeError, ValueError):
            inat_months = []
        inat_year = self.parameterAsString(parameters, self.INAT_YEAR, context).strip()
        inat_group_value = self.parameterAsString(parameters, self.INAT_GROUPS, context).strip()
        inat_auto_symbolize = self.parameterAsBoolean(parameters, self.INAT_AUTO_SYMBOLIZE, context)
        self.inat_auto_symbolize = bool(inat_auto_symbolize)
        inat_filters = {}
        try:
            if inat_date_from and inat_date_from.isValid():
                inat_filters["d1"] = inat_date_from.toString("yyyy-MM-dd")
            if inat_date_to and inat_date_to.isValid():
                inat_filters["d2"] = inat_date_to.toString("yyyy-MM-dd")
            if "d1" in inat_filters and "d2" in inat_filters and inat_filters["d1"] > inat_filters["d2"]:
                raise ValueError("Das Startdatum liegt nach dem Enddatum.")
            if any(month < 1 or month > 12 for month in inat_months):
                raise ValueError("Monate müssen zwischen 1 und 12 liegen.")
            if inat_months:
                inat_filters["months"] = sorted(set(inat_months))
            if inat_group_value:
                valid_groups = {"Animalia", "Aves", "Mammalia", "Reptilia", "Amphibia", "Actinopterygii", "Insecta", "Arachnida", "Mollusca", "Plantae", "Fungi"}
                selected_groups = [g.strip() for g in inat_group_value.split(",") if g.strip()]
                invalid_groups = [g for g in selected_groups if g not in valid_groups]
                if invalid_groups:
                    raise ValueError("Unbekannte Artgruppe(n): " + ", ".join(invalid_groups))
                inat_filters["groups"] = sorted(set(selected_groups))
            if inat_year:
                year_value = int(inat_year)
                if year_value < 1800 or year_value > 2200:
                    raise ValueError("Das Jahr muss zwischen 1800 und 2200 liegen.")
                inat_filters["year"] = year_value
            if inat_year and not inat_months:
                raise ValueError("Ein Jahr kann nur zusammen mit mindestens einem Monatsfilter verwendet werden.")
        except (ValueError, TypeError) as error:
            raise QgsProcessingException(f"Ungültiger iNaturalist-Zeitfilter: {error}")

        self.temp_files = set()
        self.load_layers = []
        self.force_load = False
        self.download_manifest = []
        self.x_offset = self.DEFAULT_OFFSET
        self.y_offset = self.DEFAULT_OFFSET

        feedback.pushInfo(
            f"Sammeldownload: {len(product_indices)} Produkt(e) ausgewählt."
        )
        feedback.pushInfo(
            f"Quelllayer: {layer.name()}" if layer is not None
            else "Quelllayer: keines (gezielte KM-Kachelsuche ohne Gebiet)"
        )
        feedback.pushInfo(f"Ausgabeordner: {output_root}")

        if layer is not None:
            feedback.pushInfo("1: Untersuchungsgebiet transformieren ...")
            geometry = self.get_geometry(layer, context, feedback)
            if clip_mode == 0:
                geometry = QgsGeometry.fromRect(geometry.boundingBox())
                feedback.pushInfo("Begrenzung: Layerausdehnung")
            else:
                feedback.pushInfo("Begrenzung: tatsächliche Polygongeometrien")
            preflight_results = self._run_preflight(
                product_indices, geometry, output_root, feedback
            )
        else:
            geometry = None
            feedback.pushWarning(
                "WARNUNG BESTÄTIGT: Es wird ohne räumliche Begrenzung geladen. "
                "WFS-/ArcGIS-Dienste liefern alle verfügbaren Objekte."
            )
            preflight_results = []

        all_outputs = []
        failed_products = []
        force_load_any = False
        source_urls = {
            "LGL": "LGL, www.lgl-bw.de",
            "LUBW": "LUBW, www.lubw.baden-wuerttemberg.de",
            "FVA": "FVA, www.fva-bw.de",
            "LGRB": "Regierungspräsidium Freiburg – LGRB, www.lgrb-bw.de",
            "BKG": "BKG, www.bkg.bund.de",
            "BfN": "Bundesamt für Naturschutz, www.bfn.de",
            "BfG": "Bundesanstalt für Gewässerkunde, www.bafg.de",
            "DWD": "Deutscher Wetterdienst, www.dwd.de",
            "iNaturalist": "iNaturalist, www.inaturalist.org",
        }

        queue = list(product_indices)
        number = 0
        while queue:
            # Manuelle Wiederholungen werden zwischen Datensätzen eingereiht.
            queue.extend(self._pending_manual_retries())
            if feedback.isCanceled():
                break
            product_index = queue.pop(0)
            number += 1
            product = PRODUCTS[product_index]
            self._active_product = product
            self._active_product_index = product_index
            self._set_dataset_status(product_index, "aktiv")
            if output_structure == 1:
                product_dir = os.path.join(output_root, _key(product["source"]))
            elif output_structure == 2:
                product_dir = os.path.join(output_root, _key(product["group"]))
            elif output_structure == 3:
                product_dir = os.path.join(
                    output_root, _key(product["source"]), _key(product["group"])
                )
            else:
                product_dir = output_root
            os.makedirs(product_dir, exist_ok=True)
            # Niemals bestehende Ergebnisdateien eines früheren Laufs ersetzen:
            # falls der Zielordner bereits belegt ist, einen neuen Laufordner verwenden.
            if os.listdir(product_dir):
                base_dir = product_dir
                suffix = 2
                while os.path.exists(f"{base_dir}_Lauf_{suffix}"):
                    suffix += 1
                product_dir = f"{base_dir}_Lauf_{suffix}"
                os.makedirs(product_dir, exist_ok=True)

            feedback.setProgress(min(99, int((number - 1) * 100 / max(len(product_indices), number))))
            try:
                feedback.setProgressText(f"Datensatz {number}/{len(product_indices)}: {product['name']}")
            except Exception:
                pass
            feedback.pushInfo("=" * 58)
            feedback.pushInfo(
                f"Sammeldownload {number}/{len(product_indices)}: {product['label']}"
            )
            feedback.pushInfo(f"Themengruppe: {product['group']}")
            self.force_load = False
            product_outputs = []

            try:
                self._check_product_control(feedback)
                if geometry is None and product.get("service") != "wfs":
                    raise QgsProcessingException(
                        "Dieses Produkt benötigt eine räumliche Ausdehnung. "
                        "Ohne Bearbeitungsgebiet wird es übersprungen; andere "
                        "WFS-/ArcGIS-Produkte können trotzdem unbegrenzt geladen werden."
                    )
                if product["service"] == "wfs" and product["source"] in ("LUBW", "BfG"):
                    product_outputs = self.process_arcgis_rest(
                        product, geometry, clip_mode, vector_clip, layer_filter,
                        product_dir, feedback
                    )
                elif product["service"] == "wfs":
                    product_outputs = self.process_wfs(
                        product, geometry, clip_mode, vector_clip, layer_filter,
                        product_dir, feedback,
                        tile_ids=(utm32_tile_ids if product.get("name") == "KM-Kacheln UTM32" else None)
                    )
                elif product.get("mode") == "inaturalist":
                    _inat_debug_log("Dispatch: iNaturalist-Produkt wird gestartet")
                    product_outputs = self.process_inaturalist(
                        product, geometry, clip_mode, product_dir, context, feedback,
                        inat_filters
                    )
                elif product["service"] == "wms":
                    product_outputs = self.process_wms(
                        product, geometry, clip_mode, layer_filter, wms_mode,
                        wms_res, product_dir, context, feedback
                    )
                elif product.get("mode") == "alkis":
                    product_outputs = self.process_alkis(
                        geometry, clip_mode, vector_clip, alkis_format,
                        alkis_manual, product_dir, delete_tiles, context, feedback
                    )
                elif product.get("mode") == "state":
                    product_outputs = self.process_state_file(
                        product, geometry, clip_mode, vector_clip, product_dir,
                        delete_tiles, feedback
                    )
                else:
                    product_outputs = self.process_tiles(
                        product, geometry, clip_mode, product_dir, delete_tiles,
                        feedback
                    )

                if product_outputs:
                    qa_results = (
                        self.validate_download_outputs(product_outputs, geometry, feedback)
                        if geometry is not None else []
                    )
                    all_outputs.extend(product_outputs)
                    self.download_manifest.append({
                        "product": product.get("name"),
                        "catalog_label": product.get("label"),
                        "provider": product.get("source"),
                        "theme": product.get("group"),
                        "service_type": product.get("service"),
                        "source_url": product.get("url"),
                        "source_validator": next((
                            {"etag": item.get("etag"), "last_modified": item.get("last_modified")}
                            for item in preflight_results if item.get("index") == product_index
                        ), {}),
                        "downloaded_at": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
                        "source_layer": layer.name() if layer is not None else None,
                        "clip_mode": (
                            "extent" if clip_mode == 0 else "polygon mask"
                        ) if geometry is not None else "no area; selected KM tiles only",
                        "target_crs": self.TARGET_CRS,
                        "outputs": list(product_outputs),
                        "quality_checks": qa_results,
                        "attribution": source_urls.get(product.get("source"), product.get("source")),
                    })
                    feedback.pushInfo(
                        f"{product['name']}: {len(product_outputs)} Ausgabe(n) erstellt."
                    )
                else:
                    failed_products.append((product.get("name", product["label"]),
                                            "keine Ausgabedatei erzeugt"))
            except ProductDownloadCancelled as error:
                self._set_dataset_status(product_index, "abgebrochen", str(error))
                failed_products.append((product.get("name", product["label"]), str(error)))
                feedback.pushWarning(
                    f"Einzeldownload abgebrochen; nächste Auswahl wird fortgesetzt: {product['name']}"
                )
            except Exception as error:
                if feedback.isCanceled():
                    self._set_dataset_status(product_index, "abgebrochen", str(error))
                    break
                self._set_dataset_status(product_index, "fehlgeschlagen", str(error))
                failed_products.append((product.get("name", product["label"]), str(error)))
                feedback.pushWarning(
                    f"Produkt fehlgeschlagen, Sammeldownload wird fortgesetzt: "
                    f"{product['name']} – {error}"
                )
            else:
                if product_outputs:
                    # Ein zuvor fehlgeschlagener/abgebrochener Versuch gilt nach
                    # erfolgreicher Wiederholung nicht länger als offener Fehler.
                    successful_name = product.get("name", product["label"])
                    failed_products[:] = [
                        item for item in failed_products if item[0] != successful_name
                    ]
                    self._set_dataset_status(product_index, "erfolgreich")
                else:
                    self._set_dataset_status(product_index, "fehlgeschlagen", "Keine Ausgabedatei erzeugt")

            force_load_any = force_load_any or bool(self.force_load)
            # Noch während der Lauf aktiv ist angeforderte Wiederholungen aufnehmen.
            queue.extend(self._pending_manual_retries())

        if create_combined_gpkg and all_outputs:
            combined_path = os.path.join(output_root, "Sammeldownload_Vektordaten.gpkg")
            try:
                combined_result = self.create_combined_vector_gpkg(
                    all_outputs, combined_path, feedback
                )
                if combined_result:
                    all_outputs.append(combined_result)
            except Exception as error:
                feedback.pushWarning(
                    f"Gemeinsames GeoPackage konnte nicht erstellt werden: {error}"
                )

        # Manifest im Wurzelverzeichnis ablegen, damit Herkunft und URLs
        # der heruntergeladenen Dateien nachvollziehbar bleiben.
        manifest_path = os.path.join(output_root, "download_manifest.json")
        try:
            with open(manifest_path, "w", encoding="utf-8") as stream:
                json.dump({
                    "created_at": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
                    "algorithm_version": "3.5.4",
                    "selected_products": len(product_indices),
                    "successful_products": len(self.download_manifest),
                    "failed_products": [
                        {"product": name, "error": error}
                        for name, error in failed_products
                    ],
                    "downloads": self.download_manifest,
                    "preflight": preflight_results,
                }, stream, ensure_ascii=False, indent=2)
            all_outputs.append(manifest_path)
        except Exception as error:
            feedback.pushWarning(f"Downloadmanifest konnte nicht geschrieben werden: {error}")

        preflight_path = os.path.join(output_root, "download_preflight.html")
        if os.path.exists(preflight_path):
            all_outputs.append(preflight_path)

        # Separates HTML-Dashboard mit Ergebnissen, Fehlern und Prüfstatus.
        dashboard_path = os.path.join(output_root, "download_dashboard.html")
        try:
            self.write_download_dashboard(dashboard_path, self.download_manifest, failed_products)
            all_outputs.append(dashboard_path)
            inventory_path = os.path.join(output_root, "datenbestand.html")
            self.write_data_inventory(inventory_path, output_root)
            all_outputs.append(inventory_path)
        except Exception as error:
            feedback.pushWarning(f"Download-Dashboard/Datenbestand konnte nicht geschrieben werden: {error}")

        if add_to_project or force_load_any:
            if not add_to_project:
                self.load_layers = [
                    item for item in self.load_layers
                    if item[0].providerType() == "wms"
                ]
            self.load_queued_layers(context, feedback)

        feedback.setProgress(100)
        for path in all_outputs:
            feedback.pushInfo(f"Ergebnis: {path}")
        feedback.pushInfo(
            f"Sammeldownload abgeschlossen: {len(self.download_manifest)} erfolgreich, "
            f"{len(failed_products)} fehlgeschlagen."
        )
        if failed_products and not self.download_manifest:
            details = "\n".join(f"- {name}: {error}" for name, error in failed_products)
            raise QgsProcessingException(
                "Keines der ausgewählten Produkte konnte heruntergeladen werden:\n" + details
            )
        if failed_products:
            feedback.pushWarning(
                "Einige Produkte konnten nicht geladen werden. Details stehen im "
                "Verarbeitungsprotokoll und in download_manifest.json."
            )
        self._active_product_index = None
        self._write_run_status()
        if self.control_bridge is not None:
            self.control_bridge.close()
        return {self.OUTPUT: ";".join(all_outputs)}

    # --------------------------------------------------------
    # ALGORITHMUS-ID
    # --------------------------------------------------------

    def createInstance(self):

        return LGLGeodatenDownload()
