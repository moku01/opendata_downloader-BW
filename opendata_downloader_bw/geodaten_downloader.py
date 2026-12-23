# -*- coding: utf-8 -*-
from contextlib import suppress
import os

from qgis.core import QgsApplication
from qgis.PyQt import sip
from qgis.PyQt.QtCore import Qt
from qgis.PyQt.QtGui import QIcon
from qgis.PyQt.QtWidgets import QMessageBox

try:  # Qt6 (QGIS 4)
    from qgis.PyQt.QtGui import QAction
except ImportError:  # Qt5 (QGIS 3)
    from qgis.PyQt.QtWidgets import QAction

from .processing_provider.provider import GeodatenDownloadProvider
from .processing_provider.geodaten_download_v2_0 import LGLGeodatenDownload
from .tabbed_dialog import TabbedGeodatenDialog


class GeodatenDownloaderPlugin:
    """Plugin-Einstieg: Provider registrieren und tabbed Dialog öffnen."""

    def __init__(self, iface):
        self.iface = iface
        self.provider = None
        self.action = None

    def initGui(self):
        self.provider = GeodatenDownloadProvider()
        if not QgsApplication.processingRegistry().addProvider(self.provider):
            self.provider = None
            QMessageBox.warning(
                self.iface.mainWindow(),
                "OpenData Downloader BW",
                "Der Processing-Provider konnte nicht registriert werden. "
                "Bitte QGIS neu starten und das Plugin erneut aktivieren."
            )
            return

        self.action = QAction("OpenData Downloader BW (Basis / Erweitert)", self.iface.mainWindow())
        icon_path = os.path.join(os.path.dirname(__file__), "assets", "geodaten_downloader_icon.png")
        self.action.setIcon(QIcon(icon_path))
        self.action.setIconText("")  # Toolbar: nur das Symbol anzeigen; Menütext bleibt erhalten.
        self.action.setToolTip(
            "Öffnet den OpenData Downloader BW mit den Registerkarten Basis und Erweitert."
        )
        self.action.triggered.connect(self.run_dialog)
        self.iface.addPluginToMenu("&OpenData Downloader BW", self.action)
        self.iface.addToolBarIcon(self.action)

    def run_dialog(self):
        algorithm_id = "opendata_downloader_bw:geodaten_download_V3_2"
        registered = QgsApplication.processingRegistry().algorithmById(algorithm_id)
        if registered is not None:
            algorithm = registered.create()
        else:
            # Fallback: Der Algorithmus bleibt auch dann startbar, wenn ein
            # QGIS-Build die Provider-Registrierung verzögert bereitstellt.
            algorithm = LGLGeodatenDownload()
            algorithm.initAlgorithm()

        try:
            # Ein Dialog, der einen Hintergrundtask startet, darf niemals mit
            # exec() geöffnet werden: exec() erzeugt trotz setModal(False)
            # eine modale Ereignisschleife und blockiert andere Fenster.
            current = getattr(self, "_dialog", None)
            if current is not None:
                try:
                    if not sip.isdeleted(current):
                        current.show()
                        current.raise_()
                        current.activateWindow()
                        return
                except RuntimeError:
                    pass
                self._dialog = None

            dialog = TabbedGeodatenDialog(algorithm, self.iface.mainWindow())
            dialog._plugin_owner = self
            dialog.setAttribute(Qt.WidgetAttribute.WA_DeleteOnClose, True)
            self._dialog = dialog
            dialog.show()
            dialog.raise_()
            dialog.activateWindow()
        except Exception as error:
            QMessageBox.critical(
                self.iface.mainWindow(),
                "OpenData Downloader BW",
                "Der Dialog konnte nicht geöffnet werden:\n\n" + str(error)
            )

    def unload(self):
        if self.action is not None:
            self.iface.removePluginMenu("&OpenData Downloader BW", self.action)
            self.iface.removeToolBarIcon(self.action)
            self.action = None
        if getattr(self, "_dialog", None) is not None:
            with suppress(Exception):
                self._dialog.close()
            self._dialog = None
        if self.provider is not None:
            QgsApplication.processingRegistry().removeProvider(self.provider)
            self.provider = None
