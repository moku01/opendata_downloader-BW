# -*- coding: utf-8 -*-
from qgis.core import QgsProcessingProvider

from .geodaten_download_v2_0 import LGLGeodatenDownload


class GeodatenDownloadProvider(QgsProcessingProvider):
    """Processing-Provider für den OpenData Downloader BW."""

    def id(self):
        return "opendata_downloader_bw"

    def name(self):
        return "OpenData Downloader BW"

    def longName(self):
        return self.name()

    def loadAlgorithms(self):
        self.addAlgorithm(LGLGeodatenDownload())
