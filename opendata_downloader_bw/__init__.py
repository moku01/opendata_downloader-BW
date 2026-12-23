# -*- coding: utf-8 -*-


def classFactory(iface):
    from .geodaten_downloader import GeodatenDownloaderPlugin
    return GeodatenDownloaderPlugin(iface)
