# -*- coding: utf-8 -*-
"""Tabbed Processing dialog which reuses the algorithm's original wrappers.

The Python WidgetWrapperFactory is deliberately used here: it honors the
widget_wrapper metadata on SEARCH, FILTER_SERVICE, FILTER_SOURCE,
FILTER_GROUP and PRODUCT. This keeps the original autocomplete, filter
linkage, multi-select, favourites, history and selection import/export.
"""

from qgis import gui
from qgis.core import (
    Qgis,
    QgsApplication,
    QgsProcessingAlgRunnerTask,
    QgsProcessingFeedback,
    QgsProcessingParameterDefinition,
    QgsProject,
)
from qgis.PyQt.QtCore import Qt, QTimer
from qgis.PyQt.QtWidgets import (
    QVBoxLayout, QTabWidget, QScrollArea, QWidget, QFormLayout, QMessageBox, QSplitter,
    QDialogButtonBox, QPushButton
)

from processing.gui.wrappers import WidgetWrapperFactory
from processing.tools import dataobjects


BASIC_PARAMETER_IDS = {
    "INPUT",
    "CATALOG_SEARCH",
    "FILTER_SERVICE",
    "FILTER_SOURCE",
    "FILTER_GROUP",
    "PRODUCT",
    "OUTPUT_STRUCTURE",
    "OUTPUT_FOLDER",
}


class TabbedGeodatenDialog(gui.QgsProcessingAlgorithmDialogBase):
    """QGIS Processing-Dialog mit Basis-/Erweitert-Tabs und nativer Log-Seite."""

    def __init__(self, algorithm, parent=None):
        super().__init__(
            parent,
            flags=Qt.WindowType.Widget,
            mode=gui.QgsProcessingAlgorithmDialogBase.DialogMode.Single,
        )
        self.context = dataobjects.createContext()
        # Hintergrundtasks benötigen ein explizit gesetztes Projekt, damit
        # Layer-Details aus addLayerToLoadOnCompletion sicher im aktiven
        # QGIS-Projekt aufgelöst werden können.
        self.context.setProject(QgsProject.instance())
        self.setAlgorithm(algorithm)
        # Nicht-modal lassen: QGIS muss während der Hintergrundaufgabe bedienbar bleiben.
        self.setModal(False)
        self.setWindowTitle("OpenData Downloader BW")
        self.setMinimumSize(760, 700)

        self._wrappers = {}
        self._task = None
        self._feedback = None
        self._project_layer_ids_before_run = set()
        self._help_splitter = None
        self._help_splitter_sizes = None
        self._help_pane_index = -1
        self._help_button = None
        self._parameter_widgets = {}
        self._parameter_labels = {}
        self._build_parameter_tabs()
        self._install_help_toggle_button()
        # Die rechte Processing-Hilfe bleibt erreichbar, ist beim Start aber
        # eingeklappt, damit die Parameterfläche die volle Dialogbreite nutzt.
        QTimer.singleShot(0, self._collapse_help_panel)
        # QgsProcessingAlgorithmDialogBase.cancelButton ist je nach QGIS-Version
        # kein QPushButton-Signal. Die Basisdialog-Schaltflächen werden von QGIS
        # selbst verwaltet; daher hier keine versionsabhängige Verbindung herstellen.

    def closeEvent(self, event):
        """Gibt die Plugin-Referenz beim tatsächlichen Schließen frei."""
        super().closeEvent(event)
        if event.isAccepted():
            owner = getattr(self, "_plugin_owner", None)
            if owner is not None and getattr(owner, "_dialog", None) is self:
                owner._dialog = None

    def _build_parameter_tabs(self):
        self.panel = gui.QgsPanelWidget()
        root = QVBoxLayout(self.panel)
        root.setContentsMargins(8, 8, 8, 8)

        self.tabs = QTabWidget(self.panel)
        self.tabs.setObjectName("geodatenDownloadTabs")
        root.addWidget(self.tabs)

        basic_form = QFormLayout()
        advanced_form = QFormLayout()
        basic_form.setFieldGrowthPolicy(QFormLayout.FieldGrowthPolicy.AllNonFixedFieldsGrow)
        advanced_form.setFieldGrowthPolicy(QFormLayout.FieldGrowthPolicy.AllNonFixedFieldsGrow)
        basic_form.setLabelAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
        advanced_form.setLabelAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)

        basic_page = self._scroll_page(basic_form)
        advanced_page = self._scroll_page(advanced_form)
        self.tabs.addTab(basic_page, "Basis")
        self.tabs.addTab(advanced_page, "Erweitert")
        self.tabs.setCurrentIndex(0)

        parameters = list(self.algorithm().parameterDefinitions())
        # Alle Wrapper zuerst erstellen, danach postInitialize ausführen.
        for row, parameter in enumerate(parameters):
            # QGIS-Parameterdefinition exposes hidden state via flags(), not isHidden().
            if parameter.flags() & Qgis.ProcessingParameterFlag.Hidden:
                continue
            wrapper = WidgetWrapperFactory.create_wrapper(parameter, self, row, 0)
            if wrapper is None:
                raise RuntimeError(
                    "Kein Processing-Widget für Parameter " + parameter.name()
                )
            self._wrappers[parameter.name()] = wrapper

        wrappers = list(self._wrappers.values())
        for wrapper in wrappers:
            post_initialize = getattr(wrapper, "postInitialize", None)
            if callable(post_initialize):
                post_initialize(wrappers)

        for parameter in parameters:
            name = parameter.name()
            wrapper = self._wrappers.get(name)
            if wrapper is None:
                continue

            # Legacy-Python-Wrapper aus dem Originalskript erzeugen ihr
            # Widget bereits im Konstruktor. C++-Wrapper werden über die
            # offizielle Processing-API erzeugt.
            if hasattr(wrapper, "widget"):
                widget = wrapper.widget
                label = getattr(wrapper, "label", None)
            else:
                widget = wrapper.createWrappedWidget(self.context)
                label = wrapper.createWrappedLabel()

            if widget is None:
                raise RuntimeError("Widget konnte nicht erstellt werden: " + name)

            target = basic_form if name in BASIC_PARAMETER_IDS else advanced_form
            self._parameter_widgets[name] = widget
            if label is not None:
                self._parameter_labels[name] = label
            if label is None:
                target.addRow(widget)
            else:
                target.addRow(label, widget)

        product_wrapper = self._wrappers.get("PRODUCT")
        if product_wrapper is not None:
            signal = getattr(product_wrapper, "widgetValueHasChanged", None)
            if signal is not None:
                try:
                    signal.connect(self._update_conditional_fields_visibility)
                except Exception:
                    pass
        self._update_conditional_fields_visibility()
        self.setMainWidget(self.panel)

    def _selected_product_labels(self):
        """Liefert die aktuell ausgewählten Produktbezeichnungen."""
        try:
            wrapper = self._wrappers.get("PRODUCT")
            selected = wrapper.value() if wrapper is not None else []
            if isinstance(selected, (int, str)):
                selected = [selected]
            options = self.algorithm().parameterDefinition("PRODUCT").options()
            return [str(options[int(index)]) for index in (selected or [])
                    if 0 <= int(index) < len(options)]
        except Exception:
            return []

    def _update_conditional_fields_visibility(self, *args):
        """Blendet Zusatzfelder passend zu mindestens einem gewählten Produkt ein."""
        labels = [label.lower() for label in self._selected_product_labels()]
        inat_visible = any("inaturalist" in label for label in labels)
        tile_visible = any("km-kacheln utm32" in label for label in labels)
        alkis_visible = any("alkis" in label for label in labels)
        wms_visible = any("wms" in label for label in labels)

        visibility = {
            "INAT_DATE_FROM": inat_visible,
            "INAT_DATE_TO": inat_visible,
            "INAT_MONTH": inat_visible,
            "INAT_YEAR": inat_visible,
            "INAT_GROUPS": inat_visible,
            "INAT_AUTO_SYMBOLIZE": inat_visible,
            "UTM32_TILE_IDS": tile_visible,
            "ALKIS_FORMAT": alkis_visible,
            "ALKIS_GEMARKUNGEN": alkis_visible,
            "WMS_MODE": wms_visible,
            "WMS_RES": wms_visible,
        }
        for name, visible in visibility.items():
            widget = self._parameter_widgets.get(name)
            label = self._parameter_labels.get(name)
            if widget is not None:
                widget.setVisible(visible)
            if label is not None:
                label.setVisible(visible)

    def _install_help_toggle_button(self):
        """Fügt neben den QGIS-Dialogschaltflächen einen Hilfe-Umschalter ein."""
        try:
            button_boxes = self.findChildren(QDialogButtonBox)
            if not button_boxes:
                return
            self._help_button = QPushButton("Hilfe anzeigen", self)
            self._help_button.setObjectName("geodatenHelpToggleButton")
            self._help_button.setToolTip(
                "Blendet den rechten Processing-Hilfebereich ein oder aus."
            )
            self._help_button.clicked.connect(self._toggle_help_panel)
            # ActionRole hält den Button in derselben Schaltflächenzeile,
            # ohne die Standardaktionen von QGIS zu verändern.
            button_boxes[-1].addButton(
                self._help_button, QDialogButtonBox.ButtonRole.ActionRole
            )
        except Exception:
            self._help_button = None

    def _find_help_splitter(self):
        """Ermittelt den Splitter, der Parameterbereich und Hilfe trennt."""
        for splitter in self.findChildren(QSplitter):
            if splitter.count() < 2:
                continue
            main_index = -1
            for index in range(splitter.count()):
                pane = splitter.widget(index)
                if pane is self.panel or (pane is not None and pane.isAncestorOf(self.panel)):
                    main_index = index
                    break
                if pane is not None and pane.isAncestorOf(self.panel):
                    main_index = index
                    break
            if main_index >= 0:
                help_index = 1 - main_index if splitter.count() == 2 else next(
                    (i for i in range(splitter.count()) if i != main_index), -1
                )
                if help_index >= 0:
                    return splitter, main_index, help_index
        return None, -1, -1

    def _collapse_help_panel(self):
        """Blendet die Hilfe beim Start aus, ohne sie dauerhaft zu entfernen."""
        try:
            splitter, main_index, help_index = self._find_help_splitter()
            if splitter is None:
                return
            self._help_splitter = splitter
            self._help_pane_index = help_index
            sizes = splitter.sizes()
            if not sizes or sum(sizes) <= 0:
                return
            self._help_splitter_sizes = list(sizes)
            collapsed = list(sizes)
            collapsed[help_index] = 0
            collapsed[main_index] = max(sum(sizes), 1)
            splitter.setCollapsible(help_index, True)
            splitter.setSizes(collapsed)
            if self._help_button is not None:
                self._help_button.setText("Hilfe anzeigen")
        except Exception:
            return

    def _toggle_help_panel(self):
        """Schaltet den rechten Hilfebereich ein bzw. aus."""
        try:
            splitter = self._help_splitter
            if splitter is None:
                splitter, main_index, help_index = self._find_help_splitter()
                if splitter is None:
                    return
                self._help_splitter = splitter
                self._help_pane_index = help_index
            else:
                main_index = next(
                    (i for i in range(splitter.count())
                     if i != self._help_pane_index), 0
                )
                help_index = self._help_pane_index

            sizes = splitter.sizes()
            is_collapsed = not sizes or sizes[help_index] <= 1
            if is_collapsed:
                total = max(sum(sizes), splitter.width(), 600)
                # Ursprüngliche QGIS-Aufteilung bevorzugen; andernfalls 70/30.
                if self._help_splitter_sizes and len(self._help_splitter_sizes) == splitter.count():
                    restore = list(self._help_splitter_sizes)
                else:
                    restore = [0] * splitter.count()
                    restore[main_index] = int(total * 0.70)
                    restore[help_index] = int(total * 0.30)
                if restore[help_index] <= 1:
                    restore[main_index] = int(total * 0.70)
                    restore[help_index] = int(total * 0.30)
                splitter.setSizes(restore)
                if self._help_button is not None:
                    self._help_button.setText("Hilfe ausblenden")
            else:
                self._help_splitter_sizes = list(sizes)
                collapsed = list(sizes)
                collapsed[help_index] = 0
                collapsed[main_index] = max(sum(sizes), 1)
                splitter.setSizes(collapsed)
                if self._help_button is not None:
                    self._help_button.setText("Hilfe anzeigen")
        except Exception as error:
            self.pushWarning("Hilfebereich konnte nicht umgeschaltet werden: " + str(error))

    @staticmethod
    def _scroll_page(form_layout):
        content = QWidget()
        content.setLayout(form_layout)
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setFrameShape(QScrollArea.Shape.NoFrame)
        scroll.setWidget(content)
        return scroll

    def processingContext(self):
        return self.context

    def createFeedback(self):
        return QgsProcessingFeedback()

    def getParameters(self):
        parameters = {}
        for name, wrapper in self._wrappers.items():
            getter = getattr(wrapper, "value", None)
            if callable(getter):
                value = getter()
            else:
                value = wrapper.widgetValue()
            parameters[name] = value
        return parameters

    def runAlgorithm(self):
        """Start the processing algorithm as a QGIS background task.

        Calling processing.run() here executes synchronously on the GUI
        thread and freezes the whole QGIS interface. QgsProcessingAlgRunnerTask
        moves the algorithm execution to QGIS' task manager instead.
        """
        if self._task is not None:
            return

        context = self.processingContext()
        feedback = self.createFeedback()
        try:
            params = self.getParameters()
            # Sicherheitsabfrage direkt vor dem Start: bei leerem INPUT wird
            # der Benutzer ausdrücklich gefragt. Standard ist Abbrechen.
            if params.get("INPUT") in (None, ""):
                answer = QMessageBox.warning(
                    self,
                    "Download ohne Bearbeitungsgebiet",
                    "Es ist kein Bearbeitungsgebiet angegeben. Wenn Sie fortfahren, "
                    "werden räumliche Filter deaktiviert. WFS-/ArcGIS-Dienste können "
                    "alle verfügbaren Objekte liefern; je nach Dienst kann das eine "
                    "sehr große Datenmenge sein. Raster- und WMS-Produkte, für die "
                    "eine räumliche Ausdehnung erforderlich ist, können ohne Gebiet "
                    "nicht verarbeitet werden. Möchten Sie trotzdem fortfahren?",
                    QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
                    QMessageBox.StandardButton.No
                )
                if answer != QMessageBox.StandardButton.Yes:
                    return

            self._project_layer_ids_before_run = set(QgsProject.instance().mapLayers().keys())
            valid, message = self.algorithm().checkParameterValues(params, context)
            if not valid:
                QMessageBox.warning(self, "Eingaben prüfen", message)
                return

            self.pushCommandInfo("OpenData Downloader BW wird im Hintergrund gestartet …")
            self._feedback = feedback
            self._task = QgsProcessingAlgRunnerTask(
                self.algorithm(), params, context, feedback
            )
            self._task.executed.connect(self._on_task_executed)
            QgsApplication.taskManager().addTask(self._task)
            self.pushInfo("Download läuft als QGIS-Hintergrundaufgabe. QGIS bleibt bedienbar.")
        except Exception as error:
            self._task = None
            self._feedback = None
            self.pushWarning(str(error))
            self.showLog()
            QMessageBox.critical(
                self,
                "OpenData Downloader BW",
                "Der Download konnte nicht gestartet werden.\\n\\n" + str(error),
            )

    def _on_task_executed(self, successful, results):
        """Handle completion on the GUI thread."""
        self._task = None
        self._feedback = None
        if successful:
            self.setResults(results)
            self._ensure_result_layers_in_project()
            self._move_new_result_layers_to_top()
            self.pushInfo("Verarbeitung abgeschlossen.")
        else:
            self.pushWarning("Die Hintergrundverarbeitung wurde abgebrochen oder ist fehlgeschlagen.")
        self.showLog()


    def _ensure_result_layers_in_project(self):
        """Übernimmt noch im Processing-Temporärspeicher liegende Ergebnislayer.

        QgsProcessingAlgRunnerTask lädt Layer mit Load-on-Completion je nach
        QGIS-Version selbst. Dieser Fallback übernimmt ausschließlich Layer,
        die danach noch im temporären Store liegen, und verhindert Duplikate.
        """
        project = QgsProject.instance()
        store = self.context.temporaryLayerStore()
        try:
            pending_layers = list(store.mapLayers().values())
        except Exception:
            pending_layers = []

        for layer in pending_layers:
            try:
                if layer is None or not layer.isValid():
                    continue
                if project.mapLayer(layer.id()) is not None:
                    continue

                details = None
                getter = getattr(self.context, "layerToLoadOnCompletionDetails", None)
                if callable(getter):
                    try:
                        details = getter(layer.id())
                    except Exception:
                        details = None

                # Eigentümerschaft aus dem temporären Store lösen, bevor der
                # Layer in das Projekt übernommen wird.
                take_layer = getattr(store, "takeMapLayer", None)
                if callable(take_layer):
                    take_layer(layer)

                layer_name = getattr(details, "name", "") if details else ""
                if layer_name:
                    layer.setName(layer_name)

                group_name = getattr(details, "groupName", "") if details else ""
                if group_name:
                    project.addMapLayer(layer, False)
                    root = project.layerTreeRoot()
                    group = root.findGroup(group_name) or root.addGroup(group_name)
                    group.addLayer(layer)
                else:
                    project.addMapLayer(layer)
            except Exception as error:
                self.pushWarning(
                    "Ergebnislayer konnte nicht automatisch ins Projekt "
                    "übernommen werden: " + str(error)
                )

    def _move_new_result_layers_to_top(self):
        """Verschiebt die in diesem Lauf neu geladenen Layer/-Gruppen an den Baum-Anfang.

        Das ist zuverlässiger als layerSortKey allein: QGIS kann Layer je nach
        Ladeweg (Task, Load-on-Completion oder temporärer Store) unterschiedlich
        in den Layerbaum einfügen. Vorhandene Gruppen bleiben dabei erhalten.
        """
        try:
            project = QgsProject.instance()
            root = project.layerTreeRoot()
            before = getattr(self, "_project_layer_ids_before_run", set())
            new_ids = set(project.mapLayers().keys()) - set(before)
            top_nodes = []
            seen_top_nodes = set()
            for layer_id in new_ids:
                node = root.findLayer(layer_id)
                if node is None:
                    continue
                top = node
                while top.parent() is not None and top.parent() is not root:
                    top = top.parent()
                if top.parent() is root and id(top) not in seen_top_nodes:
                    seen_top_nodes.add(id(top))
                    top_nodes.append(top)

            indexed = []
            for node in top_nodes:
                try:
                    indexed.append((root.children().index(node), node))
                except Exception:
                    indexed.append((999999, node))

            # Von hinten nach vorne einfügen, damit die bisherige Reihenfolge
            # der neu erzeugten Gruppen/Layer untereinander erhalten bleibt.
            for _, node in sorted(indexed, key=lambda item: item[0], reverse=True):
                clone = node.clone()
                root.insertChildNode(0, clone)
                root.removeChildNode(node)
        except Exception as error:
            self.pushWarning("Neue Ergebnislayer konnten nicht an den Anfang verschoben werden: " + str(error))

    def _cancel_or_close(self):
        """Cancel an active background task; otherwise close the dialog."""
        if self._task is not None:
            self._task.cancel()
            self.pushInfo("Abbruch der Hintergrundaufgabe angefordert …")
            return
        self.reject()
