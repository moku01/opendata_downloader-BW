# -*- coding: utf-8 -*-
"""XML parsing for server responses that rejects entity declarations.

Entity declarations enable "billion laughs" and external entity attacks and
are not needed in OGC capabilities documents, so they are refused before the
document reaches ElementTree. A plain DOCTYPE (WMS 1.1.1) stays allowed.
"""

from contextlib import suppress
from xml.etree import ElementTree  # nosec B405
from xml.parsers import expat

ParseError = ElementTree.ParseError


def _reject_entity(*_args):
    raise ValueError("XML entity declarations are not allowed")


def fromstring(content):
    checker = expat.ParserCreate()
    checker.EntityDeclHandler = _reject_entity
    # Malformed XML is reported by ElementTree below as ParseError.
    # Input is checked above, hence the nosec on the ElementTree lines.
    with suppress(expat.ExpatError):
        checker.Parse(content, True)
    return ElementTree.fromstring(content)  # nosec B314
