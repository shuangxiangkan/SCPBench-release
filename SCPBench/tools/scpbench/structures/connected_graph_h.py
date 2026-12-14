from __future__ import annotations

from dataclasses import dataclass

from ..structure import UnsupportedStructure


@dataclass(frozen=True)
class ConnectedGraphHStructure(UnsupportedStructure):
    id: str = "connected_graph_H"
    reason: str = (
        "connected_graph_H is a schema for an arbitrary connected graph H; "
        "instantiate H before enumerating copies"
    )
