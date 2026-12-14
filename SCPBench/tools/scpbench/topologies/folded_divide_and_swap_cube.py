from __future__ import annotations

from dataclasses import dataclass

from .divide_and_swap_cube import DivideAndSwapCubeTopology


@dataclass(frozen=True)
class FoldedDivideAndSwapCubeTopology(DivideAndSwapCubeTopology):
    """Folded divide-and-swap cube FDSC_n (Definition 2 in Turkmen et al.):
    DSC_n plus the e(f)-edge joining s_1s_2s_3...s_n to s_1 comp(s_2) s_3...s_n."""

    id: str = "folded_divide_and_swap_cube"

    def are_adjacent(self, left: str, right: str) -> bool:
        if super().are_adjacent(left, right):
            return True
        flipped = left[0] + ("1" if left[1] == "0" else "0") + left[2:]
        return right == flipped
