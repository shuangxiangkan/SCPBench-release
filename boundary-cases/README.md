# Two boundary cases

For the records of SCPBench the exact solver was run on the instances of the
stated range on which the search terminates. In the two cases below the
stated range of a published formula includes one small network that behaves
differently. Both concern only the smallest dimension of the stated range, and
a small adjustment of the range resolves them.

| Network | Pattern | Published formula | Instance | Formula value | Exact value |
| --- | --- | --- | --- | ---: | ---: |
| Bubble-sort star graph `BS_n` | `K_{1,1}` | `2n - 3` for `n >= 4` | `BS_4` | 5 | 4 |
| Möbius cube `MQ^(1)_n` | `K_{1,2}` | `ceil(n/2)` for `n >= 4` | `MQ^(1)_4` | 2 | 3 |

## Bubble-sort star graph `BS_4` with `K_{1,1}`

Source: L. You, J. Jiang and Y. Han, "Structure Fault Tolerance of Bubble-Sort
Star Graphs", Information 14(2) (2023) 120, Theorem 2, which gives
`kappa(BS_n; K_{1,1}) = 2n - 3` for `n >= 4`.

The value `2n - 3` is the number of links needed to isolate a node: `BS_n` is
`(2n - 3)`-regular and bipartite, so a link contains at most one neighbour of
a node outside it. A link `xy` can be isolated as well, by removing the
`4n - 8` nodes around it. This takes `2n - 4` links, one fewer, if these nodes
can be grouped into adjacent pairs. In `BS_4` they can. Around the link
`{3241, 4231}` the eight nodes form the four links

```text
{3214, 4213}   {1243, 1234}   {2341, 2431}   {3421, 4321}
```

and their removal isolates the link. `BS_4` has 60 links, and no set of at
most three of them is a cut. Hence `kappa(BS_4; K_{1,1}) = 4`.

In `BS_4` twelve links can be isolated in this way, whereas in `BS_5` and
`BS_6` no link can: the nodes around a link can no longer be grouped into
pairs. The formula `2n - 3` thus appears to hold for `n >= 5`, and `n = 4` is
an exception.

## Möbius cube `MQ^(1)_4` with `K_{1,2}`

Source: X. Zhao, S. Xue, Q. Deng and P. Li, "Structure Connectivity and
Substructure Connectivity of Möbius Cubes", The Computer Journal 67(12) (2024)
3207-3220, Theorems 4.1 and 4.2, which give
`kappa(MQ^(i)_n; K_{1,m}) = ceil(n/2)` for `n >= 4` and `2 <= m <= n`.

For `m = 2` exact computation confirms the formula for `MQ^(0)_4`, `MQ^(0)_5`
and `MQ^(1)_5`. The network `MQ^(1)_4` behaves differently. It has 96 copies
of `K_{1,2}`, and none of the 4,560 pairs of copies is a cut, so two stars do
not suffice. Three do: the stars

```text
centre 0000, leaves {0001, 0010}
centre 0100, leaves {0101, 0111}
centre 1000, leaves {1001, 1010}
```

are pairwise disjoint, contain the four neighbours `0010`, `0101`, `0111` and
`1001` of the node `0110`, and isolate it. Hence
`kappa(MQ^(1)_4; K_{1,2}) = 3`. The difference is confined to this one network
of dimension 4.

## Files

| File | Content |
| --- | --- |
| `bubble_sort_star_graph_BS4_K11.json` | Output of the exact solver of SCPBench for `BS_4` and `K_{1,1}`, with a minimum cut. |
| `mobius_cube_MQ1_4_K12.json` | Output of the exact solver of SCPBench for `MQ^(1)_4` and `K_{1,2}`, with a minimum cut. |
| `independent_check.py` | A stand-alone program that builds the two networks from the definitions of the source papers and repeats the checks above. It uses no code of SCPBench. |

To reproduce the two solver outputs and to run the independent check:

```bash
python3 SCPBench/tools/exact_structure_connectivity.py \
    --topology bubble_sort_star_graph --n 4 --structure K_1,m --structure-param m=1

python3 SCPBench/tools/exact_structure_connectivity.py \
    --topology mobius_cube --n 4 --topology-param variant=1 \
    --structure K_1,m --structure-param m=2

python3 boundary-cases/independent_check.py
```
