# Reading the proof of Erdős #556

The [English manuscript](../MANUSCRIPT.pdf) gives
the upper bound \(R_3(C_n)\le4n-3\) and the matching lower
construction for odd lengths. The [coverage ledger](COUVERTURE.md)
provides the proof sources for every interval. Its indices are
\(k\) for cycles of length \(2k\), and \(m\) for cycles of length
\(2m+1\).

## From an edge bound to a prescribed length

Work in the densest colour. Take an induced subgraph of least
order that exceeds the proposed edge bound. Removing a vertex
gives a minimum degree. A separator gives two smaller induced
subgraphs whose common edges must be counted only once.
Vertices outside the separator keep their degree bound on
their own side. The vertices of the separator have a separate
incidence bound.

A path joining two points on an odd cycle produces two
consecutive cycle lengths when the two arcs have lengths
that differ by one. Choose a largest such pair below the
target length. A detour adding one or two edges then supplies
the target. The proof controls both endpoints, the required
length and disjointness of interiors.
[Common lemmas](notes/common-lemmas.md)

## Even cycles

A four-cycle in a triangle-free graph can be counted by its
opposite pairs or by its edges. The first count uses degrees
and common neighbours. The second uses the absence of a long
alternating path between the private neighbourhoods of each
edge. Together they force a reference triangle at the actual
order of the minimal induced subgraph. Once there is a triangle,
the detour argument supplies the exact even length.
[Four-cycle count](notes/four-cycle-count.md)

The comparison is uniform for \(k\ge116\). At smaller orders
the proof uses more precise bounds for separators and for
the end blocks of components. Short detours are controlled
by their attachment positions. Removing two previously used
vertices from the outside set costs at most two incidences
and leaves a strict attachment surplus. This is one of the
refinements in r78.
[Uniform even proof](notes/threshold-116.md)
· [Audit of the last detours](notes/detours.md)

## Odd cycles

A dense bipartite graph can avoid every odd cycle. Its two
sides give access to the other colours. Prescribed blue paths
in the cut constrain attachments, so the cut can grow in
layers while keeping paths of the needed lengths. A global
edge count bounds the growth and controls the number of layers.
[Path transport](notes/transport.md)
· [Layer bound](notes/layers.md)

In the two-cut interval, a pair of vertices crossing both cuts
is a missing edge for at least one of their colours. The
intersection bound exceeds the total number of such missing
edges. In the upper intervals, a core outside one cut supplies
witnesses that can be joined by their common neighbours.
The order of the witnesses leaves spare anchors for the three
joins that change at prescribed endpoints. A failed path window
gives an anchor in the opposite colour. This lets the construction
continue with short paths, singleton anchors or the clique case.
[Two-cut overlap](notes/cuts.md)
· [Coupled orders](notes/detours.md)
· [Uniform odd return](notes/uniform-odd.md)

## Checking the conclusions

Individual cases and interval arguments cover lengths 4 through 581. The [split at 582](../lean/src/Erdos556External/MasterTail582.lean#L11) sends [even lengths from 582](../lean/src/Erdos556External/EvenVariableCycle291.lean#L95) and [odd lengths from 583](../lean/src/Erdos556External/CoupledOddBand291.lean#L103) to different proofs. The [expanded statements](../lean/Verify556.lean) give the upper bound, the formulation on unordered pairs, the least order and the equality for odd lengths. The [audit](../AUDIT.md) describes each check.

The eight mathematical notes come from the written proof supplement. They retain the names of earlier arguments and computations. Internal links are active only for material in this edition. The coverage ledger identifies the current Lean branches.
