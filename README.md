# Erdős Problem #556: Three-colour Ramsey bounds for cycles

Christian Hissibini · NDIKI Labs

[Preprint and original Lean archive](https://doi.org/10.5281/zenodo.25523638) · [English and French editions](https://github.com/ndiki-labs/math/tree/34d281a5cd4deda046fc8b7ae1888925667f370f/erdos-556-ramsey-cycles) · [Erdős problem 556](https://www.erdosproblems.com/556)

## What the two theorems say

[Challenge.lean](Challenge.lean) states both results using only Lean's standard library. The colours are the three elements of `Fin 3`. Symmetry means that the order in which the endpoints of an edge are given does not matter. The cycle visits `n` distinct vertices. The successor is taken modulo `n`, including the edge from the last vertex back to the first. For the lengths considered, adjacent indices are distinct, so no diagonal value can affect the result. Chords are allowed.

- `ThreeColourCycles.upper` says that for every integer n ≥ 4, every such colouring on 4n − 3 vertices contains a monochromatic cycle of length exactly n.
- `ThreeColourCycles.odd_exact` adds that for odd n ≥ 5 the same conclusion fails at **every** smaller order. In particular the assertion of minimality includes order zero. It makes no claim that the bound is optimal for all even lengths.

The definition `forcesCycle` is written out in both [Challenge](Challenge.lean) and [Solution](Solution.lean). The two intentional holes in Challenge mark the statements to compare. The Solution imports the proofs. [Comparator](comparator.json) is configured for those two theorems, permitting only `propext`, `Classical.choice` and `Quot.sound`. A successful build of Challenge alone says nothing about the proofs.

## How to follow the proof

Start with the dispatch in [MasterScopeR180](Proof/MasterScopeR180.lean). For lengths below 582 it assembles individual lengths and finite intervals, including the earlier C9 and C11 results. For larger lengths, [MasterTail582](Proof/Erdos556External/MasterTail582.lean) uses [EvenVariableCycle291](Proof/Erdos556External/EvenVariableCycle291.lean) for even lengths and [CoupledOddBand291](Proof/Erdos556External/CoupledOddBand291.lean) for odd lengths. The threshold 582 is the start of their common interface. The manuscript also presents separate uniform estimates with different ranges.

In a colouring avoiding the target, one colour contains at least a third of the edges. The proof studies induced subgraphs violating the relevant edge bound. Minimality converts increments of the bound into minimum-degree estimates. Small vertex separators lead to smaller induced subgraphs. In the even case a count of four-cycles controls the triangle-free case. Paths and detours control the exact cycle length. For odd lengths a dense bipartite colour class can contain no odd cycle at all, so the argument uses the two other colours. The finite arguments include explicit certificates, notably the ear and clique profiles for C11. Their obligations are discharged in Lean.

For the odd lower bound, partition 4(n − 1) vertices into four groups of n − 1 labelled by two bits. Give internal edges one colour, edges between different first bits a second colour and the remaining edges the third. The first colour has components of order less than n. Each of the other two colours is bipartite. Restricting the colouring excludes all smaller orders as well. [OddLower556](Proof/OddLower556.lean) uses the general four-block construction from [the C11 development](Proof/RamseyC11/LowerBound/Part01.lean). [OddExact556](Proof/OddExact556.lean) combines it with the upper bound.

## Origin, scope and checking

This is a port of the author's development accompanying Theorem 1 in the linked preprint. The archived source bundle has SHA-256 `abad9a46f9bb79d7bef80ee4af9c273c7c0bd9cb93e9a860a8082e3f515f07d5`. That digest identifies the original archive, which used Lean 4.34.1. The source here uses Lean 4.36.0 and a matching Mathlib revision. Long C11 files have been separated at complete section boundaries. Some comments in the source describe intermediate stages of the original work. The two declarations in Solution determine the scope of this comparison.

Use the pinned Lean toolchain and the committed Lake manifest. From this directory, run

```sh
lake build Challenge Solution
lake env lean --stdin <<'LEAN'
import Solution
#print axioms ThreeColourCycles.upper
#print axioms ThreeColourCycles.odd_exact
LEAN
```

The full development is substantial. The local commands check the Lean build and its axiom dependencies. Palomar additionally runs its own Comparator workflow against an immutable commit. A result for the archived toolchain does not certify this port.

## Attribution and licence

Christian Hissibini directed the research and is responsible for the claims. Episteme-R coordinated the mathematical exploration and Episteme's Mathematical Formalizer submitted proofs to Lean. Codex assisted with the research interface, editing, translation and this port. [formalization.yaml](formalization.yaml) gives the roles, provenance and review status. Section 1 of the paper discusses other proofs. This entry claims no priority and no independent peer review.

Original code and documentation for this port are released under the [MIT licence](LICENSE). Seven modules adapted from [trureturing](https://github.com/the-omega-institute/trureturing/tree/d89d310fc52b31f6be3359832a1ecf46c7c14159/D5) retain the [Apache 2.0 licence](notices/trureturing-Apache-2.0.txt) and their source credits. [The provenance record](notices/D5-original.json) identifies their original hashes. The papers and previously archived files keep their original terms.
