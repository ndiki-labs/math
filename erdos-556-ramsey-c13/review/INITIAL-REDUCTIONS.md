# Initial C13 reductions: bounded review

Christian Hissibini, NDIKI Labs. 12 December 2026.

This note records a review of the initial reduction to a nonbipartite dense block of order 38–49. The later odd-girth and clique reductions lie outside this review. The exact checks below do not replace the written graph deductions. No external peer review or end-to-end Lean verification is claimed.

## Stability and the dense block

Theorem 2 in [Nikiforov–Schelp](https://arxiv.org/pdf/math/0602627#page=2) applies to a complete two-colouring with neither colour containing the target cycle. At target length 13, the parameters 4/13 on 22 vertices and 5/13 on 21 vertices satisfy its range. The resulting clique sizes are respectively (9,12), (10,11), and (8,12), (9,11), (10,10). They agree with the written stability route. The deductions on the three-colouring in C11-STABLES, C13-NOYAU-9-12 and C13-NOYAU-9-11 remain written deductions, not conclusions of the parameter calculation. In particular, the stronger independence bound 20 is required before the block-side arguments use it.

For the numerical block envelope, the exact odd-cycle extremal values are from [Füredi–Gunderson, Theorem 1](https://arxiv.org/pdf/1310.6766#page=3). The Kopylov bound requires a 2-connected block with circumference below the tested length; see [Theorem 1.3](https://arxiv.org/pdf/1704.02866#page=2). The Brandt threshold for a nonbipartite graph is strict; its statement was recouped in [Füredi–Gunderson, equation (4)](https://arxiv.org/pdf/1310.6766#page=4). The original Brandt article was not directly accessible in this pass.

The three block cases are bipartite, short circumference, and nonbipartite with a long cycle. Their maximum is a safe envelope; taking its minimum with the odd-cycle extremal value remains safe. Blocks consume order minus one in the block-cut forest, and unused vertices are allowed. An independent enumeration of integer partitions of total consumed cost at most 48 gives 378 when all block orders are at most 35. Its unique maximizing order profile is (35,12,4), with costs 34+11+3. This enumerates integer partitions, not graphs or colourings. The 14 lower edge budgets and circumference bounds in C13-DENSE-BLOCK are recovered exactly.

At order 37, the outside cost is 12. Its maximum 67 has profile (12,2); omitting order 12 gives only 59. At order 36, omitting order 12 gives only 63 on outside cost 13. These computations support the specified clique-and-bridge cases; block maximality supplies their attachment restrictions.

## The two-colour reduction with one missing edge

In C13-BLOCK36-BRIDGES, the complete graph on 19 vertices may have one absent edge. A monochromatic cycle of order 15–19 forces its present chords at the two stated jumps into the opposite colour. Every one of the 685 placements of one absent pair is avoided by at least one rotation of the supplied 13-cycle witness. Thus such a long cycle cannot survive if both colours avoid C13 and C14.

For a C14, a same-parity chord at jump 2 closes C13 immediately. Jumps 4 and 6 cover the remaining possibilities by rotation and reflection. Their implication chains and final cycles were checked independently for the no-hole case and every possible hole outside the observed cycle and assumed chord: 154 cases, including all 13 exceptional chains. Each inference uses a simple cycle with twelve already known opposite-colour edges; the inferred edge is present and is not the hole.

The remaining 19-vertex block proof uses circumference at most 12. Blocks of order at most 8 contribute at most 72 edges in total. At orders 9–12, seven exterior vertices and distinct common-neighbour representatives give C14 in the other colour. At orders 13–17, Kopylov and the remaining cost give at most 84, below the required 85. At orders 18 and 19, [Füredi–Kostochka–Luo–Verstraëte, Theorem 2.3](https://arxiv.org/pdf/1704.02866#page=4), with odd k=13, leaves the two listed models after the edge threshold. The smaller model is too sparse; the larger model supplies the required independent set. These hypotheses were checked against the cited statement.

A complete graph on at least five vertices with one edge removed has a Hamiltonian path between any prescribed distinct ends. For five vertices, if the missing edge joins the ends it is unused; if it meets one end, choose a different first or last interior vertex; if it joins two interior vertices, put the third between them. Additional vertices, adjacent to every base vertex after a five-vertex set containing the ends and missing-edge ends has been chosen, can be inserted into the path. All 200 five-vertex endpoint/hole cases were also checked. The analogous four-vertex statement is false and is explicitly rejected by the check. The actual clique paths used here have at least five vertices.

Consequently, two disjoint cross-edges between the two parity quasi-cliques would close C13. The cross-edges of that colour therefore form a star, whose centre can be removed to give the required 6+7 quasi-clique core.

## Coupling the cores and order 37

For the blue block of order 36, maximality of blocks gives eleven exterior witnesses without blue attachments to the proper sides. The ordinary two augmentations use at most three witnesses. In the exceptional 16+19 proper-side case, the two triangle auxiliaries lie outside this witness set, leaving at least ten. The same-colour class caps are at most 6 or 8, below reserves 8 or 10. For opposite core colours, two distinct attachments produce the stated cycle lengths; three remaining witnesses are almost completely joined to the other two cliques and close the ten-clique-vertex/three-witness cycle. The prescribed ends and disjointness of the two proper sides are essential.

At bipartite orders 37–39, attachment removals leave proper sides of size at least order minus 20. Their disjoint augmentations leave reserves 8,9,10; the maximal same-colour class cap is 7. The opposite-colour argument uses paths on 7 or 8 vertices in the opposite core and 4 or 3 in the first clique. The 4+6 or 5+5 green allocation avoids all auxiliary vertices. These counts keep the 13 cycle vertices distinct.

For a nonbipartite block of order 37 at 325 edges, remove a vertex of degree at most 17. If the 36-vertex remainder were nonbipartite, its 308 edges would lie above the strict Brandt threshold, while Erdős–Gallai supplies a cycle of length at least 13. The remainder is therefore bipartite, with side profiles (16,20), (17,19) or (18,18), and respectively at most 12,15,16 missing edges.

Here is a uniform justification for the good-neighbour step. With opposite side size q, total missing edges M and endpoint degree d, exactly q−d missing edges meet the endpoint. A neighbour of that endpoint with at least four missing edges uses four distinct missing edges outside that first set. Hence at most floor((M−q+d)/4) endpoint neighbours are bad. Even after excluding the other prescribed end, a good neighbour remains. This inequality was checked over all 760 allowed size/degree/budget cases. The good vertex sets also retain a positive final common-neighbour margin. The construction gives an eleven-edge path between opposite prescribed ends, rather than shortening an arbitrary path. The removed vertex has neighbours in both sides because the original graph is nonbipartite, and closes C13.

## Reproduction and remaining obligations

From the selection root, run `python3 -B review/check_initial_reductions.py`. Compare its JSON value with `review/initial-reductions-reference.json`. The program checks partitions, parameters, finite cycle witnesses and numerical margins. External theorem proofs are not replayed by it.

The source-note typo `,qquad` is corrected to the intended spacing command in the prepared copy. Historical freezes and all 77 original mathematical programs are unchanged. Later profile generation, all remaining girth/clique branches, complete English preparation and the master interfaces remain open.
