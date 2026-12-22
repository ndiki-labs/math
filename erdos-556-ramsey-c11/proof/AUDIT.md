# Proof audit for $R_3(C_{11})=41$

**Christian Hissibini · NDIKI Labs**  
*Supplement to the working manuscript · 1 December 2026*

## Mathematical dependencies

| Deduction | Required input and exact check |
| --- | --- |
| Lower bound | The four-block colouring on $K_{40}$. Section 1 of the manuscript. |
| $\alpha(G_c)\le16$ | Bondy–Erdős for the two-colour bound and Nikiforov–Schelp Theorem 2 at orders 18 and 17. The eighth attachment check completes the regular $7+10$ case. [Independence bound](PROOF-GUIDE.md#independence-bound) |
| Largest block of order 40 or 41 | Füredi–Gunderson's odd-cycle extremal bound, Kopylov and the block budget. The named order-33 to order-39 checks close the transitions and short remainders. [Block reductions](PROOF-GUIDE.md#dense-blocks-and-prescribed-paths) |
| Induced $K_{5,5}$ excluded | The global prescribed-path core exclusion, the two block-40 lemmas, the pivot and the final coupled rectangle check at order 41. [Lemmas](LEMMAS.md) · [Order-41 output](evidence/block41-k55-certificate.json) |
| Clique number at most seven | The pivot's $K_9$ exclusion and the $K_8$ ear-family computation at orders 40 and 41. [Exact output](evidence/block40-41-k8-certificate.json) |
| Hereditary reduction | The order-20 base, bipartite degree sums, separators, and Brandt–Faudree–Goddard Theorem 1.7. [Pivot output](evidence/block40-41-pivot-certificate.json) |
| Minimal graph excluded | Theorem 1.8 at orders 29 and 32 in the triangle-free branch. Odd-girth checks at the other orders and the five clique checks at all remaining orders. [Odd girth](PROOF-GUIDE.md#triangle-free-minimal-graphs) · [Cliques](PROOF-GUIDE.md#cliques-in-the-minimal-graph) |

## Orders 29 and 32

The two pentagon cases are covered in the hereditary reduction.
At both orders the minimal graph $H$ is nonbipartite. If it
is triangle-free, it satisfies the hypotheses of Brandt's theorem
as quoted in Theorem 1.8 of *Weakly Pancyclic Graphs*. The
exception $C_5$ is ruled out by its order. Minimality bounds
its minimum degree by $\delta(H)\ge T(n)-T(n-1)+1$, and
$\alpha(H)\le16$.
[Brandt, Faudree and Goddard, Theorem 1.8](https://people.computing.clemson.edu/~goddard/papers/weakpanFinal.pdf#page=5)

| $n$ | $T(n-1)$ | $T(n)$ | Lower bound on $\delta(H)$ | Lower bound on $\min\{2(n-\alpha(H)),n\}$ |
| ---: | ---: | ---: | ---: | ---: |
| 29 | 163 | 172 | 10 | 26 |
| 32 | 191 | 201 | 11 | 32 |

Both degree bounds are strictly larger than $n/3$. The
theorem gives every cycle length from 4 to the circumference,
including 11. The pivot output records
`triangle_free_excluded_by_brandt: true` in both rows.
The finite pentagon check treats orders 30 and 33 through 41.
The clique checks still include orders 29 and 32 in the order
set $\{29,30,32,33,\ldots,41\}$.
[Hereditary table](evidence/block40-41-pivot-certificate.json)
· [Pentagon checks](evidence/minimal-odd-girth5-certificate.json)

## External results at the main transitions

| Result | Hypotheses and use |
| --- | --- |
| Bondy and Erdős, odd two-colour cycles | The exact bound $R(C_{11},C_{11})=21$ applies to a red independent 21-set, where all edges are blue or green. [Original paper](https://www.renyi.hu/~p_erdos/1973-22.pdf) |
| Nikiforov and Schelp, Theorem 2 | Take cycle length 11 and $\beta=4/11$ or $5/11$. The two-colourings of the 18- and 17-vertex complete graphs avoid $C_{11}$ in both colours and $0<\beta\le\lfloor11/2\rfloor/11$. [Full version](https://arxiv.org/pdf/math/0602627) |
| Füredi and Gunderson, Theorem 1 | Use the exact extremal function for ordinary $C_{11}$-free graphs, with $k=5$ in $C_{2k+1}$. Orders at least 18 have value $\lfloor n^2/4\rfloor$ and the smaller orders use the separate finite cases. [Original text](https://arxiv.org/pdf/1310.6766) |
| Erdős–Gallai and Kopylov | Erdős–Gallai gives a cycle of length at least 11 from more than $5(n-1)$ edges. Kopylov applies to individual 2-connected blocks of order at least 11 with circumference at most ten. [Erdős–Gallai](https://doi.org/10.1007/BF02024498) · [Kopylov](https://www.mathnet.ru/eng/dan40958) |
| Füredi, Kostochka, Luo and Verstraëte, Theorem 2.2 | For the short blocks in the order-39 reduction use $k=11$, $t=5$, with circumference at most ten. The theorem applies for order $s\ge11$ and gives the bound $\max(4s-7,3s+4)$ or containment in $H_{s,11,2}$ or $H_{s,11,5}$. The reduction uses this stability bound at $s\ge14$. [Theorem 2.2](https://arxiv.org/pdf/1704.02866v1#page=3) |
| Dirac | The short remainder of order 16 in the order-39 reduction is considered only in the one-block case. If its minimum degree were at least six, its 2-connectivity would give circumference at least $\min(16,12)=12$. [Original paper](https://doi.org/10.1112/plms/s3-2.1.69) |
| Brandt | A nonbipartite graph with more than $\lfloor(n-1)^2/4\rfloor+1$ edges has every cycle length from three to its circumference. At block order 31 the edge count is at least 228 and the threshold is 226. Each application verifies the circumference separately. [Original paper](https://doi.org/10.1016/S0166-218X(97)00032-2) |
| Brandt, Faudree and Goddard, Theorems 1.7 and 1.8 | For Theorem 1.7 the graph is nonbipartite with $\delta\ge(n+2)/3$ and circumference at least 11. For Theorem 1.8 at orders 29 and 32 use nonbipartiteness, triangle-freeness, $\delta>n/3$ and the order bound ruling out $C_5$. The numeric applications are above. [Published article](https://doi.org/10.1002/%28SICI%291097-0118%28199803%2927%3A3%3C141%3A%3AAID-JGT3%3E3.0.CO%3B2-O) |

## Block-40 dependency cut

The main argument uses the $D(m)-1$ bipartite remainder
bounds and the exclusion of $K_{6,6}$. The standalone support file retains the degree-eight core
budgets, routing functions and two-layer $K_{6,6}$ test.
The pivot replays the core budgets directly from the order-38
dense-core table before checking the pivot certificates.
The odd-girth-five checker uses the same degree-list and
routing functions. [Mathematical statements and proofs](LEMMAS.md)
· [Extracted support](evidence/block40_support.py)

The pivot and odd-girth-five checkers both use this support.
The pivot also reruns the block-40 dense-core arithmetic. The
index lists the SHA-256 digests of the files in this archive.
The main proof uses the paths and density arguments from the
two lemmas.
[Certificate index](certificates.json)

## Verification scope

The 33 reference outputs in the main argument can be compared
byte for byte using the standalone replay commands. The
Python checkers use the standard library, and the C++ checkers
compile locally with a C++20-capable compiler.
[Replay instructions](README.md)

Replay checks the finite enumerations, bounds and reference
outputs described in the dossier. Mathematical review must also
check the derivation and exhaustiveness of the case splits and
the applicability of the cited results.

## Lean 4 audit

The formalisation establishes `RamseyC11.ramseyNumber41 :
RamseyC11.IsRamseyNumber 41` without additional hypotheses. The
definition in `RamseyC11/Statement.lean` quantifies over symmetric
three-colourings. Its cycle witness uses eleven distinct vertices,
and the successor modulo eleven includes the closing edge.
Minimality rules out the Ramsey property at every smaller order.

| Result | Lean source |
| --- | --- |
| Avoiding colouring on every order through 40 | `RamseyC11/LowerBound.lean` |
| Independence at most 16 and dense-block reduction | `RamseyC11/Independence.lean` and `RamseyC11/BlockBounds.lean` |
| Exclusions for seven- and eight-edge ears of a triangle | `RamseyC11/TriangleSevenEar.lean` and `RamseyC11/TriangleEightEar.lean` |
| Exclusion of the remaining triangle case and final equality | `RamseyC11/TriangleExclusion.lean` and `RamseyC11.lean` |

Lean 4.34.1 reports exactly `propext`, `Classical.choice` and
`Quot.sound`. The formalisation uses the libraries bundled with Lean
and modules reused from the frozen $C_9$ development. The native
formalisation trace records 34 successful kernel replays, including
the returned verdict for the final theorem and its receipt by
Episteme-R. Independent mathematical review remains pending.
Erdős Problem 556 remains open in general.
