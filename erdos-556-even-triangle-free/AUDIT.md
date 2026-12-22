# Proof and reproduction scope

Christian Hissibini — NDIKI Labs — version 1.0.0.

The manuscript gives a written graph proof. Its companion program checks exact rational polynomial identities, the degree-deletion margins for the three initial cases and the Bernstein table. External peer review remains pending.

## Written argument

The cases partition all integers k≥2: k=2 is a direct quadrilateral contradiction, k=3,4,5 use degree deletion, and k≥6 use the common affine bound at the original graph order. Degrees and edge counts refer to the graph present at the step where they are used.

For each edge uv, triangle-freeness makes its two private neighbourhoods disjoint independent sets. A path with 2c+2 vertices between them closes with uv and the two attachments into a cycle with 2c+4 distinct vertices. The upper quadrilateral count counts each cycle four times. The count by pairs of opposite vertices counts each cycle twice. Pairs with common neighbours are nonadjacent.

The external path bound is Gyárfás–Rousseau–Schelp, Theorem 1 and Table III, printed page 86. That paper counts path length here by vertices. Excluding its path on 2c+2 vertices excludes longer even paths by restriction. Empty parts satisfy the local bound directly. [Original paper](https://users.renyi.hu/~gyarfas/Cikkek/18_GyarfasRousseauSchelp_AnExtremalProblemForPathsInBipartiteGraphs.pdf).

For k≥6, the two degree ranges meet consistently at d=2c+1. Their squares give a common affine lower bound. The final polynomial has positive coefficients after c=t+4, t≥0. For k=3,4,5, Mantel’s bound prevents complete deletion. The surviving graph has order in [4c+2,8c+13]; M(n) is positive there, and the substituted quadratic edge expression is increasing for the allowed nonnegative edge counts. The four Bernstein coefficients are positive in each of the three cases.

## Exact controls

`proof/check_algebra.py` uses Python’s rational arithmetic. It imports no research service and reads no private receipt. Its four polynomial identities are checked as exact coefficient identities, not by sampling parameter values. The twelve Bernstein coefficients and the deletion margins are also recalculated. `verify.py` additionally checks the file manifest and compares the resulting JSON value with the retained reference output.

The arithmetic program checks the displayed identities. The graph deductions are the written arguments above and in the manuscripts. The appendix is a quantified mathematical statement.

## Languages and attribution

The French manuscript accompanies the same theorem, assumptions, calculations, bibliography and scientific version as the English primary. The complete methodology declaration appears in each language and is available in `METHODOLOGY.md` and `fr/METHODOLOGIE.md`.
