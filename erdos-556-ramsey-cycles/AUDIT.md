# Lean verification scope

[Statements](lean/Verify556.lean) · [Coverage](proof/COUVERTURE.md) · [Dossier](README.md)

On 21 December 2026, Lean 4.34.1 replayed the 690,718 declarations needed for the three general conclusions in an empty environment at trust level zero. The three exact-type checks finished without open obligations. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

The master replay finished on 21 December 2026 at 22:24:53 (UTC−5), corresponding to 03:24:53 UTC on 22 December. The three statements were accepted at 22:45:15 (UTC−5), corresponding to 03:45:15 UTC on 22 December.

For odd lengths from 5 onwards, the lower bound and its implications passed a separate check on 1,924 declarations. Equality follows by composition with the verified upper bound.

## Reading the types and locating the cases

The [definitions](lean/src/Erdos556/Statement.lean) specify symmetry, injectivity and the closing edge. The [least-order predicate](lean/src/Erdos556/RamseyBridge.lean#L10) excludes every smaller order. The [three upper-bound types](lean/src/ExactTypes.lean) and [odd equality](lean/src/ExactOddTypes.lean) have separate tests. Appendix A displays their expanded versions.

The [first case split](lean/src/MasterScopeR180.lean#L110) routes lengths of at least 582 to the [parity lemma](lean/src/Erdos556External/MasterTail582.lean#L11). It selects two distinct arguments. Lengths 580 and 581 still use the [even result from 232](lean/src/MasterScopeR180.lean#L186) and [odd range from 377 through 581](lean/src/MasterScopeR180.lean#L269). Appendix B lists the four inputs on either side of this transition.

## Scope and counts

The import graph includes 9,766 modules for the upper bound and two additional modules for odd equality. The same total is obtained by adding 8,471 project modules, seven graph theory modules from the [`D5` directory of trureturing](https://github.com/the-omega-institute/trureturing/tree/d89d310fc52b31f6be3359832a1ecf46c7c14159/D5/S3/Combinatorics/Graph) and 1,290 library modules. Four test modules are counted separately from these 9,768 modules. A module can contain many declarations. The two replay counts measure declarations and should neither be added together nor taken as the archive size.

The axiom checks cover the dependencies of all four conclusions. The scan for `sorry` and `native_decide` covers the project sources. Historical source comments sometimes describe the stage at which a lemma was written. Start with [Verify556.lean](lean/Verify556.lean).

## Source reconstruction

The [verification result](lean/result.json) dated 2026-12-22 UTC is `SOURCE_PASSED`. The build started in an empty directory with no compiled project objects. The last command checked 9,765 module records from this build and recompiled `MasterScopeR180`, `OddLower556` and `OddExact556`. All six checks passed. Dependency selection identified 691,080 declarations for the four conclusions. The optional joint replay of all four conclusions in a single empty environment is a separate operation.

[Sources](lean/sources-lean-556.tar.gz) · [SHA-256 checksum](lean/SHA256SUMS) · [Guide](lean/GUIDE.en.md) · [Axioms](lean/Verify556.log) · [Verification details](lean/verification.json)

The 32 adjustments to the historical sources are documented in `reference/source-adjustments.json` in the archive. Both `README.md` and `README.en.md` are at the root of the extracted directory.

### Comparison with the historical context

Dependency selection for all four conclusions identified 690,727 declarations in the historical context and 691,080 in the reconstruction. A name-based comparison found 35,063 additions, 34,710 removals, 9,645 differences in body fingerprints and 134 differences in type fingerprints. A targeted review of 25 modules matched 112 of these types under different generated names and reconciled the other 22 by comparing the types of the auxiliary proofs they reference. The four conclusions retain their original structural type and body fingerprints. This diagnostic does not certify identity of all intermediate proof terms. The source verification relies on Lean's checks.
