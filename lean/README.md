# Formal proofs

[Home](../README.md) · [Français](fr/README.md) · [Publication catalogue](../CONTENTS.md)

Each entry links a mathematical result to its formal statement and verification instructions. The sources are kept with the [corresponding publication](../CONTENTS.md).

## Combinatorics

### Ramsey theory of cycles

The three proofs below use Lean 4.34.1. For each listed declaration, `#print axioms` should return only `propext`, `Classical.choice` and `Quot.sound`.

#### Cycles

**[Three-colour Ramsey bounds for cycles](../erdos-556-ramsey-cycles/README.md)**

R₃(Cₙ) ≤ 4n − 3 for n ≥ 4, with equality for odd n ≥ 5.

- Upper bound · `Erdos556External.MasterScopeR180.master`
- Unordered edges · `Erdos556External.MasterScopeR180.annexA`
- Least order · `Erdos556External.MasterScopeR180.least_order`
- Equality for odd lengths · `Erdos556External.OddEquality.odd_exact`

[Statements](../erdos-556-ramsey-cycles/lean/Verify556.lean) · [Definitions](../erdos-556-ramsey-cycles/lean/src/Erdos556/Statement.lean) · [Verification guide](../erdos-556-ramsey-cycles/lean/GUIDE.en.md) · [Source archive](../erdos-556-ramsey-cycles/lean/sources-lean-556.tar.gz) · [Checksums](../erdos-556-ramsey-cycles/lean/SHA256SUMS)

#### C9

**[The Three-Colour Ramsey Number of the 9-Cycle](../erdos-556-ramsey-c9/README.md)**

The exact value R₃(C₉) = 33. [`RamseyC9.ramseyNumber33`](../erdos-556-ramsey-c9/lean/RamseyC9/K3Exclusion.lean)

[Verification commands](../erdos-556-ramsey-c9/README.md#verification) · [English PDF](../erdos-556-ramsey-c9/MANUSCRIPT.pdf)

#### C11

**[The Three-Colour Ramsey Number of the 11-Cycle](../erdos-556-ramsey-c11/README.md)**

The exact value R₃(C₁₁) = 41. [`RamseyC11.ramseyNumber41`](../erdos-556-ramsey-c11/lean-consolidated/RamseyC11.lean)

Keep the C9 and C11 folders side by side. C11 imports shared modules from C9.

[Verification commands](../erdos-556-ramsey-c11/README.md#verification) · [English PDF](../erdos-556-ramsey-c11/MANUSCRIPT.pdf)
