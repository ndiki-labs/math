# Three-colour Ramsey bounds for cycles

**Christian Hissibini** · NDIKI Labs · [Français](fr/README.md)

[Zenodo · DOI 10.5281/zenodo.25523638](https://doi.org/10.5281/zenodo.25523638)

For every integer $n\ge 4$, every three-colouring of the edges of $K_{4n-3}$ contains a monochromatic simple cycle of length exactly $n$. For odd $n\ge 5$ the bound is sharp.

$$R_3(C_n)\le 4n-3\quad(n\ge4),\qquad R_3(C_n)=4n-3\quad(n\ge5\text{ odd}).$$

Erdős problem 556 · Preprint · Lean 4.34.1 verified the upper bound and equality for odd lengths.

| Read | Check |
| --- | --- |
| [English paper](MANUSCRIPT.pdf) · [LaTeX](MANUSCRIPT.tex) | [Formal statements](lean/Verify556.lean) |
| [French paper](fr/MANUSCRIT.pdf) · [LaTeX](fr/MANUSCRIT.tex) | [Definitions](lean/src/Erdos556/Statement.lean) |
| [Proof guide](proof/PROOF-GUIDE.md) · [Guide de lecture](proof/PREUVE.md) | [Coverage by length](proof/COUVERTURE.md) |
| [Verification record](AUDIT.md) · [Portée des contrôles](fr/AUDIT.md) | [General theorem](lean/src/MasterScopeR180.lean#L108) · [Odd equality](lean/src/OddExact556.lean#L9) |

[Companion works and references 11–15](REFERENCES.md)

Page 8 reproduces the definitions and the four checked statements. Page 9 maps lengths 580 through 583 to the corresponding Lean theorems.

[Lean sources](lean/sources-lean-556.tar.gz) · [Checksum](lean/SHA256SUMS) · [Verification guide](lean/GUIDE.en.md)
