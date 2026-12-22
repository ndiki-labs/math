# Nombres de Ramsey tricolores des cycles

**Christian Hissibini** · NDIKI Labs · [English](../README.md)

[Zenodo · DOI 10.5281/zenodo.25523638](https://doi.org/10.5281/zenodo.25523638)

Pour tout entier $n\ge4$, toute coloration à trois couleurs des arêtes de $K_{4n-3}$ contient un cycle simple monochromatique de longueur exactement $n$. La borne est optimale pour chaque entier impair $n\ge5$.

$$R_3(C_n)\le 4n-3\quad(n\ge4),\qquad R_3(C_n)=4n-3\quad(n\ge5\text{ impair}).$$

Problème d’Erdős nº 556 · Prépublication · Lean 4.34.1 a vérifié la borne supérieure et l’égalité pour les longueurs impaires.

| Lecture | Vérification |
| --- | --- |
| [Manuscrit français](MANUSCRIT.pdf) · [LaTeX](MANUSCRIT.tex) | [Énoncés formels](../lean/Verify556.lean) |
| [Manuscrit anglais](../MANUSCRIPT.pdf) · [LaTeX](../MANUSCRIPT.tex) | [Définitions](../lean/src/Erdos556/Statement.lean) |
| [Guide de lecture](../proof/PREUVE.md) · [Proof guide](../proof/PROOF-GUIDE.md) | [Couverture par longueur](../proof/COUVERTURE.md) |
| [Portée des contrôles](AUDIT.md) · [Verification record](../AUDIT.md) | [Théorème général](../lean/src/MasterScopeR180.lean#L108) · [Égalité impaire](../lean/src/OddExact556.lean#L9) |

[Travaux associés et références 11 à 15](../REFERENCES.md)

La page 8 reproduit les définitions et les quatre énoncés contrôlés. La page 9 relie les longueurs 580 à 583 aux théorèmes Lean correspondants.

[Sources Lean](../lean/sources-lean-556.tar.gz) · [Empreinte](../lean/SHA256SUMS) · [Guide de vérification](../lean/GUIDE.md)
