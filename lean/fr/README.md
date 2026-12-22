# Preuves formelles

[Accueil](../../fr/README.md) · [English](../README.md) · [Catalogue des publications](../../fr/CONTENTS.md)

Chaque entrée relie un résultat mathématique à son énoncé formel et aux instructions de vérification. Les sources accompagnent la [publication correspondante](../../fr/CONTENTS.md).

## Combinatoire

### Théorie de Ramsey des cycles

Ces trois preuves utilisent Lean 4.34.1. Pour chaque déclaration indiquée, `#print axioms` doit renvoyer uniquement `propext`, `Classical.choice` et `Quot.sound`.

#### Cycles

**[Nombres de Ramsey tricolores des cycles](../../erdos-556-ramsey-cycles/fr/README.md)**

R₃(Cₙ) ≤ 4n − 3 pour n ≥ 4, avec égalité pour n impair ≥ 5.

- Borne supérieure · `Erdos556External.MasterScopeR180.master`
- Arêtes non orientées · `Erdos556External.MasterScopeR180.annexA`
- Ordre minimal · `Erdos556External.MasterScopeR180.least_order`
- Égalité pour les longueurs impaires · `Erdos556External.OddEquality.odd_exact`

[Énoncés](../../erdos-556-ramsey-cycles/lean/Verify556.lean) · [Définitions](../../erdos-556-ramsey-cycles/lean/src/Erdos556/Statement.lean) · [Guide de vérification](../../erdos-556-ramsey-cycles/lean/GUIDE.md) · [Archive des sources](../../erdos-556-ramsey-cycles/lean/sources-lean-556.tar.gz) · [Empreintes](../../erdos-556-ramsey-cycles/lean/SHA256SUMS)

#### C9

**[Le nombre de Ramsey à trois couleurs du cycle de longueur neuf](../../erdos-556-ramsey-c9/fr/README.md)**

La valeur exacte R₃(C₉) = 33. [`RamseyC9.ramseyNumber33`](../../erdos-556-ramsey-c9/lean/RamseyC9/K3Exclusion.lean)

[Commandes de vérification](../../erdos-556-ramsey-c9/README.md#verification) · [PDF français](../../erdos-556-ramsey-c9/fr/MANUSCRIT.pdf)

#### C11

**[Le nombre de Ramsey à trois couleurs du cycle de longueur onze](../../erdos-556-ramsey-c11/fr/README.md)**

La valeur exacte R₃(C₁₁) = 41. [`RamseyC11.ramseyNumber41`](../../erdos-556-ramsey-c11/lean-consolidated/RamseyC11.lean)

Conserver les dossiers C9 et C11 côte à côte. C11 importe des modules communs depuis C9.

[Commandes de vérification](../../erdos-556-ramsey-c11/README.md#verification) · [PDF français](../../erdos-556-ramsey-c11/fr/MANUSCRIT.pdf)
