# Le nombre de Ramsey à trois couleurs du cycle de longueur neuf

Christian Hissibini · NDIKI Labs · Prépublication du 29 novembre 2026, révisée le 22 décembre 2026

[Manuscrit](MANUSCRIT.pdf) · [Source](MANUSCRIT.tex) · [Audit](AUDIT.md) · [Version anglaise](../MANUSCRIPT.pdf)

La preuve complète des deux bornes figure dans `../lean/`. Depuis le dossier parent, suivre les [commandes de vérification](../README.md) sous Lean 4.34.1. Le noyau donne `RamseyC9.IsRamseyNumber 33`. Seuls `propext`, `Classical.choice` et `Quot.sound` interviennent. Les 28 programmes archivés peuvent être rejoués séparément sous Python 3.10 ou ultérieur avec un compilateur C++20. Le [dépôt logiciel initial](https://doi.org/10.5281/zenodo.24605340) retrace une étape antérieure de la recherche.

Recompiler les sources séparément avec XeLaTeX ou Tectonic dans une copie de travail. La [licence](../LICENSE) est CC BY 4.0 pour les textes et données, MIT pour le code original. La relecture mathématique indépendante reste à mener.
