# Le nombre de Ramsey à trois couleurs du cycle de longueur onze

Christian Hissibini · NDIKI Labs · Prépublication du 1er décembre 2026, révisée le 22 décembre 2026

[Manuscrit](MANUSCRIT.pdf) · [Source](MANUSCRIT.tex) · [Guide](GUIDE.md) · [Lemmes](LEMMAS.md) · [Audit](AUDIT.md)

Conserver côte à côte les deux dossiers extraits. Les 50 fichiers de la preuve consolidée de C11 utilisent 38 dépendances du projet C9 inclus. Depuis le dossier parent, suivre les [commandes de vérification](../README.md) avec Lean 4.34.1 et Python 3.10 ou ultérieur. Le plus grand module nécessite au moins 72 Gio disponibles. Seuls `propext`, `Classical.choice` et `Quot.sound` interviennent dans `RamseyC11.ramseyNumber41`. La vérification indépendante des 33 calculs dans `../proof/` nécessite aussi un compilateur C++20.

Recompiler les sources séparément avec XeLaTeX ou Tectonic dans une copie de travail. La [licence](../LICENSE) est CC BY 4.0 pour les textes et données, MIT pour le code original. La relecture mathématique indépendante reste à mener.
