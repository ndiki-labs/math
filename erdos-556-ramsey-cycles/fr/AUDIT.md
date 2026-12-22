# Portée du contrôle Lean

[Énoncés](../lean/Verify556.lean) · [Couverture](../proof/COUVERTURE.md) · [Dossier](README.md)

Le 21 décembre 2026, Lean 4.34.1 a rejoué les 690 718 déclarations requises par les trois conclusions du maître à partir d’un environnement vide, au niveau de confiance zéro. Les trois contrôles de type ont abouti sans obligation ouverte. Les seuls axiomes sont `propext`, `Classical.choice` et `Quot.sound`.

Le rejeu du maître s’est terminé le 21 décembre 2026 à 22 h 24 min 53 s (UTC−5), soit le 22 décembre à 03 h 24 min 53 s UTC. La qualification des trois énoncés a suivi à 22 h 45 min 15 s (UTC−5), soit 03 h 45 min 15 s UTC le 22 décembre.

Pour les impairs à partir de 5, la borne inférieure et ses implications ont passé un contrôle séparé sur 1 924 déclarations. L’égalité est obtenue par composition avec le maître vérifié.

## Lire les types et retrouver les cas

[Les définitions](../lean/src/Erdos556/Statement.lean) fixent la symétrie, l’injectivité et la dernière arête du cycle. Le [plus petit ordre](../lean/src/Erdos556/RamseyBridge.lean#L10) exclut tous les ordres strictement inférieurs. Les [trois types de la borne supérieure](../lean/src/ExactTypes.lean) et le [type de l’égalité impaire](../lean/src/ExactOddTypes.lean) sont contrôlés séparément. Leurs versions développées figurent à l’annexe A.

La [première distinction](../lean/src/MasterScopeR180.lean#L110) renvoie les longueurs d’au moins 582 au [lemme de parité](../lean/src/Erdos556External/MasterTail582.lean#L11). Celui-ci invoque deux arguments distincts. Les longueurs 580 et 581 utilisent encore les [cas pairs à partir de 232](../lean/src/MasterScopeR180.lean#L186) et les [cas impairs de 377 à 581](../lean/src/MasterScopeR180.lean#L269). L’annexe B donne les quatre entrées de part et d’autre de cette transition.

## Portée et décompte

Le graphe des imports comporte 9 766 modules pour la borne supérieure et deux modules supplémentaires pour l’égalité impaire. On retrouve le même total en comptant les 8 471 modules du projet, les sept modules de théorie des graphes du [répertoire `D5` de trureturing](https://github.com/the-omega-institute/trureturing/tree/d89d310fc52b31f6be3359832a1ecf46c7c14159/D5/S3/Combinatorics/Graph) et les 1 290 modules des bibliothèques. Les quatre modules de test s’ajoutent à ces 9 768 modules. Un module peut contenir de nombreuses déclarations. Les deux décomptes de déclarations rejouées ne mesurent donc pas la taille de l’archive et ne doivent pas être additionnés.

Le contrôle des axiomes porte sur les dépendances des quatre conclusions. L’examen de `sorry` et de `native_decide` porte sur les sources du projet. Les commentaires historiques des fichiers Lean décrivent parfois l’étape où un lemme a été écrit. Le point d’entrée est [Verify556.lean](../lean/Verify556.lean).

## Reconstruction à partir des sources

Le [résultat de vérification](../lean/result.json) du 2026-12-22 UTC vaut `SOURCE_PASSED`. La reconstruction est partie d’un dossier vide, sans objet compilé du projet. La dernière commande a vérifié les reçus de 9 765 modules de cette reconstruction et recompilé `MasterScopeR180`, `OddLower556` et `OddExact556`. Les six contrôles ont réussi. La sélection des quatre conclusions comporte 691 080 déclarations. Ce chiffre mesure les dépendances identifiées par le programme. Le rejeu facultatif de ces quatre conclusions réunies depuis un environnement vide est une opération distincte.

[Sources](../lean/sources-lean-556.tar.gz) · [Empreinte SHA-256](../lean/SHA256SUMS) · [Guide](../lean/GUIDE.md) · [Axiomes](../lean/Verify556.log) · [Détail du contrôle](../lean/verification.json)

Les 32 adaptations des sources historiques sont documentées dans `reference/source-adjustments.json` de l’archive. Les fichiers `README.md` et `README.en.md` se trouvent à la racine du dossier extrait.

### Comparaison avec le contexte historique

La sélection des quatre conclusions comportait 690 727 déclarations dans le contexte historique. La reconstruction en sélectionne 691 080. La comparaison par nom a relevé 35 063 ajouts, 34 710 retraits, 9 645 différences d’empreinte de corps et 134 différences d’empreinte de type. Pour ces 134 cas, la comparaison ciblée de 25 modules a retrouvé 112 types sous d’autres noms générés et rapproché les 22 autres après vérification des types des preuves auxiliaires référencées. Les empreintes structurelles des types et des corps des quatre conclusions sont inchangées. Ce diagnostic ne certifie pas l’identité de tous les termes intermédiaires. La validité de la reconstruction repose sur les contrôles de Lean.
