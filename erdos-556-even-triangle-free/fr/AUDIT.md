# Portée de la preuve et de sa reproduction

Christian Hissibini — NDIKI Labs — version 1.0.0.

Le manuscrit présente une preuve écrite de théorie des graphes. Le programme joint contrôle exactement les identités de polynômes rationnels, les marges de suppression pour les trois petits cas et le tableau de Bernstein. La revue externe reste en attente.

## Argument écrit

Tous les entiers k≥2 sont couverts : k=2 par une contradiction directe sur les quadrilatères, k=3,4,5 par suppression des petits degrés et k≥6 par la minoration affine à l’ordre initial. Les degrés et les arêtes sont mesurés dans le graphe de l’étape concernée.

Pour une arête uv, les deux voisinages privés sont des stables disjoints. Un chemin sur 2c+2 sommets entre eux se ferme avec uv et les deux attaches en un cycle sur 2c+4 sommets distincts. Le premier comptage compte chaque quadrilatère quatre fois et le comptage des paires opposées le compte deux fois. Les paires ayant des voisins communs sont non adjacentes.

La borne externe est le théorème 1 et le tableau III de Gyárfás–Rousseau–Schelp, page imprimée 86. Les chemins y sont comptés en sommets. L’absence de chemin sur 2c+2 sommets exclut les chemins pairs plus longs par restriction. Une part vide satisfait directement la borne locale. [Article original](https://users.renyi.hu/~gyarfas/Cikkek/18_GyarfasRousseauSchelp_AnExtremalProblemForPathsInBipartiteGraphs.pdf).

Pour k≥6, les deux identités se raccordent à d=2c+1 et donnent une même minoration affine. Le polynôme final a des coefficients positifs après c=t+4, t≥0. Pour k=3,4,5, la borne de Mantel empêche de supprimer tout le graphe. Le cœur a un ordre dans [4c+2,8c+13]. M(n) y est positif et l’expression quadratique en arêtes utilisée pour la substitution y est croissante. Les quatre coefficients de Bernstein sont positifs dans chacun des trois cas.

## Contrôles exacts

`proof/check_algebra.py` utilise l’arithmétique rationnelle de Python. Il ne lit aucun reçu privé et n’importe aucun service de recherche. Les quatre identités sont vérifiées par leurs coefficients exacts. Les douze coefficients de Bernstein et les marges de suppression sont recalculés. `verify.py` contrôle aussi le manifeste et compare le résultat JSON avec la référence conservée.

Les déductions de graphe sont écrites dans les manuscrits ; le programme contrôle les identités annoncées. L’annexe formule l’énoncé quantifié.

## Langues et attribution

Le français accompagne les mêmes hypothèses, théorème, calculs, bibliographie et version scientifique que l’anglais principal. Chaque édition contient la déclaration méthodologique complète, disponible également dans `METHODOLOGY.md` et `fr/METHODOLOGIE.md`.
