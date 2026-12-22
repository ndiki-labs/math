# C₁₃ · Retours vers les marques du triangle à l’ordre 46

On reprend les 39 profils de la [branche du triangle](C13-ORDRE46-CLIQUES4-ET5.md).
Le bloc porte au moins 386 arêtes. Le motif est le triangle,
l’oreille, ses attaches terminales et, s’il y en a une,
une corde de saut maximal. Le reste a \(42-p\) sommets pour
une oreille de longueur \(p\).

On [transporte le critère de l’ordre 45](C13-K3-ORDRE45-MARQUES-ET-TURAN.md).
Un chemin de \(r\) arêtes dans le reste depuis un sommet vers
une marque fixe deux ancres à l’arrivée. Il interdit au
sommet de départ une attache à toute position du motif
reliée à une de ces ancres par un chemin de \(11-r\) arêtes.
On vérifie le plafond restant pour chacune des trois
paires d’ancres possibles.

Les bornes sur les extrémités de chemins entre marques
donnent le crédit dans la classe marquée. Le nombre de
sommets non marqués avec une attache à une marque donne
un second crédit, qui porte sur des sommets distincts.
Pour chaque budget entier \((e(M),e(M,L),e(L))\), on applique
aussi la borne des voisinages saturés et les plafonds
d’arêtes des induits du reste. On conserve la borne la
plus stricte à chaque profil.

Le [rejeu](verifier-c13-ordre46-retours-vers-marques.py)
exclut les effectifs 25, 26 et 27 à onze arêtes, et
18, 19 et 20 à douze arêtes. Le plafond est au plus 385
pour ces six profils. Restent 25 profils à onze arêtes
et huit à douze arêtes.
