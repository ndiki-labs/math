# \(C_{13}\) · Fermeture des huit derniers profils du \(K_5\) à l’ordre 45

Le [couplage des ancres à l’ordre 45](C13-ORDRE45-ANCRAGES-COMMUNS.md)
laisse huit profils du \(K_5\). Dans chacun, l’oreille a
onze arêtes et le reste \(Q\) compte 28 sommets. Il est
partagé entre \(M\), les sommets à au moins deux attaches
dans la clique, et \(L\). Il reste de 16 à 23 marques.
Tout chemin de sept arêtes dans \(Q\) entre deux marques
fermerait un \(C_{13}\) via deux ancres distinctes et
un chemin de quatre arêtes dans la clique.

La [réduction du cœur de la coupe](C13-PETITES-CLIQUES-ATTACHES-ET-COEUR.md)
traite le 4-cœur du biparti \(G[M,L]\). On reprend ses
plafonds quand le cœur est non vide. Quand il est vide,
on peut retirer les sommets par degré au plus trois
jusqu’à en conserver six. Ces six sommets portent au
plus neuf arêtes, puisque la coupe est bipartie. Il vient
\[
e(M,L)\ \le\ 3(28-6)+9\ =\ 75.
\]
Le plafond précédent de cette branche était 84.

Le [contrôle exact](verifier-c13-k5-ordre45-coeur-vide.py)
couple cette borne aux mêmes plafonds d’ancres et de
retours que le contrôle de reprise. Il exclut les huit
profils au seuil de 382 arêtes. Les variables du contrôle
sont des longueurs, des positions, des effectifs et des
budgets d’arêtes.
