# C₁₃ · Plafond exact de la coupe à 4-cœur vide

À l’ordre 46, on reprend les [motifs à ancres fixées](C13-ORDRE46-MOTIFS-ANCRAGES-FIXES.md)
pour \(K_4\) et \(K_5\). Leur reste se divise en deux parts
de tailles \(a,b\), avec \(a\) sommets à plusieurs ancres et
\(b\) autres sommets. On désigne par \(D\) la coupe bipartie
entre ces deux parts.

Si le 4-cœur de \(D\) est vide et \(a,b\ge3\), on retire
successivement des sommets de degré au plus trois jusqu’à
ce qu’une part ait trois sommets. Si l’autre part en a
alors \(s\), les arêtes restantes valent au plus \(3s\).
Le plafond de la coupe est donc \(3(a+b-3)\). Le défaut
sous ce plafond est la somme des arêtes manquantes dans
la coupe terminale et des déficits à trois aux retraits.

Supposons \(a,b\ge4\). On reconstruit la coupe en sens
inverse. Au premier moment où les deux parts ont au moins
quatre sommets, une part a exactement quatre sommets.
Pour un sommet de départ prescrit, on prend quatre
sommets de l’autre part qui comprennent ce départ s’il
s’y trouve et autant de voisins réels que possible du
dernier sommet ajouté. Le graphe ainsi induit est un
\(K_{4,4}\) privé d’au plus \(D_0+1\) arêtes, où \(D_0\)
est le déficit sous \(3(a+b-3)\). Cette borne suit du
fait que les trois premiers sommets de la petite part
ont au plus les défauts déjà payés avant le dernier ajout
et que ce dernier possède au moins trois attaches moins
ses propres défauts.

- Pour \(D_0\le1\), toute paire non adjacente de parts
  opposées a une somme de degrés d’au moins cinq.
  La fermeture bipartie donne un cycle hamiltonien,
  donc un chemin de longueur sept à partir de tout sommet.
- Pour \(D_0=2\), il manque au plus trois arêtes. Si leurs
  défauts ne se concentrent pas sur un sommet, au plus
  une non-arête a une somme de degrés inférieure à cinq.
  On ferme les autres puis celle-ci. Dans le cas d’un
  sommet de degré un, le sous-graphe restant est un
  \(K_{3,4}\). Tout sommet de la grande part y commence
  un chemin de six arêtes. Tout sommet de la petite part
  en commence un qui se termine au sommet de degré un,
  ou l’inverse si celui-ci est le départ.

Chaque sommet ajouté ensuite a au moins un voisin dans
le graphe déjà reconstruit. On prolonge depuis ce voisin
un chemin par la nouvelle arête. Ainsi, au déficit d’au
plus un, tout sommet commence un chemin de sept arêtes.
Au déficit deux, tout sommet commence un chemin de six
arêtes. Leurs préfixes donnent des retours pairs de
longueur 2, 4 ou 6 pour les marques et des retours
impairs de longueur 1, 3 ou 5 pour les autres sommets.
Au déficit d’au plus un, on dispose aussi de la longueur
7 pour ces derniers.

Le [contrôle](verifier-c13-ordre46-coupe-coeur-vide.py)
combine ces retours et les autres conditions de longueur
sur les mêmes supports d’attaches. Il écarte onze des
douze profils de \(K_4\) et huit des onze profils de \(K_5\).
Restent, sur une oreille de onze arêtes, 16 marques pour
\(K_4\), et 15, 16 ou 24 marques pour \(K_5\).
Les 39 profils du triangle restent ouverts.
