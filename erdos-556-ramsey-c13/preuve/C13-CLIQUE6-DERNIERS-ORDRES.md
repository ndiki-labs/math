# \(C_{13}\) · Budget du reste avec multiples indépendants

On transporte le [couplage de l’ordre 46](C13-CLIQUE6-ORDRE46-CORDES-ET-ATTACHES.md)
aux ordres 47 à 49. La distance entre deux positions sur
l’oreille qui interdit un détour par un sommet extérieur est
toujours comprise entre \(3\) et \(p-4\). Pour \(p\ge11\), les
quatre familles de sommets à quatre voisins ou plus ont les mêmes
formes et les mêmes raccourcis de longueur six ou sept. Les groupes
de cordes admissibles restent également les mêmes et leurs chemins
à deux cordes ont des longueurs dans \([6,p-1]\).

On améliore le cas où la corde de plus grand paramètre a
\(a+c=3\). Si deux multiples sont adjacents, ils perdent chacun
les deux bouts de l’oreille comme voisins possibles, avec le crédit
de deux arêtes sur \(3u+9\). On traite séparément le cas où les
multiples \(M\) sont indépendants.

Notons \(L\) les autres sommets du reste, \(h=|M|\), \(l=|L|\)
et \(u=h+l\). Si le 3-cœur de la coupe \(M,L\) est vide, le
plafond \(2u-4\) se conserve et \(e(M)=0\). Si le cœur compte
\(c>0\) composantes et \(l_c\) sommets du côté \(L\), le
[couplage des composantes](C13-CLIQUE6-COMPOSANTES-MARQUEES.md)
donne au plus \(2u+l_c-6c\) arêtes de coupe. On utilise la
même majoration des arêtes de \(L\) par les tailles de ses
groupes du cœur. Dans la somme, on peut omettre tout le terme
des arêtes du côté \(M\), y compris le plafond de trois arêtes
du triplet de référence. Le maximum de ces deux budgets
borne \(e(Q)\) quand \(M\) est indépendant.

Le [contrôle d’effectifs](verifier-c13-clique6-derniers-ordres.py)
vérifie le transport pour toutes les longueurs admissibles.
À l’ordre 47, les plafonds sur les profils antérieurement
ouverts sont \(387,372,360\) pour les oreilles de onze, douze
et treize arêtes, sous le plancher 389. L’ordre 48 garde 32
profils à oreille de onze arêtes. L’ordre 49 garde 88 profils
à onze arêtes et 32 à douze arêtes.
