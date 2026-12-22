# C₁₃ · Fermeture du triangle à l’ordre 45

On reprend les [six profils](C13-K3-ORDRE45-ROUTES-ET-VOISINAGES.md)
à 20–25 marques avec une oreille de onze arêtes. Dans le reste
\(Q\), une marque est un sommet adjacent à deux ancres du triangle.
Notons \(M\) les marques et \(L=Q\setminus M\).

## Coupler les chemins et les arêtes du reste

Supposons qu’un sommet de \(Q\) rejoint une marque distincte par un
chemin de \(r\) arêtes dans \(Q\). Fixons les deux ancres du sommet
d’arrivée. Une attache du sommet de départ à une position du motif
reliée à l’une de ces ancres par un chemin de \(11-r\) arêtes
fermerait \(C_{13}\). Le [contrôle](verifier-c13-k3-ordre45-marques-et-turan.py)
majore donc les attaches de chaque extrémité d’un tel chemin en
prenant le maximum sur les trois paires d’ancres possibles.

Les [comptes de retours](C13-PETITES-CLIQUES-RETOURS-COUPLES.md)
minorent le nombre de marques qui sont extrémités d’un chemin de
longueur \(r\) vers une autre marque, selon \(e(M)\) et \(e(M,L)\).
Parmi les sommets de \(L\), au moins
\(\lceil e(M,L)/|M|\rceil\) ont un voisin marqué. Les deux crédits
s’additionnent car ils concernent des sommets distincts.
Pour chaque total d’arêtes dans \(Q\), on coupe encore le budget
d’attaches par le plafond des voisinages des sommets à incidence
maximale. Le calcul porte sur les positions du motif et les trois
effectifs \(e(M)\), \(e(M,L)\), \(e(L)\).

## Dernier cas à 382 arêtes

Les seuls budgets qui atteignent le seuil imposent 20 marques et
dix autres sommets, avec
\[
(e(M),e(M,L),e(L))=(70,104,33).
\]
Le graphe sur \(L\) est sans \(K_4\). Avec dix sommets et 33
arêtes, l’égalité de Turán l’identifie à \(K_{3,3,4}\).
Comme \(e(M,L)=104>\max(|M|,|L|)\), cette coupe contient deux
arêtes disjointes. Leurs bouts dans \(L\) sont reliés par un
chemin de sept arêtes. Si ces bouts appartiennent à la même
part, on utilise l’ordre de parts \(A,B,C,A,B,C,B,A\).
S’ils appartiennent à deux parts distinctes, on utilise
\(A,B,C,A,B,C,A,B\). Il suffit d’au plus trois sommets dans
chaque part.

Les deux arêtes de la coupe complètent un chemin de neuf arêtes
entre deux marques. On choisit deux ancres distinctes pour ses
bouts. Les deux attaches et le chemin de deux arêtes dans le
triangle ferment alors \(C_{13}\).

Les six profils sont ainsi écartés. Avec les exclusions
précédentes, cela ferme la branche du triangle à l’ordre 45.
