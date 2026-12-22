# Fermer la maille cinq à l’ordre 43 et contraindre \(K_9\)

Le bloc bleu \(B\), d’ordre \(b\), est 2-connexe
et vérifie \(\alpha(B)\le20\). Son budget est
\(e(B)\ge392-\binom{50-b}{2}\). On reprend les
[réductions des 19 couples](C13-CLIQUE10-ET-CYCLES-DISJOINTS.md).
Le [contrôle entier](verifier-c13-coupe43-clique9.py)
rejoue les deux budgets.

## Le bloc d’ordre 43

À la maille cinq, les seules suites de retraits
qui atteignent encore le budget de 371 arêtes
sont quatre ou cinq pentagones disjoints,
suivis d’un reste biparti. Pour une suite
\(\mathcal C\), soit \(E_0\) la somme des budgets
sur les cycles et leurs coupes mutuelles,
avec le crédit dû au couplage des coupes pleines.
Si le reste a des côtés de tailles \(a,b'\),
le déficit \(D\) de leur coupe satisfait
\[
D\le ab'+E_0+2(a+b')|\mathcal C|-371 .
\]
On prend aussi la borne de déficit conservée
pendant les retraits.

Sur le côté de taille \(a\), posons
\(k=\lfloor(b'-5)/2\rfloor\). Si au moins six
sommets manquent au plus \(k\) voisins, deux
extrémités de degré au moins \(k+2\) se relient
par les chemins de longueurs 4, 6, 8 et 10.
Choisissons jusqu’à quatre intermédiaires
parmi ces six, distincts des deux extrémités.
Les deux raccords terminaux offrent chacun
deux choix distincts à réserver. Chaque paire
d’intermédiaires successifs offre au moins cinq
voisins communs. On choisit ces raccords sans
réutiliser un sommet. Comme un pentagone ne
donne que les arcs impairs de longueur un ou
trois, les chemins de huit et dix arêtes
suffisent pour exclure les ancres distinctes
de deux extrémités conservées d’un même côté.

On ne met donc de côté que les sommets de
degré au plus \(k+1\), chacun coûtant au moins
\(b'-k-1\) défauts. Les mêmes comptes valent sur
l’autre côté. On ajoute le crédit des stables
des cycles hors ancres, et on ne compte qu’une
fois les défauts incidents aux deux groupes
écartés. Le plafond descend à 300 arêtes dans
la suite à quatre pentagones et à 288 dans
celle à cinq. Les suites déjà exclues ont un
plafond d’au plus 366. L’ordre 43 est donc
impossible à la maille cinq.

## Les longues oreilles et les ancres de \(K_9\)

Supposons \(K=K_9\) dans un bloc de maille
trois sans \(K_{10}\). Posons \(R=B-K\) et \(r=|R|\).
Deux sommets de \(R\) sont incompatibles s’ils
peuvent choisir des ancres distinctes dans \(K\).
Un chemin de \(p\) arêtes entre eux, pour
\(3\le p\le10\), fermerait \(C_{13}\) avec deux
attaches et un chemin de \(11-p\) arêtes dans \(K\).

S’il existe un chemin d’au moins trois arêtes
entre des sommets incompatibles, choisissons-en
un de longueur minimale \(p\ge11\). Il a au
plus trois cordes, celles qui réduiraient la
longueur à un ou deux. Les positions 3 à
\(p-3\) ne sont pas attachées, car une de leurs
ancres donnerait un chemin plus court vers
une extrémité portant une ancre distincte. Chaque sommet hors
du chemin a au plus trois voisins sur lui.
En effet deux voisins espacés de trois à
\(p-1\) permettent un raccourci d’au moins
trois arêtes. Si les deux extrémités du chemin
sont voisines d’un même sommet extérieur, tout
troisième voisin serait à distance de trois à
\(p-1\) d’au moins une de ces extrémités.

Soit \(D_K=\sum_{x\in R}(d_K(x)-1)_+\) et
\(f=\operatorname{ex}(\,\cdot\,,C_{13})\).
Avec \(\ell=r-p-1\), le compte donne
\[
e(B)\le36+r-(p-5)+D_K+p+3+3\ell+f(\ell)
\le 44+r+D_K+3(r-12)+f(r-12).
\]
Les douze ordres demandent au moins 28 unités de
\(D_K\). Chacune des attaches multiples contribue
au plus sept, puisque \(K_{10}\) est exclu.
Le contrôle donne donc de quatre à dix-huit
sommets multiples selon l’ordre. Ce budget ne
s’applique que si la longue oreille existe.
[Füredi–Gunderson](https://arxiv.org/pdf/1310.6766#page=3)

Indépendamment de ce cas, quatre sommets à six
ancres ou plus ne peuvent avoir une union d’au
moins huit ancres. Le critère de Hall, avec deux
copies par sommet, fournirait deux ancres
distinctes par sommet et huit ancres distinctes
au total. On joint les quatre oreilles de deux
arêtes par quatre raccords dans la clique, dont
l’un utilise le neuvième sommet de la clique. Le cycle obtenu
a \(8+3+2=13\) arêtes. Si au moins quatre sommets
ont six ancres ou plus, leur union totale a
donc taille au plus sept. Pour atteindre huit,
il suffirait de partir d’un ensemble d’au moins
six ancres et d’ajouter au plus deux autres
ensembles, puis de compléter à quatre sommets.
