# Trois coupes de pentagones à l’ordre 49

On reprend les [591 lignes restantes](C13-ORDRE49-CHEMINS-ET-STABLES.md)
du bloc de maille cinq à l’ordre 49. Le graphe est sans triangle
et sans \(C_{13}\). Les pentagones ci-dessous sont parmi les cycles
retirés successivement et sont deux à deux disjoints.

## Une oreille à travers deux autres pentagones

Soient \(P,Q,R\) trois de ces pentagones. Supposons que deux
sommets consécutifs \(u,v\) de \(P\) aient respectivement deux
ancres dans \(Q\) et au moins une ancre dans \(R\).
Choisissons une ancre \(r\) de \(v\) dans \(R\). Les deux
ancres de \(u\) dans \(Q\) sont non consécutives. Notons \(q_0\)
leur unique voisin commun sur \(Q\).

Si la coupe \(Q,R\) contient au moins cinq arêtes, elle en
contient une \(qr'\) qui évite \(q_0\) et \(r\).
Chacun de ces deux sommets a au plus deux attaches vers le
pentagone opposé. Depuis \(q\), en choisissant une ancre de
\(u\), on dispose à la fois d’un arc de longueur deux et
d’un arc de longueur trois. Cela vaut si \(q\) est une ancre,
en prenant les arcs vers l’autre ancre. Si \(q\) n’est pas
une ancre, cela vaut parce qu’il est distinct de leur milieu.
Entre \(r'\) et \(r\), il existe un arc de quatre arêtes si
les sommets sont consécutifs, ou de trois sinon. On choisit
donc deux arcs dont les longueurs somment à six. Avec les
deux attaches et \(qr'\), on obtient un chemin de neuf arêtes
de \(u\) à \(v\), intérieur à \(Q\cup R\). L’arc de quatre
arêtes dans \(P\) ferme un \(C_{13}\).

## Exclure les triangles de coupes chargées

Par conséquent, lorsque les trois coupes ont au moins cinq
arêtes, aucun sommet de \(P\) doublement attaché à \(Q\) ne
peut être adjacent sur \(P\) à un sommet attaché à \(R\).
Supposons que le premier ensemble possède deux sommets.
L’union de leurs voisinages sur \(P\) a au moins trois
sommets. Le second ensemble en a au moins trois, car sa coupe
porte cinq arêtes et chaque sommet en porte au plus deux.
Ces deux propriétés sont incompatibles.

Il reste le cas d’un unique sommet double vers \(Q\). Le
second ensemble doit éviter les deux voisins de ce sommet,
donc il contient exactement trois sommets. Il en a au moins
deux doublement attachés à \(R\), puisque sa coupe porte au
moins cinq arêtes. En échangeant \(Q,R\) on retrouve le cas
interdit. Ainsi, dans tout triangle de coupes d’au moins cinq
arêtes, les trois coupes ont au plus une attache par sommet
aux deux extrémités. Ce sont des couplages de cinq arêtes.
En particulier, une coupe d’au moins six arêtes ne se trouve
dans aucun triangle dont les deux autres coupes ont cinq
arêtes ou plus.

## Budget sur une famille de pentagones

Soit \(V(t)\) un plafond pour le total des arêtes entre \(t\)
pentagones lorsqu’aucune coupe n’a huit arêtes. Si toutes les
coupes ont au plus cinq arêtes, on obtient \(5\binom{t}{2}\).
Sinon, retirons les deux pentagones d’une coupe d’au moins
six arêtes. Leur coupe contribue au plus sept. Vers tout
autre pentagone, l’une des deux coupes a au plus quatre
arêtes et l’autre a au plus sept. On peut donc prendre
\[
 V(t)=\max\left(5\binom{t}{2}, 7+11(t-2)+V(t-2)\right).
\]
Dans le cas général, s’il existe une coupe d’au moins huit
arêtes, on retire ses deux pentagones. Chacune de leurs
autres coupes a au plus six arêtes par le
[critère des deux oreilles](C13-ORDRE46-COUPLAGE.md#les-coupes-à-sept-et-huit-arêtes).
Par la contrainte triangulaire, une des deux a au plus quatre
arêtes, donc elles somment à au plus dix. On obtient
\[
 U(t)=\max\left(V(t), 10+10(t-2)+U(t-2)\right).
\]
Les deux plafonds valent zéro à \(t=0,1\).

Le [contrôle entier](verifier-c13-ordre49-triangles-de-coupes.py)
combine \(U(t)\) avec les plafonds individuels des autres
coupes et avec les bornes d’attaches indépendantes dans le
reste. Pour les fenêtres du chemin, une paire distante de
huit ou neuf perd au moins une attache par pentagone.
On peut aussi utiliser les deux extrémités d’un triplet
\(4+4\), qui forment une paire à distance huit. Les fenêtres
sont disjointes. Ce crédit porte uniquement sur les attaches,
donc il s’ajoute au plafond des coupes. Les autres crédits
qui utilisaient déjà une perte sur les coupes restent des
plafonds séparés.

Au total, 330 des 591 lignes ont un plafond d’au plus 391 contre
392 arêtes requises. Il reste 261 lignes. Les suites composées de
cinq pentagones, de sept pentagones ou de huit pentagones sont
entièrement exclues par ce couplage.
