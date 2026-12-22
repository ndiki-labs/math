# K₆ de C₁₃ à l'ordre 43 par le couplage du cœur et des chemins internes

On affine le [budget de l'oreille minimale](C13-CLIQUE6-BLOCS-ET-OREILLES.md).
Notons \(M\) et \(L\) les multiples et les autres sommets
hors de l'oreille. Les deux extrémités de tout chemin de
six arêtes dans \(M\cup L\) ne peuvent appartenir toutes deux
à \(M\). On garde donc le plafond exact sans chemin de six
arêtes sur \(M\), mais on le couple au plafond de la coupe.

## Cœur vide de la coupe

Retirer successivement les sommets de degré au plus deux
dans la coupe \(M,L\) coûte au plus deux arêtes par sommet.
Lorsque le cœur est vide, la coupe a donc au plus \(2(|M|+|L|)\)
arêtes.

Un graphe connexe d'ordre \(a\ge7\) sans chemin de six
arêtes a au plus \(2a-2\) arêtes. En ajoutant un sommet
universel, on obtient un graphe 2-connexe sans cycle de
longueur au moins huit. Kopylov, avec les paramètres deux
et trois et le seuil huit, donne les plafonds
\(2a+5\) et \(3a-2\) avant retrait des \(a\) arêtes ajoutées.
La seconde borne est au moins la première pour \(a\ge7\).
En particulier, avec douze multiples et au moins 27 arêtes
internes, le graphe des multiples est réparti en deux
composantes d'ordre six, chacune avec au plus trois défauts.
Avec treize multiples et trente arêtes internes, on a
deux \(K_6\) et un sommet isolé. Dans les deux cas, une
composante d'ordre au moins sept est exclue en combinant
sa borne connexe avec le plafond exact du reste.
Pour des composantes d'ordre au plus six, la convexité
de \(\binom{a}{2}\) donne les deux profils annoncés.

Un sommet de \(L\) ne peut avoir deux voisins \(a,b\) dans une
composante de six sommets avec au plus trois défauts.
Sur les quatre autres sommets, si au plus deux arêtes
manquent, un couplage parfait existe. Chacune des deux
arêtes de ce couplage peut se rattacher à un terminal
différent. Une paire injoignable depuis un terminal coûte
deux défauts, et deux paires injoignables en coûteraient
quatre. On obtient deux segments de deux arêtes, que le
sommet de \(L\) joint par \(a,b\) pour faire six arêtes.
Si les trois défauts sont tous dans les quatre autres
sommets, les terminaux y sont complets. Un chemin de deux
arêtes parmi les quatre et le sommet restant donnent
cette fois des segments de trois et une arêtes.
D'où des plafonds de coupe \(2|L|\) ou \(3|L|\) pour les
deux profils saturés.

Si \(|L|=2\) et que la coupe a au moins \(2|M|-1\)
arêtes, au moins \(|M|-1\) multiples voient les deux
sommets de \(L\). Pour \(|M|\ge6\), dès \(2|M|-2\)
arêtes dans \(M\), ces multiples communs contiennent
deux arêtes disjointes. En effet supprimer au plus un
multiple laisse plus de \(|M|-2\) arêtes sur
\(|M|-1\) sommets, ce qui dépasse étoiles et triangles.
On joint ces deux arêtes par les deux sommets de \(L\)
et un cinquième multiple commun, obtenant six arêtes.

## Couplage avec un cœur non vide

Chaque composante du cœur est un \(K_{3,t}\) avec trois
multiples et \(t\ge3\) autres sommets. Fixons les trois
multiples \(A\) d'une composante. Si \(u\) hors de \(A\)
a un voisin dans \(A\), il n'a aucun voisin dans
\(M-A\). Un tel chemin interne de deux arêtes
prolongerait un chemin alterné de quatre arêtes dans
la composante, en utilisant trois multiples du cœur.
De plus deux multiples externes ne peuvent choisir
des voisins distincts dans \(A\), car ils prolongeraient
un chemin alterné de quatre arêtes entre ces deux voisins.
Ainsi, pour \(s\) multiples externes qui voient \(A\),
ils sont indépendants dans \(M-A\) et apportent au
plus \(s\) arêtes vers \(A\) si \(s\ge2\), au plus
trois si \(s=1\), et aucune si \(s=0\).
On applique le budget exact sans chemin de six arêtes
aux \(|M|-3-s\) autres multiples.

Lorsque le cœur ne contient qu'une composante, on
peut aussi lier ce dernier budget à l'épluchage de la
coupe. Tout multiple qui termine un chemin de quatre
arêtes dans les \(|M|-3-s\) sommets ne voit aucun des
sommets de \(L\) du cœur. Une attache à un de ces
sommets puis à un multiple du cœur donnerait six arêtes.
Dès que le plafond exact sans chemin de quatre arêtes
est dépassé, les deux extrémités d'un tel chemin
ont ainsi un degré de coupe au plus \(|L|-t\).
On peut imputer leur coût à leur degré réel si celui-ci
est inférieur à deux.

Si le budget restant force une composante d'ordre six
d'au moins quatorze arêtes, chacun de ses sommets
termine un chemin de quatre arêtes dans cette composante.
Le critère utilise la borne connexe ci-dessus pour les
composantes d'ordre au moins sept, le plafond des
composantes jusqu'à cinq et la borne sur le reste
après une composante d'ordre six. Cette composante ne
voit pas les \(t\) sommets de \(L\) du cœur, et tout
autre sommet de \(L\) n'y a qu'un voisin au plus, par
le même argument à deux attaches. On facture donc
les six sommets à au plus \(|L|-t\) arêtes au total
dans le budget de l'épluchage.

## Bilan

Le [contrôle exact des effectifs](verifier-c13-clique6-coeur.py)
couple ces budgets avant de comparer avec les arêtes
exigées pour le bloc principal. À l'ordre 43 on obtient
370 arêtes contre 371 requises. Les ordres 38 à 43
sont exclus. Aux ordres 44 à 49, les seules longueurs
encore compatibles pour une plus courte oreille longue
sont comprises entre onze et quinze.
