# Deux pentagones à l’ordre 48

On reprend les [106 lignes de budget](C13-ORDRE48-COUPLAGE.md)
où le bloc, avec au moins 391 arêtes, se décompose en
deux pentagones \(P,Q\) et un reste biparti \(R\) à
38 sommets. Les parts de \(R\) ont tailles \(18+20\)
ou \(19+19\). Écrivons \(D\) pour les défauts du
reste. On traite ici \(D\le30\), par des chemins de
longueurs prescrites et la 2-connexité du bloc.

## Chemins dans le reste et dans son induit nettoyé

Un auxiliaire manque au plus trois voisins dans
la part opposée. Un voisin est utilisable pour
amorcer un chemin si son degré dans le biparti
est au moins neuf. Supposons d’abord que tous les
sommets du reste ont degré au moins trois.

Tout sommet \(x\) a au moins deux voisins
utilisables. En effet, vers une part de taille
\(b\) depuis une part de taille \(a\), il y a
au plus trois sommets de degré au plus huit.
Si le degré de \(x\) vaut trois, deux de ces voisins
et la ligne de \(x\) coûteraient au moins
\(b-3+2(a-8)>D\) défauts. Au degré quatre, trois
tels voisins coûteraient \(b-4+3(a-8)>D\).
Les défauts des colonnes des voisins ne recoupent
pas la ligne de défauts de \(x\).

Un voisin utilisable de degré \(t\) dans la part
de taille \(b\) voit au moins
\[
t-\left\lfloor\frac{D-(a-t)}4\right\rfloor
\]
auxiliaires dans celle de taille \(a\). Il manque
\(a-t\) arêtes dans sa colonne. Chaque non-auxiliaire
adjacent coûte quatre autres défauts. Le contrôle
vérifie que ce nombre d’auxiliaires est au moins
quatre, même lorsque les défauts se concentrent
sur quelques sommets.

Dans chaque part, même après avoir réservé jusqu’à
deux sommets, deux auxiliaires de la part opposée
ont au moins quatre voisins auxiliaires communs.
En effet, s’il y a \(h\) non-auxiliaires dans la
part de taille \(a\), le nombre de défauts vers les
auxiliaires est au plus \(D-4h\). Deux auxiliaires
de l’autre côté manquent ensemble au plus
\(\min(6,D-4h)\) voisins auxiliaires. Il reste
\(a-h-2-\min(6,D-4h)\ge4\) choix, et un
auxiliaire seul voit au moins quatre auxiliaires.

Pour deux extrémités dans la même part, on choisit
deux voisins utilisables distincts. Chacun voit
au moins deux auxiliaires après réservation des
extrémités, donc on choisit deux auxiliaires
distincts de la première part. On les relie par
deux, quatre ou six arêtes entre auxiliaires, en
évitant les deux voisins utilisables déjà choisis.
La construction donne les longueurs six, huit et
dix entre les extrémités.

Pour deux extrémités dans des parts opposées, on
choisit à chacune un voisin utilisable distinct
de l’autre extrémité. On réserve ces quatre sommets.
Les deux ensembles d’auxiliaires joignables depuis
les deux voisins utilisables ont chacun au moins
deux éléments. S’il n’y a aucune arête entre ces
ensembles, aucun n’a plus de trois éléments,
puisque chaque auxiliaire manque au plus trois
voisins. Si le premier a taille \(r\in\{2,3\}\)
et si le voisin utilisable correspondant a degré
\(t\), il est adjacent à au moins \(t-r-2\)
non-auxiliaires. Les défauts de sa colonne, ceux
de ces non-auxiliaires et ceux de la coupe vide
sont distincts. Ils donnent
\[
D\ge a-t+4(t-r-2)+2r>30
\]
dans le reste initial. Le même calcul, comparé
au budget résiduel, s’applique après un retrait.
Il existe donc une arête entre les deux ensembles.
Elle donne le chemin de cinq arêtes. Pour les
longueurs sept, neuf ou onze, on la remplace
par un chemin auxiliaire de trois, cinq ou
sept arêtes. On peut choisir jusqu’à trois
auxiliaires intermédiaires dans la première
part, le dernier étant voisin de l’auxiliaire
terminal. Chaque paire successive dans la
première part partage au moins quatre voisins
auxiliaires disponibles. Après avoir écarté
l’auxiliaire terminal, trois choix suffisent.

S’il existe un sommet \(x\) de degré au plus deux,
il est unique. Deux tels sommets coûteraient
au moins \(\min(2(a-2),2(b-2),a+b-5)\ge32\)
défauts. On retire \(x\). Le biparti \(R'\)
garde deux parts de taille au moins 17 et manque
au plus 14 arêtes. Tous ses sommets ont degré
au moins trois et les mêmes calculs s’appliquent.
Pour deux extrémités de la même part, on obtient
aussi les longueurs deux et quatre dans \(R'\).
Pour quatre, deux voisins distincts des extrémités
partagent au moins \(17-14=3\) voisins, dont
l’un évite les deux extrémités. Pour deux on
utilise directement un voisin commun.

## Raccorder les attaches aux deux pentagones

Deux sommets du biparti disposant des chemins
ci-dessus ne peuvent toucher le même pentagone
sur des ancres différentes. Du même côté, les
longueurs huit et dix se complètent par un arc
impair du pentagone et les deux attaches. De
parts opposées, les longueurs sept, neuf et onze
se complètent par un arc pair, y compris l’arc
vide quand l’ancre est commune. Chaque pentagone
reçoit donc les attaches d’une seule part, toutes
vers la même ancre s’il y a au moins deux sommets
d’attache. Sinon il ne reçoit qu’au plus deux
arêtes.

Dès qu’il y a une arête entre pentagones, deux
sommets distincts d’une même part ne peuvent
toucher deux pentagones différents. De leurs
ancres aux extrémités de cette arête, on choisit
des arcs de somme paire au plus quatre. On prend
les arcs pairs s’ils somment au plus quatre.
Pour une somme six ou huit, les deux arcs impairs
somment au plus quatre. Les deux attaches et
l’arête entre pentagones complètent ainsi l’un des
chemins pairs de six, huit ou dix arêtes.

Entre parts opposées, le [retour de l’ordre 47](C13-ORDRE47-COUPLAGE.md#les-deux-pentagones-restants)
fonctionne dès que l’une des deux ancres diffère
de son extrémité de l’arête entre pentagones. Il
fonctionne donc toujours s’il y a deux arêtes ou
plus entre eux, car l’une possède une extrémité
différente. Dans ce cas les attaches vers les deux
pentagones viennent d’un seul sommet du biparti
ou touchent un seul pentagone. Leur total est au
plus \(\max(a,b,4)\).

Si personne n’a été retiré, l’absence de coupe
entre \(P,Q\) force une articulation. Avec au moins
deux arêtes entre eux, il y a une articulation
quand un seul pentagone touche le reste. Quand
ils y touchent tous deux depuis un unique sommet,
le bloc a au plus 385 arêtes. Avec une seule
arête entre pentagones, la 2-connexité impose à
chacun une attache hors de l’extrémité de cette
arête. On peut les choisir depuis deux sommets
distincts du reste. Sinon la règle des ancres
communes exclut toute autre attache et ramène au
cas du sommet unique. On ferme par le retour
pair ou impair qui précède.

S’il a fallu retirer \(x\), le reste initial manque
au moins \(16\) arêtes et \(x\) donne au plus
quatre attaches aux pentagones. Une coupe d’au
moins deux arêtes entre \(P,Q\) plafonne le bloc
à 389 arêtes par le budget d’attaches. S’il y a
au plus une arête entre eux, chaque pentagone
reçoit au moins trois attaches depuis \(R'\).
Sinon le plafond est au plus 382 arêtes. Chacun
a donc une ancre unique pour ces attaches.

Sans arête entre pentagones, la 2-connexité
impose une autre ancre pour chacun, reliée à
\(x\). Avec une arête entre pentagones, le retour
pair interdit que les deux familles d’attaches de
\(R'\) soient du même côté. Le retour impair
impose que les deux ancres soient les extrémités
de l’arête entre pentagones. La 2-connexité
impose alors à nouveau une autre ancre reliée
à \(x\) sur chacun des deux pentagones.

Dans les deux cas, on prend le retour passant
par \(x\) et un arc non vide sur chaque
pentagone, depuis un sommet de \(R'\) attaché à
\(P\) jusqu’à un autre attaché à \(Q\). Sa
longueur est quatre plus la somme des arcs.
Si les deux sommets de \(R'\) sont du même côté,
un arc impair et un arc pair somment à trois,
cinq ou sept. Il reste un chemin de six,
quatre ou deux arêtes dans \(R'\). S’ils sont
de côtés opposés, les arcs impairs somment à
deux ou quatre, sauf si les deux longueurs
impaires valent trois. Dans ce dernier cas
les arcs pairs somment à quatre. On ferme
donc par un chemin de cinq ou sept arêtes
dans \(R'\). Chaque retour donne un \(C_{13}\).

Le [contrôle entier](verifier-c13-ordre48-deux-pentagones.py)
élimine 85 lignes de budget avec 9 à 30 défauts.
Il reste 21 lignes à deux pentagones, avec 114 à
132 défauts. Les onze autres suites impaires
restent à examiner à l’ordre 48.
