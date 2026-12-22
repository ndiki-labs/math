# Exclusion de K₇ par les oreilles et le cœur de leur coupe extérieure

On reprend l'[exclusion de K₈](C13-CLIQUE8-OREILLES-ET-ATTACHES-TRIPLES.md)
et le budget du bloc 2-connexe \(B\) d'ordre \(b=38,\ldots,49\)
sans \(C_{13}\). Fixons une clique \(K\) de taille sept.
Écrivons \(R=B-K\), \(r=|R|\). Les ancres d'un sommet de \(R\) sont
ses voisins dans \(K\). Deux sommets sont incompatibles s'ils peuvent
choisir deux ancres distinctes. Un chemin dans \(R\) de longueur
5 à 10 entre deux sommets incompatibles ferme un \(C_{13}\) avec deux
attaches et un chemin de longueur \(11-p\) dans \(K\).

## Sommets à six ancres

Chaque sommet de \(R\) a au plus six ancres par l'exclusion de \(K_8\).
Appelons hauts les sommets à six ancres, et multiples ceux qui en
ont au moins deux. Si au moins six sommets sont hauts, ils ont tous
les mêmes six ancres. Sinon on pourrait en ordonner six avec des
ensembles distincts aux extrémités. On demande une ancre à chaque
extrémité et une ancre commune à chaque intervalle entre sommets
consécutifs. Les cinq ensembles internes ont taille au moins cinq.
Un groupe de six demandes contient une demande d'extrémité de taille
six, et la réunion des sept contient les sept ancres. Hall donne
donc une chaîne alternée avec six sommets extérieurs et sept ancres,
que l'on ferme dans \(K\).

Dans ce cas de six ancres communes, les hauts sont stables et tout
autre sommet de \(R\) a au plus un voisin haut. Une arête entre
deux hauts donne un chemin extérieur à deux sommets, complété
par quatre hauts isolés. Deux hauts reliés par un troisième
sommet donnent un chemin extérieur à trois sommets, complété
par trois hauts isolés. Dans chacun des deux cas, on joint les
segments extérieurs successivement par des ancres communes
distinctes et on referme la chaîne par les ancres encore libres.
Le cycle utilise six sommets de \(R\) et sept de \(K\).

## Absence d'oreille longue

Supposons qu'il n'existe aucun chemin dans \(R\) d'au moins cinq
arêtes entre sommets incompatibles. Dans chaque bloc 2-connexe
\(D\) de \(R\), deux liaisons disjointes vers \(K\) donnent des
terminaux \(x,y\in D\) dont tous les chemins dans \(D\) ont au
plus quatre arêtes. En effet un chemin plus long, prolongé
par les liaisons jusqu'avant les ancres, serait interdit.

Choisissons un plus long chemin \(Q\) de \(x\) à \(y\).
Pour deux positions \(i<j\) de \(Q\), tout raccord extérieur
entre elles a longueur au plus \(j-i\). Soit \(F\) une composante de
\(D-Q\), d'ordre \(v\), et marquons ses \(q\) sommets qui ont au
moins deux voisins sur \(Q\). Chaque sommet a au plus trois
voisins sur \(Q\) parce qu'il ne peut en voir deux consécutifs.
S'il en a trois, ils occupent les positions 0, 2 et 4. Tout autre
voisinage sur \(Q\) dans la même composante permettrait alors
un raccord trop long, en choisissant parmi 0, 2, 4 une position
distincte à distance au plus deux de cet autre voisin. Ce
sommet serait un point d'articulation de \(D\) si \(v\ge2\).
Ainsi, pour \(v\ge2\), la coupe vers \(Q\) a au plus \(v+q\) arêtes.

Chaque bloc 2-connexe de \(F\) a deux liaisons disjointes vers \(Q\),
par Menger appliqué dans \(D\). Comme ces liaisons coûtent au
moins deux arêtes et que \(|E(Q)|\le4\), tous les chemins entre
leurs terminaux dans ce bloc ont au plus deux arêtes. Tous les
autres sommets sont adjacents aux deux terminaux et sont stables.
Le bloc a donc au plus \(2(|V|-1)\) arêtes, comme les ponts.
Il reste à imputer les sommets marqués à ce budget. Tout chemin
entre deux marqués de \(F\) a au plus deux arêtes, par prolongement
vers des positions distinctes de \(Q\). Fixons un sommet marqué
\(w\) si \(q>0\). Si un bloc d'ordre au moins trois contient \(w\)
et un autre marqué, tous les marqués sont dans ce bloc. Un
marqué au-delà d'un autre sommet d'articulation se rejoint
depuis \(w\) en trois arêtes ou plus. Un marqué dans une autre
branche issue de \(w\) se rejoint depuis le second marqué par
un chemin d'au moins trois arêtes. Dans un bloc d'ordre au moins
quatre de la forme décrite, au plus deux sommets peuvent être
marqués, car si trois le sont et que deux sont les terminaux,
un terminal et le troisième sont reliés par un chemin de trois
arêtes. Si l'un des terminaux manque parmi les marqués, un
terminal marqué et un autre marqué, ou deux marqués hors des
terminaux avec un troisième sommet hors des terminaux, donnent
aussi un chemin d'au moins trois arêtes. Dans un triangle,
un troisième marqué coûte une arête de moins que \(2(|V|-1)\).
Si aucun tel bloc ne contient \(w\) et un second marqué, chaque
marqué différent de \(w\) est atteint, dans l'arbre des blocs,
par un bloc réduit à un pont. Un bloc 2-connexe rencontré
depuis un autre sommet que \(w\) permettrait un chemin d'au
moins trois arêtes depuis \(w\). Ces ponts sont distincts et
chacun coûte une arête de moins que \(2(|V|-1)\). On obtient
ainsi \(e(F)\le 2(v-1)-\max(0,q-2)\).

La coupe et les arêtes internes de \(F\) coûtent ensemble au plus
\(3v\), y compris pour \(v=1\). Comme \(Q\) a au plus cinq sommets,
\(\binom{|Q|}{2}\le3(|Q|-1)\), d'où \(e(D)\le3(|D|-1)\).
La somme sur les blocs donne \(e(R)\le3(r-1)\). Avec au plus
cinq hauts, la coupe de \(K\) vaut au plus \(5r+5\). Avec \(g\ge6\)
hauts, elle vaut au plus \(5r+g\), et on a en plus
\(e(R)\le r-g+f(r-g)\), où \(f\) est le plafond extrémal
pour les graphes sans \(C_{13}\) utilisé au contrôle précédent.

## Plus courte oreille longue

Choisissons le plus court chemin \(P\) d'au moins cinq arêtes
entre des extrémités incompatibles. Sa longueur \(p\) est au
moins onze. Une corde relie une position gauche \(a\) et une
position droite \(p-c\) avec \(a+c\le3\). Parmi les dix cordes
possibles, deux au moins manquent. En effet chacun des trois
chemins suivants, qui utilisent trois cordes et deux arêtes
consécutives de \(P\), est interdit.
\[
\begin{aligned}
  &0,\ p-2,\ p-1,\ 1,\ 2,\ p\\
  &0,\ p-3,\ p-2,\ 1,\ 2,\ p\\
  &0,\ 1,\ p-1,\ 2,\ 3,\ p .
\end{aligned}
\]
Aucune corde ne figure dans les trois listes.

Notons \(j\) le nombre d'extrémités multiples de \(P\).
Aucun sommet intérieur n'est multiple. Avec deux extrémités
multiples, seules ces deux extrémités sont attachées à \(K\).
Avec une seule, les attaches sont confinées aux quatre premières
positions intérieures de ce côté et aux deux extrémités.
Avec deux extrémités simples, les positions intérieures attachées
sont dans \(1,\ldots,4\) et \(p-4,\ldots,p-1\).
Sur chaque côté elles partagent l'unique ancre de l'extrémité
opposée. Si les deux groupes existent, toute distance entre eux
vaut au plus quatre, par incompatibilité. Leur somme de tailles
est au plus \(14-p\le3\). Ainsi il y a au plus six premières
attaches sur \(P\) lorsque \(j<2\).

## Trois ou quatre voisins sur l'oreille

Tout sommet extérieur à \(P\) évite deux voisins à distance
\(3,\ldots,p-3\) sur \(P\), puisque le raccourci garderait au moins
cinq arêtes. Un groupe de trois voisins est donc soit consécutif,
soit partagé entre les deux extrémités. Un groupe de quatre
ne peut avoir que les formes \(\{0,1,2,p\}\), \(\{0,1,p-1,p\}\)
et \(\{0,p-2,p-1,p\}\). Pour le voir, si l'étendue dépasse
deux, elle vaut au moins \(p-2\) et tous les voisins sont à
distance au plus deux de l'une des deux positions extrêmes.
Deux groupes éloignés ont un écart d'au moins \(p-2\).
Chaque forme de quatre est unique et la forme centrale
est incompatible avec les deux autres. Pour les deux formes
de gauche et centrale, les chemins interdits se vérifient avec
\(0,z,1,2,z',p\) ou \(0,z,1,z',p-1,p\), selon les formes.
La réflexion traite les formes de droite. Il y a donc au plus
deux sommets à quatre voisins. Pour les sommets non attachés,
le quatrième voisin coûte aussi une unité.

Un sommet ayant une ancre et incompatible avec l'extrémité 0
ne voit que \(\{0,1,2,3,p-1,p\}\). Un triplet mixte avec deux
positions à gauche vaut \((0,1,p-1),(0,1,p),(0,2,p)\) ou
\((1,2,p)\). On en compte au plus deux pour chacune des deux
valeurs de la deuxième position. En effet, le cas \((0,1,p-1)\)
est unique et incompatible avec \((0,1,p)\), par
\(0,z,1,z',p-1,p\). Le cas \((1,2,p)\) est unique et
incompatible avec \((0,2,p)\), par \(0,1,z,2,z',p\).
Trois sommets \(z,z',z''\) sur le même triplet \((0,i,p)\)
permettent un chemin \(0,z,i,z',p,z''\) ou
\(p,z,0,z',i,z''\) selon l'extrémité incompatible avec \(z''\).
Les formes mixtes de droite sont symétriques. Si 0 est multiple,
les formes de droite sont limitées à \((0,p-1,p),(1,p-1,p)\)
et donnent au plus deux sommets. Quand les deux extrémités sont
multiples, cette restriction vaut aussi à gauche.

Soit \(Z\) l'ensemble des sommets attachés ayant trois voisins
consécutifs sur \(P\). Ceux du côté gauche voient 1 et 2 et
partagent l'unique ancre de \(p\). Leur présence exclut les
triplets mixtes gauches dont la deuxième position est 2,
par \(0,1,z,2,z',p\). À droite on obtient le même gain.
Il y a donc au plus \(8-2j-2[|Z|>0]\) sommets attachés
présentant un triplet mixte, en plus des \(|Z|\) sommets
de \(Z\). Lorsque 0 est la seule extrémité multiple et que
le groupe de gauche contient au moins deux sommets, la forme
quadruple gauche est interdite, même sans attache, par
\(0,1,z,2,z',p\), avec un sommet de ce groupe distinct du
sommet quadruple. Il reste au plus une forme quadruple puisque
la forme centrale et la forme droite sont incompatibles.
Lorsque \(Z\) est vide et que deux formes quadruples existent,
la forme gauche interdit les triplets mixtes gauches de deuxième
position 2, par le même chemin. Cette économie de deux triplets
compense le deuxième sommet quadruple.
Les deux groupes de \(Z\) sont anticomplets,
car \(0,1,2,z,z',p-1,p\) serait interdit. Un groupe d'au
moins deux sommets est anticomplet aux multiples hors de
\(P\), car si \(u\) est multiple et adjacent à \(z\) dans
ce groupe, \(u,z,2,z',1,0\) est interdit. Le même chemin
montre qu'un groupe d'au moins trois sommets est stable.
Ainsi \(Z\) induit au plus \(\min(2,\lfloor|Z|/2\rfloor)\)
arêtes. Seuls les groupes singletons peuvent contribuer à
sa coupe vers les multiples.

## Arêtes du reste extérieur

Hors de \(P\), soient \(u\) le nombre de sommets, \(h\) le nombre
de multiples, \(l=u-h\), \(z=|Z|\), et \(l'\) le nombre de
sommets de \(l\) après retrait de \(Z\) sauf ses éventuels
groupes singletons. Appelons actifs les \(l'\) sommets ainsi
conservés. Les multiples évitent un chemin de cinq arêtes,
d'où au plus \(2h\) arêtes internes par Erdős–Gallai.
La coupe entre multiples et actifs évite les chemins de six
arêtes à extrémités multiples, donc tout chemin de sept arêtes.
Elle a au plus \(3(h+l')\) arêtes. Elle a aussi au plus
\(2h+3l'\) arêtes. Sinon, retirer les multiples de degré au plus
deux et les actifs de degré au plus trois laisserait un
sous-graphe de degrés au moins trois et quatre respectivement.
On y construit gloutonnement un chemin de six arêtes en partant
d'un multiple.

Pour coupler les deux degrés, retirons maintenant les sommets
de degré au plus deux des deux côtés de cette coupe. Chaque
composante du cœur est \(K_{3,t}\), avec trois multiples et
\(t\ge3\) actifs. Pour le voir, prenons un chemin
\(a,x,b,y,c\) avec trois multiples \(a,b,c\). Un troisième voisin
\(z\) de \(c\), distinct de \(x,y\), doit avoir pour voisins
exactement \(a,b,c\), sans quoi on allonge le chemin à six arêtes.
Les deux rotations \(c,y,b,z,a,x\) et \(a,x,b,z,c,y\)
imposent la même chose à \(x,y\). On impose à tout autre voisin de
\(a,b,c\) le même triplet en utilisant deux des trois actifs
désormais complets.

Aucune arête ne relie les trois multiples d'une composante à
un multiple extérieur à cette composante. Une telle arête
prolonge un chemin alterné de quatre arêtes en un chemin interdit
de cinq arêtes. De plus, les actifs du cœur sont stables
dans l'union des composantes. Dans une composante, une arête
\(x_1x_2\) entre actifs donne \(a,x_1,x_2,b,x_3,c\).
Entre composantes elle donne \(a,y,b,x_1,x_2,c\), avec \(y\)
dans la composante de \(x_1\) et \(c\) dans celle de \(x_2\).
Pour un cœur à \(t\) composantes et \(l_c\) actifs, le budget
cumulé des arêtes de multiples et de leur coupe est donc
\(4h+2l'+l_c-9t\). Les arêtes entre les \(l\) autres sommets
ont alors le plafond
\(\min(f(l), f(l-l_c)+l_c(l-l_c))\).

Enfin, si le reste extérieur est non biparti, le théorème de
Brandt et la borne de circonférence d'Erdős–Gallai y donnent
\(\max(\lfloor(u-1)^2/4\rfloor+1,6(u-1))\).
S'il est biparti de côtés \(a,b\) et \(D\) défauts, on compte
sur le premier côté au plus \(s=\lfloor D/(\lfloor(b-3)/2\rfloor+1)\rfloor\)
sommets ayant plus de \(\lfloor(b-3)/2\rfloor\) défauts.
Lorsque \(a\ge s+4\), au plus \(t=\lfloor D/(a-s-3)\rfloor\)
sommets du second côté ont moins de \(s+4\) voisins. Deux
multiples du premier côté de degré au moins \(t+2\) trouvent
chacun un voisin distinct de degré au moins \(s+4\) sur le second.
On relie ces voisins par deux autres sommets du premier côté
hors des \(s\) mauvais et des deux extrémités, puis par un
voisin commun distinct des deux déjà utilisés sur le second
côté. Cela donne un chemin de six arêtes. Au plus un multiple
du premier côté a donc degré au moins \(t+2\). On applique la
borne sur les deux côtés, avec les défauts disjoints dus aux
arêtes manquantes dans \(Z\) et de \(Z\) vers les multiples.

## Contrôle

Le [vérificateur](verifier-c13-clique7.py) maximise les budgets sur
les effectifs, sans énumérer de graphes. Le cas haut utilise aussi
le fait que chaque sommet du chemin a au plus un voisin haut
hors du chemin, et que chaque sommet non haut du reste a au plus
un voisin haut. Pour \(b=49\), le plafond sans oreille longue
est 375 et celui avec oreille longue est 391, contre 392 arêtes
requises. Après cette exclusion, le nombre de clique reste
compris entre trois et six aux douze ordres.

[Brandt, A sufficient condition for all short cycles](https://doi.org/10.1016/S0166-218X(97)00032-2)
