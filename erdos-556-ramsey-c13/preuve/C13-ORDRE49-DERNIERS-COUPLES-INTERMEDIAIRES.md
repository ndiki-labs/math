# Fermer les 94 coupes intermédiaires entre deux pentagones

On reprend les [fenêtres pondérées](C13-ORDRE49-COUPES-INTERMEDIAIRES.md)
à l’ordre 49. Le reste biparti \(R=A\sqcup B\) a des parts de
tailles 19 et 20. Notons \(D\) ses défauts et \(c\) la taille de
la coupe entre les deux pentagones \(P,Q\). Il reste 94 couples
\((D,c)\) avec \(2\le c\le8\).

## Voisins utilisables pour \(D\le102\)

Un sommet utilisable a degré au moins 12 dans \(A\), ou au moins
11 dans \(B\). Les auxiliaires de degré au moins 13 sont au
moins six dans chaque part. Deux utilisables d’une part ont au
moins trois voisins communs. Un utilisable et un auxiliaire en
ont au moins quatre, et deux auxiliaires au moins six.

Un sommet de degré \(d\) dans une part de taille \(a\), devant
une part de taille \(b\), a au moins \(r\) voisins de degré
au moins \(\ell\) dès que \(d\ge r\) et
\[
 D<b-d+(d-r+1)(a-\ell+1).
\]
En effet, la ligne de ce sommet et les colonnes de ses voisins
de degré inférieur à \(\ell\) comptent des défauts disjoints.
Un sommet de \(A\) utilisable a en particulier un voisin
utilisable dans \(B\). On appelle bon un sommet ayant au moins
deux voisins utilisables et simple un sommet en ayant un seul.

Deux bons sommets de la même part disposent de chemins de 8
et 10 arêtes. On choisit un voisin utilisable distinct pour
chacun, puis on relie ces deux voisins par six ou huit arêtes
avec deux ou trois auxiliaires du même côté qu’eux. On évite
les extrémités initiales. Les deux intervalles d’extrémité ont
au moins deux choix chacun, les autres au moins quatre. On
choisit d’abord les deux voisins communs d’extrémité. Le même
argument fonctionne entre un bon et un simple de la même part,
car le bon peut éviter l’unique voisin utilisable du simple.

Soient \(x\in A\) et \(y\in B\) deux bons sommets. Si \(y\) est
utilisable, on prend un voisin utilisable de \(x\) distinct de
\(y\). On le relie à \(y\) par un chemin pair de 4 à 10 arêtes
en évitant \(x\). Les auxiliaires fournissent jusqu’à cinq
intervalles, avec au moins cinq choix pour chacun des
intervalles internes après exclusion de \(x\). Si \(y\) n’est
pas utilisable, on choisit un voisin utilisable \(v\ne x\) de
\(y\) dans \(A\). Le sommet \(v\) voit un utilisable \(b'\)
dans \(B\). On prend un voisin utilisable \(u\ne b'\) de \(x\).
Les chemins pairs de 2 à 8 arêtes de \(u\) à \(b'\), évitant
\(x,v,y\), se prolongent par les trois arêtes \(xu,b'v,vy\).
On obtient dans les deux cas toutes les longueurs impaires de
5 à 11 entre \(x,y\).

## Budget des attaches sur les deux parts

Sur un même pentagone, deux bons sommets de la même part ne
peuvent utiliser des ancres distinctes. L’arc impair de une ou
trois arêtes, les deux attaches et un chemin de longueur 10 ou
8 ferment le cycle interdit. Deux bons de parts opposées ne
peuvent toucher ce pentagone, par l’arc pair de 0, 2 ou 4 et les
chemins de longueur 11, 9 ou 7.

Vers des pentagones différents, pour deux sommets de la même
part, une arête de la coupe permet de choisir deux arcs de
somme paire dans \(\{0,2,4\}\). On peut choisir une arête de
coupe avec au moins une de ses extrémités différente de son
ancre, puisque \(c\ge2\). La somme paire est alors 2 ou 4.
Il suffit d’un retour pair de 8 ou 6 arêtes. Les chemins de
6 s’obtiennent dans la même construction avec un auxiliaire
au lieu de deux. Pour des sommets de parts opposées, on choisit
une somme impaire dans \(\{1,3,5\}\) sur une telle arête.
Avec une seule extrémité différente, on prend son arc impair
et un arc vide. Avec deux extrémités différentes, on prend
l’arc impair de l’une et l’arc pair de l’autre, en choisissant
la meilleure des deux orientations. Le retour mesure 9, 7 ou
5 arêtes. Le cas pair s’applique aussi entre un bon et un
simple de sa part.

Les bons qui s’attachent appartiennent donc à une seule part.
S’ils sont plusieurs, ils utilisent une seule ancre d’un seul
pentagone. Tout simple qui s’attache dans la même part doit
utiliser cette même ancre. Si un seul bon s’attache et touche
les deux pentagones, les simples de sa part ne s’attachent pas.
Si ce bon touche un seul pentagone par deux arêtes, les simples
ne peuvent utiliser ni une autre ancre ni l’autre pentagone.
Le budget du bon côté est donc au plus le maximum de quatre
et du nombre de sommets ayant au moins un voisin utilisable,
auxquels s’ajoutent quatre attaches par sommet sans aucun
voisin utilisable. Sur l’autre côté, seuls les sommets ayant
au plus un voisin utilisable contribuent. Chacun peut donner
au plus quatre attaches.

Le coût des défauts des sommets sans voisin utilisable est
compté séparément de celui des sommets qui en ont exactement
un. En outre au plus \(19-11=8\) sommets de \(A\), et au plus
\(20-12=8\) de \(B\), peuvent avoir zéro voisin utilisable, car
un utilisable de la part opposée les évite tous. Le contrôle
couple les deux coûts de part par part, en retranchant au plus
le rectangle des deux ensembles non bons. Cela exclut 93
couples intermédiaires.

## Le dernier couple \(D=122,c=2\)

Le reste a un chemin sur 27 sommets. On associe à chacune des
27 positions deux étiquettes, une par pentagone. Une étiquette
indique qu’il y a deux attaches vers son pentagone. Les seules
incompatibilités utilisées sont celles déjà prouvées pour
les [distances des fenêtres](C13-ORDRE49-QUATRE-POSITIONS.md).
Deux étiquettes du même pentagone sont incompatibles aux
distances 8 et 9. Deux étiquettes de pentagones distincts le
sont aux distances 4, 6 et 7.

Le [certificat](certificat-c13-fenetre-27-coupe2.json) porte
sur ce seul graphe auxiliaire fixe de 54 étiquettes. À un
embranchement, si l’étiquette est retenue, ses incompatibles
sont supprimées et l’allocation diminue d’une unité. Si elle
est écartée, seule cette étiquette est supprimée. À une feuille,
une partition en cliques d’incompatibilité borne l’allocation
résiduelle. L’arbre de 21 nœuds prouve qu’au plus 19 étiquettes
sont retenues. Le chemin contribue donc au plus \(54+19\)
attaches et les 12 sommets hors du chemin au plus 48. Le bloc
a au plus \(380-122+10+2+121=391\) arêtes.

Le [contrôle entier](verifier-c13-49-derniers-couples-intermediaires.py)
ferme les 94 couples résiduels. Six profils sont fermés pour
toutes les tailles de coupe. Il reste 44 profils à deux
pentagones, uniquement pour \(c\in\{0,1,9,10\}\), ainsi que
les 91 profils à trois pentagones.
