# Exclure le bloc couvrant de maille 9

On suppose que la couleur la plus dense couvre les 49 sommets
par un bloc bleu de maille impaire neuf, sans \(C_{13}\). On
garde \(e(B)\ge392\) et \(\alpha(B)\le20\).
Retirons un plus court cycle impair \(Z\) d’ordre neuf et
notons \(L=B-Z\). Chaque sommet de \(L\) a au plus deux
attaches bleues à \(Z\). Ainsi \(e(L)\ge303\).

Deux sommets attachés à \(Z\) se raccordent dès qu’ils
admettent dans \(L\) un chemin de la longueur impaire
prescrite par leurs ancres. Si les ancres sont identiques,
il faut onze arêtes. Sinon, on prend l’arc pair du cycle
entre les ancres, de longueur 2, 4, 6 ou 8, et il faut
respectivement 9, 7, 5 ou 3 arêtes. Dans chaque cas le
chemin, les attaches et l’arc donnent \(C_{13}\).

## Le reste non biparti

Si \(L\) est non biparti et si son plus court cycle impair
a longueur \(g\ge11\), la borne de coupe de ce cycle et
Mantel donnent \(e(L)\le80-11+\lfloor29^2/4\rfloor=279\).
Il doit donc contenir un deuxième plus court cycle impair
\(Z'\) d’ordre neuf. Le graphe \(L'=L-Z'\), d’ordre 31,
a au moins \(303-9-62=232\) arêtes. Il est biparti, car
une maille impaire d’au moins neuf donnerait autrement
\(e(L')\le62-9+\lfloor22^2/4\rfloor=174\).
Ses côtés ont chacun au moins 13 et au plus 18 sommets.
La coupe manque au plus huit arêtes, donc tout sommet y
a degré au moins cinq.

Entre deux sommets opposés, il existe un chemin de trois
arêtes, car les ensembles de voisins privés des extrémités
ont taille au moins quatre et \(4^2>8\).
Pour cinq arêtes, choisissons un premier et un dernier
voisin distincts des extrémités, et relions-les par un
chemin de trois arêtes dans le graphe privé des extrémités
initiales. Les deux ensembles disponibles pour le milieu
de ce chemin ont au moins trois sommets et \(3^2>8\).

Fixons l’un des cycles \(Z,Z'\). Deux sommets attachés de
côtés opposés ne peuvent être adjacents. En effet, leurs
ancres seraient distinctes faute de triangle. Le détour
de trois arêtes impose un arc pair de longueur au moins
six, et les longueurs 5 et 3 dans \(L'\) complètent les
arcs pairs de longueur 6 et 8. Si \(r,s\) sont les
nombres de sommets attachés des deux côtés, alors
\(rs\le8\). Lorsque les deux sont non nuls, \(r+s\le9\).
Sinon \(r+s\le18\). Chaque coupe du reste vers l’un
des deux cycles a donc au plus 36 arêtes. La coupe
entre les cycles en a au plus 18, d’où
\(e(B)\le240+18+18+2\cdot36=348<392\).

## Le reste biparti

Les côtés \(A,B'\) du reste ont chacun 20 sommets puisque
\(\alpha(B)\le20\). Notons \(D=400-e(L)\) et \(t\) le
nombre de sommets du reste qui ont deux attaches à \(Z\).
Le budget donne \(D\le57+t\). Les doubles attaches se
répartissent par classes centrales sur le cycle. D’après
le [raccord des classes](IMPAIRS-BORDS-RESTE-COURT-ET-ATTACHES.md#deux-attaches-au-plus-court-cycle-impair-de-c_13),
leurs arêtes ne joignent que des classes voisines.
Entre deux classes voisines, un chemin de trois arêtes
entre doubles attaches remplacerait l’arête entre les
deux ancres centrales par un détour de cinq arêtes,
produisant \(C_{13}\). Le biparti entre ces classes est
donc une union d’étoiles et de sommets isolés. La somme
de leurs arêtes est au plus \(2t\). Pour \(t\ge21\),
les deux côtés portent ensemble au moins \(20(t-20)\)
paires de doubles attaches, dont au plus \(D\) non-arêtes.
On a donc \(20(t-20)-D\le2t\), puis \(t\le26\) et
\(D\le83\). Les mêmes plafonds valent immédiatement
pour \(t\le20\).

Deux sommets \(x\in A,y\in B'\) de degré au moins dix
disposent des cinq longueurs impaires requises. Choisissons
un voisin \(a_*\ne x\) de \(y\) ayant degré au moins douze.
Sinon les au moins \(d(y)-1\) voisins candidats de degré
au plus onze imposeraient au moins \(9(d(y)-1)\) défauts
dans leurs lignes. Ceux-ci sont disjoints des \(20-d(y)\)
défauts de la colonne de \(y\), ce qui donnerait au moins
\(8d(y)+11\ge91\) défauts. Choisissons jusqu’à quatre
autres sommets de \(A\), distincts de \(x,a_*\), de
degré au moins quatorze. Il y en a au moins neuf dans
\(A\), car douze de degré inférieur à quatorze
coûteraient 84 défauts. On place ces sommets entre
\(x\) et \(a_*\) et on raccorde chaque paire successive
par un voisin commun distinct, autre que \(y\).
Pour la seule paire \(x,a_*\) il reste au moins un choix.
Avec des sommets intermédiaires, il reste au moins trois
choix pour la première paire et au moins cinq pour
chacune des autres. En ajoutant l’arête \(a_*y\),
on obtient les longueurs 3, 5, 7, 9 et 11 selon le
nombre de sommets intermédiaires.

Il s’ensuit qu’un côté, disons \(A\), ne contient aucun
témoin attaché de degré au moins dix. Il possède au
moins cinq témoins attachés. En effet, s’il en avait
entre un et quatre, il y aurait au moins seize sommets
sans attache. On les réunirait à un témoin attaché et
à un stable de quatre sommets de \(Z\) évitant ses
attaches. Si aucun n’est attaché, on peut ajouter
un stable de quatre à tout \(A\).

Soit \(u\) le nombre de témoins attachés dans \(A\).
Ils imposent au moins \(11u\) défauts distincts et la
coupe vers \(Z\) a au plus \(2u+40\) arêtes.
Comme \(e(B)\ge392\), on a \(D\le2u+57\), donc
\(u\in\{5,6\}\). Il reste au plus \(57-9u\) défauts
dans les lignes non attachées de \(A\). Le côté \(B'\)
contient au moins \(\lceil(9u-17)/2\rceil\) témoins
attachés, plus que \(57-9u\). On peut donc choisir un
témoin \(y\) de \(B'\) adjacent à tous les sommets non
attachés de \(A\). Au moins un témoin attaché \(x\)
de \(A\) a degré au moins sept, car sinon
\(D\ge14u>2u+57\) pour \(u=5,6\).
Parmi les \(20-u\) sommets non attachés de \(A\),
au moins douze ont degré au moins quinze,
par le plafond \(57-9u\) de leurs défauts.
On choisit parmi eux \(a_*\) et jusqu’à quatre autres
sommets. Le raccord précédent marche encore. La
première paire, avec \(x\), a au moins deux voisins
communs dont au moins un hors de \(y\). Toutes les
autres paires en ont au moins dix avant exclusion de
\(y\). Les chemins prescrits contredisent l’existence
des deux ancres de \(x,y\).

La maille neuf est donc exclue à l’ordre 49. Les
mailles 3, 5 et 7 restent ouvertes.
