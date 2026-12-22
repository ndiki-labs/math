# \(C_{13}\) · Exploiter un reste dense à chemins prescrits

On reprend les [profils du \(K_6\) aux ordres 48 et 49](C13-CLIQUE6-COEUR-SANS-ATTACHES.md).
L’oreille minimale \(P\) a longueur \(p\in\{11,12\}\) et
son reste \(Q\), hors du \(K_6\), a \(u\) sommets.
On estime ensemble \(e(Q)\) et les attaches vers \(P\)
et \(K_6\).

## Extraire une coupe bipartie du reste

On part du nombre d’arêtes de \(Q\). Pour un induit de
taille \(s\) avec plus de \(6(s-1)\) arêtes, sa
circonférence atteint treize. Si son degré minimal
atteint \(\lceil(s+2)/3\rceil\), il est biparti par
Brandt–Faudree–Goddard, puisque \(C_{13}\) manque.
Sinon on peut retirer un sommet en payant au plus
\(\lfloor(s+1)/3\rfloor\) arêtes. Si un plancher
intermédiaire dépasse \(\lfloor(s-1)^2/4\rfloor+1\)
et \(6(s-1)\), Brandt donne également un induit
biparti à cet ordre. [Brandt](https://doi.org/10.1016/S0166-218X(97)00032-2) · [Brandt–Faudree–Goddard](https://people.computing.clemson.edu/~goddard/papers/weakpanFinal.pdf#page=5)

Si la coupe bipartie obtenue a au plus \(D\) défauts,
on garde les sommets ayant au plus deux défauts sur
le côté opposé. Il y en a au moins
\(g=s-\lfloor2D/3\rfloor\) au total. Sur un côté
d’ordre \(a\), on en garde au moins
\(a-\lfloor D/3\rfloor\). Quand les deux côtés en
conservent chacun six, deux sommets gardés quelconques
se placent dans une coupe à six sommets par côté, avec
degré minimal au moins quatre. La bipanconnexité donne
les chemins de longueurs paires \(2,\ldots,10\) sur
un même côté et impaires \(3,\ldots,11\) entre côtés.
[Du–Faudree–Lehel–Yoshimoto](https://doi.org/10.1016/j.disc.2017.08.024)

## Débiter les deux coupes vers \(Q\)

Si le \(K_6\) n’a aucune attache aux sommets gardés,
le plafond des attaches du \(K_6\) vers \(Q\) perd
au moins \(g\) arêtes, une première attache par
sommet. Cela s’ajoute au crédit \(r\) sur la coupe
de l’oreille déjà donné par le nombre \(a+c\) de la
plus grande corde.

Sinon un sommet \(a\) du \(K_6\) voit un sommet gardé
\(z\). Aucun sommet gardé du côté opposé à \(z\)
ne peut toucher le \(K_6\). Une attache vers \(a\)
et un chemin de onze arêtes dans la coupe fermeraient
\(C_{13}\). Une attache vers un autre sommet du
\(K_6\) et un chemin de neuf arêtes dans la coupe
le fermeraient via un chemin de deux arêtes dans
le \(K_6\).

Fixons un sommet gardé \(v\ne z\). Si un bout de \(P\)
a une ancre autre que \(a\), les positions à distance
au plus cinq de ce bout ne voient pas \(v\).
En effet chaque position est reliée à \(a\) par deux
chemins, de longueurs \(i+2\) et \(i+3\), via ce bout
et sa seconde ancre. L'un se complète avec un
chemin entre \(v\) et \(z\) dans la coupe, de longueur
\(11-(i+2)\) ou \(11-(i+3)\) selon la parité. Les
deux attaches fermeraient alors un \(C_{13}\).
Pour \(p=12\), le même argument traite la position
centrale \(i=6\) avec les longueurs deux et trois.

Au moins un des deux bouts a une ancre autre que
\(a\), puisque les bouts sont incompatibles.
Si l’autre bout n’a que l’ancre \(a\), les positions
à distance \(i\le5\) de ce bout se relient à \(a\)
par \(i+1\) arêtes. Selon le côté de \(v\), une des
deux parités de \(i\) est interdite par le raccord
dans la coupe. Trois positions de l’autre parité
dans un intervalle de six positions auraient une
paire à distance quatre, ce que l’oreille minimale
interdit. Ainsi \(v\) a au plus deux voisins sur
\(P\), avec une économie d’au moins \(g-1\) arêtes
sur \(3u+9\).

Si \(b\) est un plancher du nombre de sommets gardés
sur chacun des côtés, la branche où \(a\) a un voisin
gardé donne un gain d’au moins \(b+\max(r,g-1)\)
sur les deux coupes. On compare cette branche au
gain \(g+r\) de l’absence d’attache. La seconde
est impossible si le nombre de multiples dépasse
le nombre de sommets écartés.

## Contrôles

Le [contrôle entier](verifier-c13-clique6-reste-prescrit.py)
parcourt les budgets d’arêtes du reste. Il utilise
les quatre plafonds de cordes et traite la présence ou
l’absence des chemins vers les multiples requis par
ces cordes. Il exclut 12 profils supplémentaires à
l’ordre 48, avec au plus 390 arêtes, et 11 à l’ordre
49, avec au plus 391. Il reste 16 profils à l’ordre
48 et 104 à l’ordre 49, dont 83 avec une oreille de
onze arêtes et 21 avec une oreille de douze arêtes.
