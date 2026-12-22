# Transport des chemins aux stables agrandis

Dans le cadre de la rampe impaire,
on note $H=A\sqcup B$ l’induit bleu biparti minimal, avec $m\ge6$.
Les chemins prescrits de $H$ existent aussi aux longueurs $2m-3$
entre côtés opposés et $2m-4$ sur un même côté. Dans le cas
déséquilibré, on retranche deux arêtes à chacun des arcs du cycle
utilisé pour la longueur supérieure. Tous les arcs restent strictement
positifs, de la parité voulue et plus courts que le cycle. Les mêmes
ensembles d’attaches garantissent leur existence par rotation. Dans le
cas presque équilibré, ces deux longueurs relèvent également du théorème
de [Du, Faudree, Lehel et Yoshimoto](https://doi.org/10.1016/j.disc.2017.08.024).

## Ajout des sommets à attaches multiples

Aucun sommet extérieur ne touche les deux côtés en bleu. S’il les
touchait, ses deux arêtes et un chemin croisé de $2m-1$ arêtes dans
$H$ fermeraient un $C_{2m+1}$. Notons $X$ les sommets extérieurs qui
ont au moins deux voisins bleus dans $B$ et $Y$ ceux qui en ont au
moins deux dans $A$. Deux sommets de $X$ reliés en bleu donneraient
un cycle interdit, en reliant deux ancres distinctes dans $B$ par
un chemin de $2m-2$ arêtes. Il en est de même pour $Y$. Ainsi
$A'=A\cup X$ et $B'=B\cup Y$ sont des stables bleus disjoints.

Pour deux extrémités distinctes dans $H'=G_{\rm bleu}[A'\cup B']$,
on choisit pour chaque
extrémité ajoutée une ancre dans l’ancien côté opposé. Les autres
extrémités servent directement d’ancres. On choisit les deux ancres
distinctes, grâce aux deux voisins bleus disponibles pour chaque
nouvelle extrémité. Si $j$ extrémités sont ajoutées, on raccorde
les ancres dans $H$ par un chemin de longueur $\ell-j$, où
$\ell=2m-1$ pour des côtés opposés dans $H'$ et $\ell=2m-2$ sinon.
Le changement de côté de chaque nouvelle extrémité sous le passage
à son ancre compense le changement de parité de $\ell-j$. Les
quatre longueurs consécutives $2m-4,\ldots,2m-1$ suffisent donc.
Le chemin dans $H$ et les $j$ arêtes de raccord donnent un chemin
simple dans $H'$ avec les deux extrémités et la longueur demandées.

Ainsi, si $|A'|+|B'|\ge7m-2$, le
nettoyage par les ancres s’applique
directement à $H'$, même si celui-ci est différent de l’induit minimal
initial. Il fournit deux côtés propres d’au moins $3m+2$ sommets
et au moins neuf témoins communs sans attache bleue vers eux.
Le pontage exclut ce cas.
