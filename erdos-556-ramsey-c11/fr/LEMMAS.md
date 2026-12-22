# Deux lemmes sur le bloc dense

Soit $B$ un plus grand bloc, d’ordre 40, d’un graphe de
41 sommets sans $C_{11}$, avec au moins 274 arêtes et un nombre
d’indépendance au plus 16. Le bloc $B$ est 2-connexe, non
biparti et possède au moins 273 arêtes. On pose
$f(r)=\operatorname{ex}(r,C_{11})$, avec $f(0)=0$.
Les chemins sont simples et leur longueur compte les arêtes.
[Réduction aux blocs](MANUSCRIT.pdf)

Un **noyau à chemins prescrits** est ici un sous-graphe induit
biparti avec des chemins de longueurs 6 et 8 entre deux sommets
distincts d’un même côté, et de longueurs 7 et 9 entre côtés
opposés. La réduction globale exclut un tel noyau d’ordre au
moins 29. [Réduction globale](GUIDE.md#blocs-denses-et-chemins-prescrits)

Le chemin de longueur neuf impose à tout sommet extérieur de
ne toucher qu’un côté au plus. Si un côté compte 16 sommets,
tout sommet extérieur le touche par la borne d’indépendance.
Une arête extérieure imposerait que ses deux extrémités
partagent leur unique attache, car deux attaches distinctes et
le chemin de longueur huit ferment un $C_{11}$. Toute
composante extérieure non triviale toucherait alors le noyau
en un seul sommet, contre la 2-connexité. Le complément serait
donc stable et $B$ biparti. On peut ainsi supposer que chaque
côté a taille au plus 15.

On peut ajouter un sommet qui a au moins deux attaches du côté
opposé à son voisinage. Deux nouveaux sommets placés du même
côté sont non adjacents, par le chemin de longueur huit entre
deux attaches distinctes. Pour une ou deux nouvelles
extrémités, on utilise une ou deux arêtes d’attache et un chemin
dans le noyau antérieur. Pour une longueur trois entre deux
nouveaux sommets de côtés opposés, il faut qu’une arête joigne
leurs deux ensembles d’attaches. Cela suit d’un défaut d’au
plus trois arêtes, car chaque ensemble a au moins deux sommets.

## Lemme 1. Plafonds des restes bipartis à l’ordre 40

Tout sous-graphe induit biparti de $B$ d’ordre $16\le m\le32$
a au plus $D(m)-1$ arêtes, où

| $m$ | 16–22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $D(m)$ | $7m-48$ | 113 | 121 | 129 | 138 | 147 | 156 | 166 | 176 | 186 | 197 |

**Preuve.** Si le reste possède $D(m)$ arêtes ou plus,
retirons les sommets de degré au plus sept tant que possible.
Les inégalités $D(j)-7\ge D(j-1)$ préservent le budget.
À l’ordre 16, les 64 arêtes forcent $K_{8,8}$. Il reste
donc un noyau $Q$ de degré minimal huit, d’ordre $j$
compris entre 16 et 32.

Dans un côté de taille $a$, face à l’autre côté de taille
$c$, posons $q=\max\{c-5,\lceil(c+5)/2\rceil\}$.
Si au plus quatre sommets du côté $a$ ont degré au moins
$q$, le budget vaut au plus $4c+(a-4)(q-1)$. Dans les
45 profils autorisés, $D(j)$ dépasse ce budget dans les
deux orientations. Pour relier deux extrémités du même
côté, choisissons un à trois intermédiaires de degré au
moins $q$ sur leur côté. Les paires des extrémités ont
au moins trois voisins communs et les paires intérieures en
ont au moins cinq. On peut prendre des connecteurs distincts
et obtenir les longueurs 4, 6 et 8. Entre deux extrémités
opposées $x,y$, choisissons un voisin $z\ne x$ de $y$
et réservons $y$. Le même chemin entre $x,z$, prolongé
par $zy$, donne les longueurs 5, 7 et 9. Les deux paires
des extrémités se servent en premier, chacune avec au moins
deux choix après cette réservation.
[Profils de degré huit](../proof/evidence/block38-closure-certificate.json)

Jusqu’à l’ordre 22, les côtés ont au plus 14 sommets.
Deux sommets du même côté ont au moins deux voisins communs.
Cela donne aussi les longueurs 2 et 3 de la bonne parité.
Aux ordres 23 et 24, une paire de côtés opposés sans chemin
de longueur trois imposerait un rectangle manquant d’au moins
49 arêtes. Le défaut des profils $ac-D(j)$ est inférieur à 49.

Si moins de $t-j$ sommets extérieurs ont des attaches multiples
à $Q$, avec $a$ la taille de son plus grand côté, alors

$$
e(B)\le e(Q)+(40-j)+(t-j-1)(a-1)+f(40-j).
$$

Le calcul des budgets, comparé à 273, force les cibles suivantes.

| Noyau de départ | Cible | Longueurs conservées après ajout |
| --- | --- | --- |
| Ordres 16, 17 ou 18, défaut au plus trois | 22, 23 ou 24 respectivement | 3 à 9 |
| Autres noyaux d’ordre au plus 22 | 25 | 4 à 9 |
| Ordre 23 ou 24 | 28 | 5 à 9 |
| Ordres 25 à 28 | 29 | 6 à 9 |

Dans le cas de $K_{8,8}$, sept sommets à attaches multiples
permettent d’atteindre 23 d’emblée. S’il y en a exactement six,
ajoutons-les pour atteindre 22. Les autres sommets touchent le
noyau initial au plus une fois et un seul côté du noyau agrandi.
S’il y avait au plus cinq nouvelles attaches multiples, le
budget serait au plus $ac+18+5(a-8)+f(18)<273$, avec $a$
la grande partie du noyau agrandi. On atteint donc 28. Les
autres cibles 23 et 24 atteignent également 28. Tous les cas
aboutissent alors à un noyau d’ordre au moins 29 ou à un côté
de taille 16, déjà exclus. Cela donne le plafond $D(m)-1$.
[Calculs du bloc 40](../proof/evidence/block40_support.py) · [Sortie exacte du pivot](../proof/evidence/block40-41-pivot-certificate.json)

## Lemme 2. Exclusion de $K_{6,6}$ induit à l’ordre 40

**Preuve.** Supposons $Q_0=K_{6,6}$ induit. Il fournit les
chemins pairs de longueurs 2, 4, 6 et 8 d’un même côté, et
impairs de longueurs 3, 5, 7 et 9 entre côtés opposés. Soit $k$
le nombre de sommets extérieurs à attaches multiples. La première
insertion conserve les longueurs 3 à 9, car le noyau initial
est complet entre ses côtés.

Si $k\le5$, le complément à 28 sommets a au moins
$273-36-28-5k\ge184$ arêtes. Il dépasse $5(28-1)$ et
le seuil de Brandt $\lfloor(28-1)^2/4\rfloor+1$.
S’il est non biparti, Erdős–Gallai et Brandt donnent un
$C_{11}$. S’il est biparti, le lemme 1 l’exclut.
Si $k\ge17$, la première insertion atteint l’ordre 29.

Supposons $6\le k\le16$. Écrivons $k=x+y$, avec $x,y$
les ajouts par côté, $j=12+k$ et $r=40-j$. Le noyau $Q'$
a des côtés de tailles $6+x,6+y$ inférieures ou égales à
15. Tout sommet hors de $Q'$ touche au plus une fois
$Q_0$ et n’a d’attaches que sur un seul côté de $Q'$.
Si au plus $28-j$ sommets ont des attaches multiples à
$Q'$, le complément a au moins

$$
273-\min\{(6+x)(6+y),D(j)-1\}-r-(28-j)\max\{x,y\}
$$

arêtes. La borne dépasse $f(r)$, ou elle dépasse à la fois
$5(r-1)$ et le seuil de Brandt et vaut au moins $D(r)$
à un ordre où $D$ est défini. Chaque ligne donne donc une
contradiction par le même argument de densité. La seconde
insertion doit atteindre 29. Les longueurs 3 à 9 du premier
noyau fournissent les longueurs prescrites 6 à 9 au second.
Cela contredit l’exclusion globale.
[Calcul des deux couches](../proof/evidence/block40_support.py) · [Certificat du pivot](../proof/evidence/block40-41-pivot-certificate.json)
