# Coupes après retraits de cycles impairs dans \(C_{13}\)

La maille 7 est exclue aux ordres 41 à 49. La maille 5
est exclue aux ordres 38 à 40. Le
[contrôle entier](verifier-c13-7-5.py) couvre les budgets
ci-dessous pour ces douze couples.

## Retirer les cycles et rejoindre les attaches

Dans le bloc bleu \(B\), supprimons un plus court cycle
impair à chaque étape jusqu’à ce que le reste soit biparti.
Les longueurs supprimées sont non décroissantes et 13 est
interdit. Si un reste de \(w_0\) sommets a au moins \(e_0\)
arêtes et son plus court cycle impair a longueur \(g\), la
[borne des attaches](IMPAIRS-BLOC2-GAINS-STRUCTURELS.md)
donne
\[
e_0\le2w_0-g+\left\lfloor(w_0-g)^2/4\right\rfloor .
\]
Ici, Mantel borne les arêtes hors du cycle. La suppression
laisse au moins \(e_0-g-2(w_0-g)\) arêtes, et deux cycles
supprimés de longueurs \(g,h\) ont au plus
\(2\min(g,h)\) arêtes entre eux. Le contrôle vérifie que
les profils terminaux ont des cycles de longueurs au
plus 11 et conservent un reste de densité positive.

Dans le biparti terminal, notons \(a,b\le20\) les tailles
des côtés et \(D\) le nombre de défauts dans la coupe.
Pour relier deux sommets d’un même côté, choisissons
des sommets intermédiaires sur ce côté qui manquent
au plus \(k\) voisins, avec
\(k\le\lfloor(b-5)/2\rfloor\) lorsque l’autre côté a
taille \(b\). Le contrôle assure qu’il en existe au
moins six, car au plus \(\lfloor D/(k+1)\rfloor\)
sommets manquent plus de \(k\) voisins. On peut donc
en choisir jusqu’à quatre en évitant les deux
extrémités. Deux sommets intermédiaires ont au moins
cinq voisins communs. Si une extrémité a au moins
\(k+2\) voisins, elle partage au moins deux voisins
avec un sommet intermédiaire.

Deux telles extrémités se relient par des chemins
simples de 4, 6, 8 et 10 arêtes. On choisit d’abord
les raccords distincts aux deux extrémités, puis un
voisin commun distinct entre chaque paire successive
de sommets intermédiaires. Avec un seul cycle retiré,
sa longueur est cinq ou sept, et il suffit de
conserver des extrémités de degré au moins huit
avec \(k\le6\). Avec plusieurs cycles, on conserve
des extrémités de degré au moins
\(\lfloor b/2\rfloor+1\). On dispose aussi d’un chemin
de deux arêtes, car leurs voisinages se rencontrent.
Les mêmes conditions se vérifient de l’autre côté.

Si deux sommets conservés du même côté ont des
attaches distinctes vers un cycle retiré, l’arc
impair entre ces attaches se complète en \(C_{13}\)
par un des chemins précédents et les deux attaches.
Quand il y a au moins deux sommets conservés
attachés, toutes leurs attaches vers ce cycle
coïncident donc. S’il y en a un seul, il a au plus
deux attaches. Pour un côté de taille \(a\) dont
\(p\) sommets sont de faible degré, le nombre de
ses attaches vers chacun des cycles est ainsi
au plus \(a+p+\mathbf 1_{a-p=1}\).

## Combiner les budgets des cycles

Après exclusion d’au plus deux ancres par cycle,
les sommets conservés d’un même côté sont
indépendants de tous les sommets restants des
cycles. Un cycle d’ordre \(g\) privé d’au plus
deux ancres contient un stable d’au moins
\((g-1)/2\) sommets. L’union des cycles privés
des ancres reste sans triangle, ce qui donne
aussi un stable de taille 3, 4, 5 ou 6 dès que
son ordre atteint 6, 10, 15 ou 21.
Ces seuils suivent par récurrence en prenant le
voisinage stable d’un sommet ou, si son degré
est trop faible, un stable dans ses non-voisins.
Si \(\sigma\) est le meilleur de ces planchers,
la borne \(\alpha(B)\le20\) impose
\(a-p\le20-\sigma\) et \(b-q\le20-\sigma\),
où \(q\) est le nombre de sommets de faible
degré de l’autre côté.

Enfin, si les deux groupes de faible degré
imposent individuellement au moins \(D_a,D_b\)
défauts incidents, on a
\(D\ge\max(D_a,D_b,D_a+D_b-pq)\). Le compte
\(ab-D\), les plafonds d’attaches et les plafonds
entre cycles donnent les majorants suivants.

| Maille | Ordres | Plafonds des arêtes du bloc |
| --- | --- | --- |
| 5 | 38 à 40 | 310, 328, 346 |
| 7 | 41 à 49 | 330, 339, 348, 357, 366, 375, 384, 372, 385 |

Ce sont des comparaisons de tailles et de degrés.
Elles n’énumèrent ni graphes ni coloriages.
