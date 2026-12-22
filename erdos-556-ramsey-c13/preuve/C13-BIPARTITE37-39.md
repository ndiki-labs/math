# Pontage des blocs bipartis d’ordres 37 à 39

On considère un contre-exemple au cycle monochromatique \(C_{13}\) sur
\(K_{49}\). Soit \(D\) le plus grand bloc de la couleur bleue, la plus
dense. On suppose \(D\) biparti d’ordre \(r\in\{37,38,39\}\), avec côtés
\(A,B\). On conserve la borne \(\alpha_{\mathrm{bleu}}\le20\) et les
[lemmes bicolores sur 19 sommets](C13-BLOCK36-BRIDGES.md).

## Dégager deux côtés et huit témoins

Une composante du graphe bleu hors de \(D\) a au plus un sommet
d’attache dans \(D\), par maximalité du bloc. Le nombre de composantes
attachées à \(A\) est au plus \(20-|B|\). En effet, un sommet de chacune
et tout \(B\) forment un stable bleu. De même, le nombre de composantes
attachées à \(B\) est au plus \(20-|A|\). Les composantes sans attache
ne demandent aucun retrait. En retirant les sommets d’attache,
les côtés propres \(A',B'\) ont donc chacun au moins \(r-20\) sommets.
Tout sommet extérieur est rouge ou vert vers \(A'\cup B'\).

On garde \(r-20\) sommets de chaque côté et on complète chacun à
19 sommets avec \(39-r\) sommets extérieurs. Les deux ensembles
auxiliaires sont choisis disjoints. Chacun des agrandissements est
un complet bicolore avec au plus une arête absente, située entre
les deux auxiliaires quand il y en a deux. Il reste une réserve
\(W\) de \(49-r-2(39-r)\) sommets extérieurs inutilisés.

| Ordre \(r\) | Côté propre gardé | Auxiliaires par côté | Réserve \(W\) |
| ---: | ---: | ---: | ---: |
| 37 | 17 | 2 | 8 |
| 38 | 18 | 1 | 9 |
| 39 | 19 | 0 | 10 |

## Coupler les deux noyaux

Dans chaque agrandissement, le lemme d’ordre 19 donne un \(C_{14}\)
monochromatique, puisque \(C_{13}\) est absent. Le lemme des cordes
fournit les deux quasi-cliques de tailles 6 et 7, avec coupe complète
dans la couleur opposée à un défaut près. Restreintes au côté
propre, leurs deux cliques sont entières, chacune de taille au
moins quatre et de somme au moins onze. La coupe entre ces cliques
restreintes est aussi entière. Après tri, le couple des tailles
domine \((4,7)\) ou \((5,6)\) coordonnée par coordonnée, car on a
supprimé au plus deux sommets dans chaque noyau.

Chaque \(w\in W\) est entièrement joint, dans la couleur interne,
à au moins une clique propre de chaque noyau. Sinon il a dans
l’autre couleur une attache vers chaque clique. Ces deux attaches
et le chemin de 11 arêtes dans la coupe du noyau agrandi ferment le
\(C_{13}\). Le chemin est disjoint de \(w\).

Si les couleurs internes des deux noyaux coïncident, affectons
chaque \(w\) à une paire de cliques à laquelle il est entièrement
joint. Pour des tailles \(x,y\), le
[pontage par chemins internes](C13-BLOCK36-BRIDGES.md#pontage-des-deux-noyaux)
borne la classe à \(\max(1,12-x-y)\) sommets. La somme des quatre
plafonds est décroissante en chacune des tailles. Aux couples
minimaux, elle vaut \(7,7,5\) pour les trois choix non ordonnés de
\((4,7),(5,6)\) des deux noyaux. Cela contredit \(|W|\ge8\).

Si les couleurs internes sont opposées, nommons rouge celle du
premier noyau. Au moins quatre membres de \(W\) sont entièrement
rouges vers une même clique de ce noyau. Deux tels témoins et
deux voisins rouges distincts dans le second noyau donnent la
fermeture rouge suivante. Si les voisins sont dans la même clique
verte, on les joint par sept sommets alternés dans la coupe rouge
du second noyau, et on prend quatre sommets dans la clique rouge
du premier noyau. S’ils sont dans des cliques vertes opposées,
on prend huit sommets alternés et trois sommets dans la clique
rouge. Chaque clique a assez de sommets. On obtient un \(C_{13}\)
en ajoutant les deux témoins.

En l’absence de cette fermeture, au plus un des quatre témoins
a deux voisins rouges ou plus dans l’union des deux cliques vertes
propres du second noyau. Au moins trois sont donc joints en vert
à toutes les deux cliques sauf au plus un sommet par témoin.
Dans les deux cliques vertes, on garde respectivement \(5+5\)
sommets si les deux en ont au moins cinq, ou \(4+6\) si l’une
en a quatre. La somme d’origine au moins onze garantit ce second
choix. On relie deux témoins par un chemin dans la première
clique. Dans la seconde, on choisit deux chemins, chacun d’au
moins deux sommets, pour relier ces témoins au troisième.
Les quatre extrémités nécessaires dans la seconde clique ont
chacune au moins quatre choix, donc se prennent distinctes.
Les dix sommets des cliques et les trois témoins donnent un
\(C_{13}\) vert.

Les trois ordres bipartis sont exclus pour tous leurs profils,
indépendamment des composantes extérieures et de la densité
interne de la coupe bleue. Pour l’ordre 37, il reste la branche
non bipartie à exactement 325 arêtes.
