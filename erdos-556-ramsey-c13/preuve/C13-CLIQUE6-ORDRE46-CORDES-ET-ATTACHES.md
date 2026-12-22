# \(C_{13}\) · Oreilles du \(K_6\) à l’ordre 46

Le bloc dense doit compter au moins \(386\) arêtes. Après la
[réduction par les composantes marquées](C13-CLIQUE6-COMPOSANTES-MARQUEES.md),
82 profils ont une plus courte oreille longue de onze arêtes
et six en ont une de douze arêtes. On note \(p\in\{11,12\}\)
la longueur de l’oreille \(P\), \(Q\) le reste hors de \(P\)
et du \(K_6\), \(M\) les sommets de \(Q\) à attaches multiples
vers le \(K_6\) et \(L=Q\setminus M\). Posons \(u=|Q|\) et
\(h=|M|\). Les bouts de \(P\) sont incompatibles et tout chemin
entre sommets incompatibles de longueur \(6,\ldots,p-1\)
est interdit.

## Cordes pour les deux longueurs

Les cordes \(L_aR_c\), où \(L_a=a\) et \(R_c=p-c\), satisfont
\(a+c\le4\). Si \(a<b\) et \(c>d\), les deux cordes
\((a,c),(b,d)\) donnent, en revenant sur le segment central de
\(P\), un chemin de longueur \(p+2-[(b-a)+(c-d)]\) entre les
bouts. Pour une différence de 3 à 7, cette longueur appartient
à l’intervalle interdit pour les deux valeurs de \(p\).
Les [mêmes groupes de cordes incompatibles qu’à l’ordre 45](C13-CLIQUE6-ORDRE45-CORDES-ET-ATTACHES.md#cordes-qui-se-contrarient)
donnent donc les plafonds \(3,4,6,8\) pour les quatre plages
du plus grand \(t=a+c\).

## Le plafond d’incidence vaut aussi sans attache au \(K_6\)

Pour tout \(v\in Q\), deux voisins sur \(P\) ne peuvent être
à distance \(3,\ldots,p-4\). On pourrait remplacer le segment
entre eux par un passage de deux arêtes via \(v\). Dès quatre
voisins, les positions se partagent en deux groupes de largeur
au plus deux, séparés par une distance d’au moins \(p-3\).
En effet, tout voisin est soit à distance au plus deux du
premier, soit à distance au moins \(p-3\). Les positions du
second groupe occupent les quatre dernières positions, sans
paire à distance trois. La distance entre groupes est trop
grande pour être au plus deux, et doit donc atteindre \(p-3\).
Il y a au plus cinq voisins, car deux triplets de positions
ne respecteraient pas cet écart.

Les familles qui suivent couvrent tous les sommets à au moins
quatre voisins. Une adhésion à plusieurs familles est permise.

- Pour une forme trois plus un à gauche, le triplet est
  \(0,1,2\) ou \(1,2,3\), et le voisin de droite est \(p-1\)
  ou \(p\). Si trois sommets ont cette forme et que l’un voit
  \(0\), on ordonne les trois en \(x,y,z\), avec \(x\) voyant
  \(0\). Le chemin \(0,x,1,y,2,z,c,\ldots,p\), où \(c\)
  est le voisin de droite de \(z\), a six ou sept arêtes.
  Si aucun ne voit \(0\), le triplet est \(1,2,3\) et le
  voisin de droite est \(p\). Le chemin \(0,1,x,2,y,3,z,p\)
  a sept arêtes. La réflexion borne aussi la famille trois
  plus un à droite à deux sommets.
- Pour une forme deux plus deux, l’une des deux paires est
  \(0,1\) ou \(p-1,p\). Considérons la famille à paire
  commune \(p-1,p\). La paire de gauche est \(0,1\), \(0,2\)
  ou \(1,2\). Parmi trois sommets de la famille, deux ont
  la même paire ou les trois paires sont présentes. On peut
  donc choisir \(x,y\) distincts avec \(x\) voyant \(a<b\)
  et \(y\) voyant \(b\). Le troisième sommet \(z\) donne
  \(0,\ldots,a,x,b,y,p-1,z,p\), de longueur six ou sept.
  La famille à paire commune \(0,1\) se traite par réflexion.

Ces quatre familles ont au plus deux membres chacune. Les
sommets à cinq voisins ont l’une des formes
\(\{0,1,2,p-1,p\}\) et \(\{0,1,p-2,p-1,p\}\).
Deux tels sommets sont impossibles. Si l’un a la première
forme, le chemin \(0,x,1,2,y,p-1,p\) utilise ce sommet
comme \(y\) et l’autre comme \(x\). Si les deux ont la
seconde forme, on réfléchit le chemin. Le plafond de la
coupe \(P,Q\) est donc \(3u+8+1\). Tous les témoins des
chemins construits sont dans \(Q\). On utilise seulement
l’incompatibilité des bouts de \(P\).

## Crédit de la corde sur les attaches

Une corde avec \(a+c=t\) donne un chemin de \(t+1\) arêtes
entre les bouts. Si \(v\in M\) termine un chemin de \(4-t\)
arêtes vers \(M\) dans \(Q\), une attache de \(v\) à un bout
donnerait un chemin interdit de six arêtes depuis l’autre
bout. Par le plafond antérieur, \(v\) ne pouvait voir que
\(0,1,p-1,p\). Il garde donc au plus deux voisins sur \(P\).
Pour \(r\) sommets de ce type, on peut remplacer \(3u+9\)
par \(3u+9-r\).

Pour \(t=4\), on prend \(r=h\). Pour \(t=3\) ou \(2\),
une arête ou un chemin de deux arêtes entre deux multiples
donne respectivement \(r\ge2\). Si l’arête manque,
\(M\) est stable. Si le chemin de deux arêtes manque,
\(M\) induit un couplage et chaque sommet de \(L\) voit
au plus un sommet de \(M\). Ces deux alternatives utilisent
les [budgets du reste établis à l’ordre 45](C13-CLIQUE6-ORDRE45-CORDES-ET-ATTACHES.md#effet-de-la-même-corde-sur-les-attaches).

## Comparaison au plancher

Le [contrôle exact](verifier-c13-clique6-ordre46.py)
conserve les plafonds obtenus pour \(e(Q)\). Il remplace les
onze cordes imputées auparavant par \(3,4,6,8\), et remplace
l’incidence imputée de \(P\) vers \(Q\) par le nouveau plafond.
Il ajoute le crédit de la même corde lorsque le chemin dans
\(Q\) existe, ou renforce le budget \(e(Q)\) lorsqu’il manque.
Les maxima couvrent tous les effectifs pour les deux longueurs.

| Longueur de l’oreille | \(t\le1\) | \(t=2\) | \(t=3\) | \(t=4\) |
| ---: | ---: | ---: | ---: | ---: |
| 11 | 370 | 369 | 371 | 368 |
| 12 | 358 | 357 | 359 | 351 |

Tous les maxima sont sous les \(386\) arêtes exigées.
Cela ferme les 88 profils du \(K_6\) à l’ordre 46.
