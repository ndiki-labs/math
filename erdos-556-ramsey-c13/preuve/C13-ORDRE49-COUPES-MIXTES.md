# Renforcer les coupes de quatre arêtes et les coupes mixtes

On reprend les [261 lignes conservées](C13-ORDRE49-TRIANGLES-DE-COUPES.md).
Le chemin de neuf arêtes du premier calcul part d’un sommet \(u\)
d’un pentagone \(P\), utilise des ancres dans \(Q,R\), et rejoint
un voisin \(v\) de \(u\) dans \(P\). L’arc de quatre arêtes dans \(P\)
ferme un \(C_{13}\).

## Deux coupes incidentes de sept arêtes, ou de huit et six

Lorsque \(u,v\) sont tous deux doubles vers \(Q,R\), respectivement,
la combinaison de deux arcs de somme six ne peut échouer que si
les deux extrémités de l’arête de la coupe \(Q,R\) sont les
milieux des deux paires d’ancres. Pour le vérifier, les trois
ensembles de longueurs d’arcs depuis une extrémité, vers l’une
des deux ancres, sont
\[
 T=\{0,2,3\},qquad M=\{1,4\},qquad O=\{1,2,3,4\}.
\]
Chaque couple de types donne six sauf \(M,M\). Si la coupe
\(Q,R\) a au moins deux arêtes, les ensembles de sommets doubles
de \(P\) vers \(Q\) et vers \(R\) ne peuvent donc avoir d’arête
entre eux sur \(P\).

Supposons maintenant que \(u\) soit double vers \(Q\) et que
\(v\) soit simple vers \(R\), avec ancre \(r\). Si la coupe \(Q,R\)
a quatre arêtes, elles doivent toutes toucher le milieu \(q_0\)
de la paire de \(u\) ou \(r\), par le premier calcul. Comme
chaque extrémité a degré au plus deux dans la coupe, exactement
deux arêtes évitent \(q_0\), et ces deux arêtes touchent \(r\).
Si deux voisins simples de \(u\) sont attachés à \(R\), leurs
ancres y coïncident donc.

- Si les coupes \(P,Q\) et \(P,R\) ont chacune au moins sept
  arêtes, leurs deux ensembles de doubles ont chacun au moins
  deux éléments. L’absence d’arête entre eux impose qu’ils
  soient la même paire non consécutive dans \(P\). Chaque coupe
  a exactement sept arêtes et les trois autres sommets sont
  simples. Supposons que \(Q,R\) ait quatre arêtes. Les deux
  voisins simples de chacun des doubles doivent partager leur
  ancre dans \(R\). Le voisin simple commun aux deux doubles
  impose alors une même ancre aux trois simples. Deux des
  trois sont adjacents, contradiction avec l’absence de triangle.
- Si \(P,Q\) a au moins huit arêtes et \(P,R\) en a six, il y
  a au moins trois doubles vers \(Q\) et au moins un vers \(R\).
  L’absence d’arête entre les doubles impose exactement un double
  vers \(R\), noté \(t\), et exactement trois vers \(Q\), aux
  positions \(t,t+2,t-2\) modulo cinq. Les quatre autres sommets
  sont simples vers \(R\). Si \(Q,R\) a quatre arêtes, les deux
  voisins de chacun des trois doubles vers \(Q\) sont simples
  vers \(R\) et doivent partager leur ancre. Les trois égalités
  identifient les quatre ancres, contradiction sur une arête de
  \(P\) entre simples.

Avec le seuil cinq déjà exclu, la troisième coupe a donc au
plus trois arêtes dans les deux cas.

## Une paire de pentagones et un cycle plus long

Gardons \(P,Q\) pentagones, et supposons que \(R\) ait une des
longueurs \(h=7,9,11\). Si la coupe \(P,Q\) a au moins sept
arêtes, au moins deux sommets de \(P\) sont doubles vers \(Q\).
Au plus deux positions de \(P\) évitent tous leurs voisins.
Si \(e(P,R)>2\lfloor h/2\rfloor\), il existe donc un voisin
\(v\) d’un double \(u\) qui possède une ancre \(r\) dans \(R\),
puisque tout sommet de \(P\) a au plus \(\lfloor h/2\rfloor\)
voisins dans le cycle sans triangle \(R\).

Pour une arête \(qr'\) de \(Q,R\), considérons les arcs depuis
\(q\) vers les ancres de \(u\) et de \(r'\) à \(r\).
Si la distance sur \(R\) vaut \(d>0\), les longueurs du second
arc sont \(d,h-d\). À \(d=0\), on ne garde que zéro. Le tableau
donne les nombres maximaux d’arêtes qui peuvent échouer à
fournir une somme six, par distance. On compte deux positions
de \(R\) pour toute distance positive et au plus deux arêtes
par position. On réduit à une arête par position lorsque seul
le milieu de \(Q\) peut échouer.

| \(h\) | \(d=0\) | \(d=1\) | \(d=2\) | \(d=3\) | \(d=4\) | \(d=5\) | Total |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 2 | 4 | 4 | 2 | | | 12 |
| 9 | 2 | 4 | 4 | 2 | 0 | | 12 |
| 11 | 2 | 4 | 4 | 2 | 2 | 0 | 14 |

Ainsi, si une des coupes de \(P,Q\) vers \(R\) dépasse le total
de la ligne, l’autre a au plus \(2\lfloor h/2\rfloor\) arêtes,
puisque sinon on construit l’oreille et le \(C_{13}\).
Si le plafond individuel des deux coupes est \(L_h\), leur somme
est donc au plus
\(\min(2L_h,\max(2b_h,L_h+2\lfloor h/2\rfloor))\), où \(b_h\)
désigne le total du tableau.

## Retrait de deux pentagones

On distingue trois plafonds pour les coupes impliquant les
pentagones, en gardant les cycles plus longs fixés. Si toutes
les coupes entre pentagones ont au plus six arêtes, on retire
une coupe de six quand il y en a. Vers chaque pentagone tiers,
elle paie au plus \(6+4=10\). Si sept est autorisé, on retire
une coupe de sept quand il y en a. Vers un pentagone tiers,
les deux coupes paient au plus \(6+4\) ou \(7+3\), soit dix.
Si une coupe forte existe, on la retire. Les deux coupes vers
un pentagone tiers atteignent au plus \(5+4\) ou \(6+3\), soit
neuf. Lors des retraits d’une coupe de sept ou forte, on applique
aussi le plafond mixte ci-dessus à chaque cycle plus long.
On compare à chaque étape avec la branche qui n’a aucune
coupe de la classe retirée.

Le [contrôle entier](verifier-c13-ordre49-coupes-mixtes.py)
exclut 61 lignes supplémentaires, au plafond de 391.
Il reste 200 lignes, dont 197 avec deux, trois ou quatre
pentagones et aucun cycle retiré plus long.
