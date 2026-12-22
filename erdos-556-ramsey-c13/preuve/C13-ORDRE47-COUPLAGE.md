# Exclure la maille cinq à l’ordre 47

Le bloc devrait porter au moins 389 arêtes. Après le
[retrait d’un pentagone](C13-CLIQUE11-ET-PENTAGONE.md#le-reste-après-un-pentagone),
il reste un cycle impair. On retire des plus courts cycles
impairs successifs jusqu’à un reste biparti, dont chaque
part a taille au plus 20. On conserve les budgets de
l’[ordre 46](C13-ORDRE46-COUPLAGE.md) pour les coupes
et les chemins prescrits.

## Coupler pentagones et heptagones

Une coupe pentagone–heptagone a au plus 14 arêtes.
Chaque sommet du pentagone a au plus trois voisins dans
l’heptagone. Un stable de trois sommets dans un heptagone
rencontre, avec ses voisins à distance trois sur le cycle,
les sept sommets. Ainsi, une arête du pentagone entre
un sommet triple et un sommet attaché donne une oreille
de cinq arêtes à travers l’heptagone. À 11 arêtes ou plus,
il existe au moins deux telles arêtes. Si tous les sommets
sont attachés, un triple suffit. S’il y a un sommet sans
attache, les quatre autres, disposés en chemin, comptent
au moins trois triples.

À 10 arêtes avec un triple, au plus un sommet est sans
attache et un triple a un voisin attaché. Sans triple,
les cinq sommets ont deux ancres. Si aucune arête ne
donne l’oreille, aucune paire d’ancres ne peut avoir
distance deux sur l’heptagone. En effet, son union avec
ses voisins à distance trois couvre six sommets et ne
laisse pas deux ancres disjointes au sommet suivant.
Toutes les paires d’ancres sont donc de distance trois.
Dans le cycle formé par les pas de trois sur l’heptagone,
chaque paire occupe deux positions consécutives.
L’absence d’oreille force deux paires successives à
décaler leur position initiale de \(3\) ou \(-3\) modulo
sept. Cinq tels pas ne se referment pas. Une coupe d’au
moins dix arêtes donne donc au moins une oreille.

Sur l’heptagone, les sommets doubles sont attachés
à deux ancres non consécutives du pentagone. Une
arête permettant de choisir deux ancres à distance
deux donne des oreilles de quatre et cinq arêtes.
À 10 arêtes, s’il n’y avait aucune arête utilisable,
il y aurait exactement trois doubles non consécutifs
et quatre simples. Les deux simples isolés entre
deux doubles obligent les trois paires d’ancres à
avoir le même milieu. Les deux simples consécutifs
auraient ce même milieu comme ancre commune, ce
qui formerait un triangle. À 11 arêtes, il y a au
moins quatre doubles. S’il n’y a qu’une arête entre
doubles, il y a exactement quatre doubles et les
trois simples sont intercalés dans les trois autres
intervalles. Si aucune autre arête n’est utilisable,
les trois simples imposent le même milieu aux
quatre doubles, en contradiction avec l’adjacence
des deux doubles consécutifs. À 11 arêtes, il y a
donc au moins deux arêtes utilisables sur chaque cycle.

Pour deux heptagones, leur union est de maille impaire
au moins sept, puisqu’ils subsistent au moment du
retrait du premier. Deux ancres d’un double sont à
distance deux sur l’autre cycle. Pour deux doubles
adjacents, les distances entre les ancres ne peuvent
être zéro ou deux, faute de quoi il y aurait un triangle
ou un pentagone. Les centres des deux paires sont donc
consécutifs. Parmi les distances entre ancres, il y
a alors un et trois. Une arête entre doubles se
remplace par des oreilles de trois ou cinq arêtes.
Une coupe de 11 arêtes donne au moins une telle
arête, car au moins quatre sommets sont doubles.
À 12 arêtes, au moins cinq sommets sont doubles et
ils induisent au moins trois arêtes.

Appelons fortes les coupes d’au moins 8, 11 ou 12
arêtes, respectivement entre deux pentagones, entre
un pentagone et un heptagone, ou entre deux heptagones.
Appelons intermédiaires celles qui ont exactement
7, 10 ou 11 arêtes respectivement. Une coupe forte
ne peut rencontrer une autre coupe forte ou intermédiaire
au même cycle. Sur un pentagone, on remplacerait
deux arêtes distinctes par deux oreilles de cinq
arêtes. Sur un heptagone, on prend deux oreilles
de quatre arêtes si les deux coupes sont mixtes,
ou des oreilles de trois et cinq arêtes si au moins
une vient d’un autre heptagone. Les intérieurs sont
disjoints et le cycle a 13 arêtes. Les coupes fortes
forment donc un couplage. Le calcul compte les
trois nombres de coupes fortes selon leurs extrémités.
Les coupes non fortes touchant un de leurs cycles
sont plafonnées à 6, 9 ou 10 arêtes selon leur type.
Les coupes vers les cycles plus longs gardent les
bornes antérieures.

## Deux fenêtres et le support des coupes

Pour une suite de pentagones, soit \(xy\) une paire
reliée dans le reste par un chemin de quatre ou sept
arêtes. Si \(x,y\) sont doublement attachés à deux
pentagones différents, une arête entre les pentagones
ferme un \(C_{13}\), sauf si ses deux extrémités sont
les milieux des deux paires d’ancres. En effet, depuis
une extrémité de cette arête, les longueurs d’arcs
disponibles vers ses deux ancres sont \(\{0,2,3\}\)
si elle est une ancre, \(\{1,4\}\) si elle est leur
milieu et \(\{1,2,3,4\}\) sinon. On peut choisir des
longueurs de somme six ou trois, respectivement,
sauf quand les deux ensembles sont \(\{1,4\}\).
Les deux attaches et l’arête entre pentagones
complètent le cycle. Il y a au plus une arête
exceptionnelle pour une paire donnée.

Un reste de \(n\) sommets et \(e\) arêtes a, si
\(e>dn\), un sous-graphe de degré minimal \(d+1\).
Un plus long chemin dans ce biparti a au moins
\(2d+1\) arêtes. On prend six paires d’extrémités
disjointes par segment de douze sommets aux
positions \((0,4),(5,9),(2,6),(7,11),(1,8),(3,10)\).
Un segment de dix sommets donne cinq paires
\((0,4),(5,9),(2,6),(3,7),(1,8)\).
Les segments plus courts donnent jusqu’à quatre
paires distantes de quatre.

Le [contrôle entier](verifier-c13-ordre47-couplage.py)
prend, parmi ces paires disjointes, celle qui perd
le moins d’attaches par rapport à deux par cycle
pour chacun de ses sommets. Ses ensembles de
pentagones doublement attachés ont une intersection
de taille \(i\), laissent \(j\) pentagones de côté,
et ont des différences de tailles \(x,y\).
Le nombre de coupes de taille au plus un est au
moins \(\binom i2+i(x+y)+xy\), et chaque paire
perd au moins \(t+j-i\) attaches, où \(t\) est
le nombre de pentagones. Cela couple le budget
des coupes à celui des attaches. Avec cette
borne et les chemins du seuil 46, seules les
suites à deux pentagones peuvent encore
atteindre 389 arêtes.

## Les deux pentagones restants

Dans un côté de taille \(a\) du reste, face à \(b\)
sommets, on appelle auxiliaires les sommets qui
manquent au plus \(h=\lfloor(b-5)/2\rfloor\) voisins.
On dit utilisables les sommets de degré au moins
\(h+2\). Deux auxiliaires partagent au moins cinq
voisins. Une extrémité utilisable et un auxiliaire
en partagent au moins deux. Pour les chemins pairs
de quatre à dix arêtes, on choisit jusqu’à quatre
auxiliaires intermédiaires. On réserve les deux
voisins des extrémités, puis on choisit les autres
voisins, tous distincts. Les seuils du calcul se
fondent sur le nombre d’auxiliaires disponibles
après avoir exclu les extrémités.

Pour un pentagone, un chemin de huit arêtes empêche
une paire d’extrémités d’être double des deux côtés.
Si les longueurs huit et dix sont disponibles alors
toutes les attaches de deux extrémités attachées
doivent se réduire à la même ancre simple. Il
s’ensuit les plafonds du contrôle. Avec six auxiliaires
ou plus, les sommets utilisables envoient au plus
leur nombre d’arêtes, ou deux s’ils ne touchent le
pentagone que par un seul sommet. Avec cinq auxiliaires,
au plus un sommet utilisable est double. Avec quatre
auxiliaires, deux utilisables non auxiliaires ont
les deux longueurs, et un auxiliaire et un utilisable
non auxiliaire ont la longueur huit. Si un non auxiliaire
utilisable est double, aucun auxiliaire ne l’est.
Avec trois auxiliaires, au plus un utilisable non
auxiliaire est double.

Dès qu’il y a une arête entre les pentagones,
on relève au besoin le degré des sommets
utilisables à une majorité stricte, de sorte
que deux d’entre eux ont également le chemin de
deux arêtes. Si on dispose des longueurs paires de
deux à dix pour une paire, ses deux extrémités ne
peuvent toucher des pentagones différents. On
relie les ancres à une arête entre pentagones
par deux arcs pairs de longueur 0, 2 ou 4. Le
retour obtenu complète l’une des cinq longueurs
au cycle interdit. Les deux coupes sont donc
couplées sur tous les sommets utilisables si
la part a six auxiliaires, ou sur ses utilisables
non auxiliaires si elle en a quatre ou cinq.

Pour coupler les parts opposées, le calcul utilise
également \(h=\lfloor(b-6)/2\rfloor\) et le degré
\(h+3\) pour les sommets utilisables, avec la
majorité stricte si nécessaire. Supposons que
chaque part ait au moins six auxiliaires et qu’un
auxiliaire \(z\) de la deuxième part ait au moins
trois voisins auxiliaires dans la première. Soient
\(x,y\) deux extrémités utilisables de parts opposées.
Si \(z\ne y\), on choisit \(c\ne x\) parmi les
au moins trois voisins communs de \(z,y\), puis
un voisin auxiliaire \(d\) de \(z\), distinct
de \(x,c\). On forme le chemin de deux, quatre,
six ou huit arêtes de \(x\) à \(d\) avec des
auxiliaires qui évitent \(c\), en réservant
\(z,y\) dans l’autre part. La première liste
de voisins communs en offre au moins trois et les
listes internes au moins six. Le segment \(d,z,c,y\)
donne les longueurs cinq, sept, neuf et onze.
Si \(z=y\), on choisit un voisin auxiliaire
\(d\ne x\) de \(y\), et on prend un chemin
de quatre, six, huit ou dix arêtes de \(x\) à
\(d\) qui évite \(y\), puis l’arête \(dy\).

Ces longueurs empêchent deux sommets utilisables
de parts opposées de toucher le même pentagone.
S’il y a au moins deux arêtes entre les pentagones,
elles les empêchent aussi de toucher des pentagones
différents. En effet, on peut choisir une arête
dont au moins une extrémité diffère de l’ancre
correspondante. On choisit un arc impair d’un
côté et un arc pair de l’autre, de somme au plus
cinq. Si les deux distances sur les cycles sont
deux, on prend trois et deux. Si une distance est
un, on prend un et l’arc pair de l’autre côté.
Si une ancre est l’extrémité de l’arête, son arc
est vide et l’autre est impair. Le retour
extérieur est ainsi pair et se complète en
\(C_{13}\) avec l’une des longueurs cinq, sept
ou neuf.

Le contrôle borne les défauts incidents aux
non-auxiliaires, en tenant compte de ceux qui
sont inutilisables. Il ne compte deux fois que
les paires entre les deux groupes de non-auxiliaires.
Les défauts disponibles entre auxiliaires sont
donc bornés par la différence. Si elle est
strictement inférieure à \((|H_A|-2)|H_B|\),
où \(H_A,H_B\) sont les groupes d’auxiliaires,
alors il existe un \(z\) avec trois voisins
auxiliaires comme ci-dessus. On utilise les
plafonds correspondants pour zéro, une ou au
moins deux arêtes entre pentagones.

## Les six profils limites

Le contrôle ne laisse que les restes \(17+20\) ou
\(18+19\), avec au plus un défaut et au plus une
arête entre les pentagones. Tous les sommets du
reste admettent les chemins prescrits ci-dessus.
Pour atteindre 389 arêtes, chaque pentagone reçoit
plus de deux attaches du reste, sinon même l’autre
coupe, d’au plus 20 arêtes, ne suffit pas. Les
attaches du reste à chaque pentagone utilisent donc
une seule ancre, puisqu’au moins deux sommets
du reste y sont attachés et que les chemins de
huit et dix arêtes sont disponibles dans leur part.

Sans arête entre pentagones, cette ancre est
un point d’articulation. Avec une seule arête
entre eux, ses deux extrémités doivent différer
des ancres respectives, toujours par 2-connexité.
On choisit deux sommets distincts du reste,
un attaché à chaque pentagone. S’ils sont dans
la même part, l’arête entre pentagones et les
arcs pairs se complètent avec un chemin pair
du reste. S’ils sont dans des parts opposées,
on utilise un arc impair et un arc pair et
on complète avec un chemin impair du reste,
comme ci-dessus. Dans les deux cas on obtient
\(C_{13}\). Les autres profils ont au plus
388 arêtes. Il reste quatorze couples, dont
douze de maille trois et deux de maille cinq
aux ordres 48 et 49.
