# Regrouper les attaches pour les coupes extrêmes

Après [l’exclusion des coupes intermédiaires](C13-ORDRE49-DERNIERS-COUPLES-INTERMEDIAIRES.md),
44 profils à deux pentagones restent ouverts. Les plafonds
déjà disponibles laissent seulement les coupes \(c=1,9,10\).
On appelle bon un sommet du reste qui voit au moins deux
sommets utilisables, simple un sommet qui en voit un seul,
et nul un sommet qui n’en voit aucun. Les seuils de degré des
utilisables sont choisis séparément pour les deux parts.
Les budgets de défauts pour ces trois classes restent ceux
de la preuve des coupes intermédiaires.

## Neuf ou dix arêtes entre les pentagones

Le [noyau des coupes fortes](C13-ORDRE49-DEUX-PENTAGONES-ANCRES.md#au-moins-neuf-arêtes-entre-les-pentagones)
donne un chemin de 6 et un chemin de 7 arêtes entre toute
paire d’ancres distinctes. On ne demande plus de longs
auxiliaires. On choisit les seuils d’utilisabilité pour que
deux utilisables d’une même part aient au moins trois voisins
communs, et qu’il reste au moins trois utilisables par part.

Deux bons sommets de la même part se relient par quatre
arêtes, en choisissant des voisins utilisables distincts,
puis un voisin commun qui évite les extrémités. Il en est
de même d’un bon et d’un simple, ou de deux simples dont
les uniques voisins utilisables sont distincts.

Pour deux bons de parts opposées, la preuve des
[chemins par voisins utilisables](C13-ORDRE49-DERNIERS-COUPLES-INTERMEDIAIRES.md#voisins-utilisables-pour-dle102)
donne un chemin de cinq arêtes. Si l’extrémité de la part
d’arrivée est utilisable, il suffit d’un seul auxiliaire,
qui peut être un troisième utilisable. Sinon, on prend un
utilisable \(v\) dans sa part opposée. Le coût en défauts
garantit que \(v\) a un voisin utilisable dans l’autre part.
On joint deux utilisables de cette dernière part par deux
arêtes, en évitant les deux sommets réservés. Les trois
arêtes d’extrémité donnent la longueur cinq. On choisit
l’orientation où le seuil d’utilisabilité garantit
l’existence du voisin de \(v\).

Deux bons qui s’attachent utilisent donc une ancre commune,
y compris s’ils viennent de parts opposées. Lorsque les
deux parts portent des attaches de bons, tous les bons et
simples qui s’attachent utilisent cette ancre. Leur nombre
est au plus 20, car le voisinage de l’ancre est stable.
Lorsque les bons d’une seule part s’attachent, on borne
leurs attaches et celles des simples de cette part par le
maximum de quatre et du nombre de sommets non nuls, comme
dans le cas intermédiaire.

Dans une part, groupons les simples par leur unique voisin
utilisable. Si un simple a au moins deux attaches, aucun
simple d’un autre groupe ne s’attache au noyau. Sinon deux
simples de groupes distincts et deux ancres différentes
fermeraient le cycle. Si les simples ont tous au plus une
attache, leur contribution est au plus leur nombre. Un
groupe a taille au plus \(a-\ell_B\) dans \(A\), car un autre
utilisable de \(B\), de degré au moins \(\ell_B\), évite
tout ce groupe. On prend le maximum du nombre de simples et
du quadruple de cette taille, en gardant aussi le plafond
brut. La borne symétrique vaut dans \(B\).

## Une arête entre les pentagones

On reprend ici les seuils avec six auxiliaires par part. Ils
garantissent les chemins pairs de 6, 8 et 10 arêtes et les
chemins impairs de 5 à 11, par les mêmes constructions.
Les bons qui s’attachent à un pentagone sont tous dans une
même part. Dès que deux sommets différents de cette part
s’attachent au même pentagone, toutes leurs attaches y ont
une seule ancre. Un simple dans la même part suit la même
règle. S’il n’y a qu’un seul bon qui s’attache à ce pentagone
avec deux ancres, aucun simple de sa part ne peut s’y attacher.

On écarte les parts d’au moins 18 bons et le cas où les deux
en ont 17 par le [compte des stables pour les coupes faibles](C13-ORDRE49-DEUX-PENTAGONES-ANCRES.md#au-plus-une-arête-entre-les-pentagones).
S’il reste une part à 17 bons, chacun des deux pentagones
donne au plus deux arêtes vers les bons et on conserve ce
plafond global de quatre. Sinon, deux bons distincts d’une
même part ne peuvent s’attacher à des pentagones différents.
On ferme via l’unique arête de coupe et un chemin pair de
longueur 6, 8 ou 10, selon les longueurs des deux arcs. Si les
deux pentagones reçoivent des attaches de bons d’une même
part, elles proviennent donc d’un seul sommet, avec un
plafond de quatre et sans attache de simples de cette part.

On budgète les quatre attaches possibles par sommet non bon.
Pour chaque pentagone qui reçoit des bons, on remplace les
attaches brutes des simples de la part concernée par le
plafond commun aux bons et aux simples. Si les deux
pentagones reçoivent des bons de parts différentes, on
applique les deux remplacements. Le maximum des cas couvre
aussi un seul pentagone touché par les bons.

Le [contrôle des effectifs](verifier-c13-49-coupes-extremes.py)
écarte 71 couples \((D,c)\) au plafond de 391 arêtes. Il
reste 13 des 44 profils à deux pentagones. Les 91 profils à
trois pentagones et les douze couples de maille trois sont
toujours ouverts.
