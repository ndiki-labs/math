# La clique de taille dix et les cycles impairs disjoints dans \(C_{13}\)

Le bloc \(B\) de la couleur la plus dense est 2-connexe,
vérifie \(\alpha(B)\le20\) et porte au moins
\(392-\binom{50-b}{2}\) arêtes à son ordre \(b\). On
reprend les [19 couples](C13-CLIQUE11-ET-PENTAGONE.md).
Le [contrôle entier](verifier-c13-clique10-cycles.py)
vérifie les comparaisons des deux arguments.

## Exclure la clique de taille dix

Supposons que le bloc contienne une clique \(K\) de
taille dix et posons \(R=B-K\), \(r=|R|\).
Un sommet attaché possède au moins une ancre dans \(K\).
Un sommet multiple en possède au moins deux.
Deux sommets attachés sont dits incompatibles s’ils
peuvent choisir des ancres distinctes. Aucun chemin
dans \(R\) de 2 à 10 arêtes ne peut joindre une telle
paire. Ses deux attaches et un chemin de \(11-p\)
arêtes dans \(K\) fermeraient \(C_{13}\).
De plus, tout sommet de \(R\) voit au plus neuf
sommets de \(K\) puisque \(K_{11}\) est exclu.

**Si aucun chemin d’au moins deux arêtes ne joint une
paire incompatible**, considérons une composante de
\(R\) d’au moins trois sommets. La 2-connexité de \(B\)
impose deux sommets attachés et deux ancres dans \(K\).
On peut donc choisir une paire incompatible \(x,y\).
Leur arête est un pont, puisque tout autre chemin
entre eux aurait au moins deux arêtes. Si chacun des
deux côtés du pont possédait une autre attache,
l’attache côté \(x\) aurait nécessairement la seule
ancre de \(y\), et l’attache côté \(y\) la seule
ancre de \(x\). On obtiendrait une paire incompatible
à distance au moins trois. L’un des côtés n’a donc
aucune autre attache et doit être le singleton
\(\{y\}\), faute de quoi retirer \(y\) déconnecterait
\(B\). Les autres sommets attachés du côté de \(x\)
ont ainsi la même ancre unique que \(y\).
Ils sont tous incompatibles avec \(x\) et leurs
arêtes vers \(x\) sont des ponts.

Chaque composante de \(R-x\) issue de cette
composante doit contenir un sommet attaché, faute
de quoi \(B-x\) serait déconnecté. Elle ne peut
en contenir deux, car leurs arêtes vers \(x\)
donneraient un chemin de longueur au moins deux
de \(x\) à l’un d’eux. Si la composante contenait
un sommet non attaché, son unique sommet attaché
serait un point d’articulation de \(B\). La
composante initiale de \(R\) est donc une étoile.
Pour \(v\) sommets, elle contribue au plus
\(2(v-1)+9\) arêtes intérieures ou dirigées vers \(K\).

Parmi les composantes d’ordre deux, au plus une
peut avoir quatre ancres ou plus à chaque
extrémité. Deux telles arêtes de \(R\) donneraient
deux oreilles de longueur trois à quatre ancres
distinctes, choisies successivement. On les
joint par une arête et un chemin de longueur six
sur neuf sommets distincts de \(K\), ce qui
donne \(C_{13}\). Les autres composantes d’ordre
deux contribuent au plus \(1+9+3=13\) arêtes,
et un isolé contribue au plus neuf. Pour chaque
composante \(L\) non exceptionnelle, ces budgets
sont au plus \(5|L|+4\alpha(L)\). La composante
exceptionnelle ajoute au plus cinq au budget.
Ainsi \(e(B)\le45+5r+80+5\).

**S’il existe un chemin d’au moins deux arêtes
entre sommets incompatibles**, prenons-en un
plus court \(P\), de longueur \(p\ge11\). Il
n’a de corde éventuelle qu’entre ses extrémités.
Les positions 2 à \(p-2\) ne sont pas attachées.
Seules ses extrémités peuvent être multiples,
puisqu’une position interne multiple serait
incompatible avec l’extrémité qu’elle peut
rejoindre en 2 à \(p-1\) arêtes.

Chaque sommet de \(R\) a au plus un voisin
multiple, par l’interdiction d’un chemin de
deux arêtes entre multiples. Les positions 2 à
\(p-2\) n’en ont aucun. En effet un multiple
extérieur à \(P\) adjacent à une position interne
serait relié à l’extrémité la plus proche en
2 à \(p-1\) arêtes. Un multiple sur \(P\) ne
peut toucher ces positions sans créer une corde.
Notons \(j\) le nombre d’extrémités multiples,
\(h\) celui des multiples hors du chemin et
\(\ell=r-p-1-h\) le nombre des autres sommets
hors du chemin. Le budget d’attaches à \(K\) est
\(r-p+3+8(h+j)\). Le nombre d’arêtes incidentes
aux multiples dans \(R\) est au plus \(r-p+3\).

Après retrait des multiples, le chemin porte au
plus \(p-j+1\) arêtes. Chaque autre sommet a au
plus trois voisins sur \(P\) par minimalité.
Lorsque \(j=2\), un sommet attaché hors de \(P\)
ne peut toucher une position interne, puisqu’il
atteindrait une extrémité multiple par un chemin
plus court. Dans ce cas ses arêtes vers \(K\) et
vers \(P\) privé de ses deux extrémités en totalisent
au plus trois, au lieu de quatre dans le compte
séparé. Pour \(f(\ell)=\operatorname{ex}(\ell,C_{13})\),
il vient
\[
e(B)\le 10r-55+7j+f(\ell)-(5+\mathbf 1_{j=2})\ell.
\]
Les deux plafonds sont stricts à tous les ordres
38 à 49. Le plus petit écart est \(389<392\) à
l’ordre 49.
[Nombre extrémal de Füredi–Gunderson](https://arxiv.org/pdf/1310.6766#page=3)

## Compter conjointement les cycles impairs retirés

Dans la branche de maille 5, supprimons un plus
court cycle impair à chaque étape, jusqu’au
reste biparti. Entre un cycle de longueur \(a\)
retiré plus tôt et un cycle de longueur \(b\)
retiré plus tard, \(a\le b\), chaque sommet du
second voit au plus deux sommets du premier.
L’absence de triangle impose aussi au plus
\(\lfloor b/2\rfloor\) voisins par sommet du
premier. On comptabilise la borne
\(\min(2b,a\lfloor b/2\rfloor)\).

Pour deux pentagones, une coupe à dix arêtes
associe chaque sommet du second aux deux voisins
d’un sommet du premier. Les classes associées
sont adjacentes autour du premier pentagone
pour deux sommets consécutifs du second, car
leurs voisinages sont disjoints. La marche
fermée de cinq pas sur le pentagone va dans
un seul sens. Les deux pentagones sont donc
alignés classe par classe. Si un pentagone
avait deux coupes pleines vers deux pentagones
disjoints entre eux, on pourrait remplacer
ses arêtes \(01,23\) par deux chemins de trois
arêtes via le premier, et \(12,34\) par deux
autres via le second. Chacun utilise deux
sommets distincts du pentagone correspondant et
les quatre chemins ont des intérieurs disjoints.
Le cycle ainsi allongé aurait treize arêtes.
Les coupes pleines forment donc un couplage.
Entre \(t\) pentagones, on économise au moins
\(\binom t2-\lfloor t/2\rfloor\) arêtes.

On reprend les [bornes de degrés et de stables
sur le biparti terminal](C13-MAILLES7-5-COUPES.md)
quand les deux côtés permettent les chemins
prescrits. Sinon le calcul conserve simplement
la borne de deux attaches par sommet vers chaque
cycle. Les suites d’ordres des cycles et les
tailles des deux côtés suffisent au contrôle.
Pour les couples qui restent, la longueur du
deuxième cycle est dans les ensembles suivants.

| Ordre du bloc | Longueurs du deuxième cycle |
| --- | --- |
| 43 à 46 | \(5\) |
| 47 et 48 | \(5,7\) |
| 49 | \(5,7,9\) |

À l’ordre 43, chaque suite admise exige au moins
quatre pentagones disjoints. La preuve de
\(C_{13}\) reste ouverte dans les 19 couples.
