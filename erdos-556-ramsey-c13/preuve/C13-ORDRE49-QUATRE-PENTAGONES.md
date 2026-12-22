# Fermer les sept profils à quatre pentagones à l’ordre 49

On reprend les [sept profils](C13-ORDRE49-QUATRE-POSITIONS.md)
à quatre pentagones retirés. On abaisse le plafond des six coupes de 38 à 33 arêtes,
puis on le couple aux fenêtres du reste.

## Une coupe de huit arêtes ou plus

Écrivons \(X,Y,Z\) pour trois pentagones disjoints. Si
\(e(X,Y)\ge8\), au moins trois sommets de \(X\) sont doubles
vers \(Y\). Au plus un sommet de \(X\) n’est voisin d’aucun
de ces doubles sur le pentagone. Si \(e(X,Y)\ge9\), tous
les sommets de \(X\) ont un voisin double.

Lorsque \(e(Y,Z)\ge5\), aucun sommet de \(X\) voisin d’un
double vers \(Y\) ne s’attache à \(Z\), par
[l’oreille de neuf arêtes](C13-ORDRE49-TRIANGLES-DE-COUPES.md#une-oreille-à-travers-deux-autres-pentagones).
Lorsque \(e(Y,Z)=4\), ces sommets de \(X\) ne peuvent
s’attacher qu’à une même ancre \(r\) de \(Z\), si l’un au
moins s’y attache. En effet, pour chaque attache admissible,
les quatre arêtes de \(Y,Z\) sont couvertes par \(r\) et
le milieu \(q\) de la paire d’ancres du double dans \(Y\).
Deux telles couvertures de deux sommets doivent être
identiques. Si elles partagent une seule extrémité, les
quatre arêtes devraient toucher cette extrémité, de degré
au plus deux dans la coupe. Si elles n’en partagent aucune,
l’intersection ne peut contenir que deux arêtes.

Ainsi, si \(e(X,Y)=8\), alors \(e(X,Z)+e(Y,Z)\le8\).
Si une des deux coupes a au moins cinq arêtes, l’autre
n’en a au plus que deux, et la première en a au plus six
par le [critère des deux oreilles](C13-ORDRE46-COUPLAGE.md#les-coupes-à-sept-et-huit-arêtes).
Sinon, chacune en a au plus quatre. Si \(e(X,Y)\ge9\),
la somme vaut au plus six. Une coupe d’au moins cinq
force l’autre à zéro. Une coupe de quatre force l’autre
à au plus deux, puisqu’il n’y a aucun sommet exceptionnel.
Si la plus forte des six coupes vaut huit, retirer son
couple donne un plafond \(8+8+8+8=32\). Si elle vaut au
moins neuf, le plafond est \(10+6+6+10=32\).

## Deux faits pour les coupes de sept arêtes

Une coupe de sept arêtes dont les deux doubles de \(X\)
sont non consécutifs et dont les trois autres sommets
sont simples rend au moins deux arêtes de \(X\) utilisables
pour une oreille de cinq arêtes dans \(Y\).
Plaçons les doubles en \(0,2\) et notons \(r_0,r_2\) leurs
milieux dans \(Y\). L’ancre du simple \(1\) doit différer
de toutes les ancres de ses deux voisins doubles.
Si elle est distincte de \(r_0,r_2\), les deux arêtes
incidentes à \(1\) sont utilisables. Si elle égale les
deux milieux, les deux autres simples, en \(3,4\), ont
des ancres distinctes. Si un seul des raccords \(2,3\)
et \(4,0\) est utilisable, les deux ancres simples
en \(3,4\) sont à distance deux et rendent leur arête
utilisable aussi. En effet, une ancre différente du
milieu et des deux ancres du double est à distance
deux du milieu sur un pentagone. Enfin, si l’ancre de
\(1\) égale exactement un des milieux, une arête incidente
à \(1\) est utilisable. Si \(2,3\) et \(4,0\) ne le
sont pas, les ancres de \(3,4\) sont les deux milieux.
Le milieu qui ancre \(1\) évite les deux ancres de
l’autre double et diffère de son milieu, donc les
ancres de \(3,4\) sont à distance deux.

Il suit que deux coupes de sept arêtes incidentes au
même pentagone imposent une troisième coupe d’au plus
une arête. Si elle avait au moins deux arêtes,
[l’interdiction double–double](C13-ORDRE49-COUPES-MIXTES.md#deux-coupes-incidentes-de-sept-arêtes-ou-de-huit-et-six)
imposerait les mêmes deux doubles non consécutifs pour
les deux coupes incidentes. Chacune offrirait deux
arêtes utilisables. Deux oreilles sur des arêtes
distinctes du pentagone donnent \(5+4+4=13\).

Dans un triangle de coupes \(e(X,Y)=7\), \(e(X,Z)=6\)
et \(e(Y,Z)=4\), la règle des quatre arêtes donne au
plus deux attaches \(X,Z\) issues de sommets voisins
d’un double vers \(Y\). Il faut donc au moins deux
sommets de \(X\) non voisins des doubles vers \(Y\).
Ce sont exactement deux doubles non consécutifs de
la coupe \(X,Y\), et ils sont tous deux doubles aussi
vers \(Z\). Les deux autres attaches \(X,Z\) viennent
de deux simples de \(X\) vers une même ancre \(r\)
de \(Z\). Les positions \(3,4\) étant adjacentes, ces
deux simples incluent le milieu \(x_m\) des doubles.
La coupe \(X,Z\) ne peut rendre une arête utilisable
dans \(X\), puisque \(X,Y\) en fournit deux.
Les arêtes du milieu \(x_m\) vers les deux doubles
imposent donc que \(r\) soit le milieu commun de
leurs paires d’ancres dans \(Z\).

## Compter les six coupes

Supposons toutes les coupes d’au plus sept arêtes.
Si aucune n’en a sept, une coupe de six contribue
six, ses deux coupes vers chacun des pentagones
tiers au plus \(6+4=10\), et la dernière au plus
six. Si toutes valent au plus cinq, le plafond est
30. Il reste le cas où une coupe vaut sept. Pour
chacun des tiers, le total de ses deux coupes vers
ce couple vaut au plus dix, par la règle des
triangles chargés et l’interdiction des deux sept
si la troisième coupe dépasse une arête. Atteindre
34 demanderait deux coupes opposées de sept arêtes
et une somme dix vers chaque tiers. En appliquant
la borne depuis chacune des deux coupes de sept,
le tableau des quatre coupes transversales doit
avoir une ligne et une colonne de somme dix à
chaque côté. La seule possibilité est, à permutation
près, \(6,4\) et \(4,6\).

Notons \(XY\) et \(ZT\) les coupes de sept et \(XZ\)
une coupe de six. Appliquons le fait \(7,6,4\) à
\(X,Y,Z\) puis à \(Z,T,X\). Les deux doubles de
\(X,Z\) dans chaque côté coïncident avec ceux de
son autre coupe, et chacun des deux milieux
\(x_m,z_m\) doit être simple dans \(X,Z\). L’ancre
commune des deux simples de \(X\) est \(z_m\), car
elle est le milieu des doubles de \(Z\). Dans
l’autre sens, les deux simples de \(Z\), dont
\(z_m\), sont attachés à \(x_m\). Cela donnerait
deux attaches à \(x_m\), contradiction.

Le plafond des six coupes est donc 33.

## Coupler le plafond aux fenêtres

Soit \(F\) le graphe des quatre pentagones, avec une
arête pour chaque coupe d’au moins deux arêtes. On
reprend le défaut \(\Delta=\max_D(|D|-|N_F(D)|)\) et
les [fenêtres disjointes](C13-ORDRE48-SUITES.md#supports-dattaches-sur-les-fenêtres).
Si \(\Delta=0\), un triplet \(4+4\) économise huit
attaches et une paire courte en économise quatre.
Les chemins garantis de 17, 19 ou 20 sommets contiennent
quatre triplets et au moins une paire courte, disjoints.
On économise au moins 36 attaches et les six coupes
portent au plus 33 arêtes.

Si \(\Delta>0\), \(F\) a au plus trois arêtes.
Quatre arêtes sur quatre sommets contiennent en effet
deux arêtes disjointes. Sinon, les arêtes seraient
deux à deux incidentes et formeraient une étoile
ou un triangle, de taille au plus trois. Les deux
arêtes disjointes induiraient une permutation des
quatre pentagones envoyant chaque \(D\) dans \(N_F(D)\).
Il y a donc au plus trois coupes non faibles.
Si deux coupes portent au moins huit arêtes, elles
sont opposées et la troisième coupe non faible en
porte au plus six. Les trois coupes faibles
apporteraient au plus trois arêtes de plus, d’où
\(10+10+6+3=29\). Avec une seule coupe forte le
plafond vaut au plus \(10+7+7+3=27\), et sans
coupe forte il vaut au plus 24. Les fenêtres gardent
huit paires longues disjointes, chacune économisant
quatre attaches. La somme du budget des coupes et
du budget des attaches reste ainsi au plus
\(2\cdot29\cdot4-3\) dans les deux branches.

En ajoutant les 20 arêtes internes des pentagones
et les arêtes du reste, le
[contrôle entier](verifier-c13-49-quatre-pentagones.py)
trouve au plus 391 arêtes sur les sept profils.
Il reste 148 profils à l’ordre 49, tous à deux ou
trois pentagones.
