# Borner les deux pentagones par leurs ancres

On reprend les 57 lignes à deux pentagones \(P,Q\) laissées
par les [fenêtres de quatre positions](C13-ORDRE49-QUATRE-POSITIONS.md).
Le reste \(R\) a les parts \(A,B\) de tailles 19 et 20.
On traite le nombre \(c\) d’arêtes entre \(P,Q\) par deux
renforcements complémentaires.

## Au plus une arête entre les pentagones

On reprend les [bons sommets et leurs chemins prescrits](C13-ORDRE49-CHEMINS-ET-STABLES.md#chemins-depuis-les-deux-parts-du-reste).
Les bons sommets qui touchent un pentagone ne viennent que
d’une part de \(R\). Quand il y a trois attaches ou plus,
elles ont une même ancre. Dans tous les cas, au moins trois
sommets du pentagone évitent les bons sommets de chaque part.

Un ensemble de trois sommets de \(C_5\) contient deux
sommets indépendants. Dans un ensemble de quatre ou cinq
sommets du pentagone, on peut choisir cette paire en
évitant une extrémité prescrite. Lorsque \(c\le1\),
si au moins l’un des pentagones laisse quatre sommets
libres vers une part, les deux paires indépendantes
se combinent en un stable de quatre en évitant, dans
ce pentagone, l’extrémité de l’unique arête éventuelle.
Si les pentagones laissent seulement trois sommets
chacun, on obtient toujours un stable d’au moins trois.

Par conséquent, si une part a 17 bons sommets, chaque
pentagone doit avoir exactement deux ancres vers eux.
Il donne alors au plus deux attaches à l’ensemble
des bons sommets des deux parts. Avoir 17 bons sommets
dans chacune des deux parts est impossible, puisque
le premier pentagone devrait s’attacher aux deux.
Avec 18 bons sommets ou plus dans une part, le stable
induit dépasse 20. On couple cette correction au
budget des défauts des mauvais sommets.

## Au moins neuf arêtes entre les pentagones

Pour \(c=9\), un unique sommet de \(P\) est simple
vers \(Q\). Nommons-le \(p_0\). En parcourant les
quatre autres sommets \(p_1,\ldots,p_4\), on code
chaque paire d’ancres dans \(Q\) par son milieu
\(q_i\). Deux sommets consécutifs de \(P\) ont des
paires disjointes, ce qui équivaut à des milieux
consécutifs sur \(Q\). Après permutation cyclique
de \(Q\) et renversement éventuel de l’un ou l’autre
pentagone, les marches de trois pas donnent trois
suites de milieux, \(0,1,2,3\), \(0,1,0,1\) et
\(0,1,0,4\). En excluant les ancres des deux voisins
de \(p_0\), le budget de degré donne respectivement
\(q_0\) ou \(q_3\), \(q_3\) et \(q_2\). Dans la
première suite, le renversement simultané
\(p_i\mapsto p_{5-i}\) pour \(i>0\) et
\(q_i\mapsto q_{3-i}\) échange les deux choix.
Pour \(c=10\), supprimer une seule arête ramène à
\(c=9\) sur les mêmes dix sommets.

Dans chacune des trois formes, toute paire distincte
des dix sommets est reliée par des chemins simples
de 6, 7 et 9 arêtes. Les
[témoins explicites](certificat-c13-coeurs-neuf-chemins.json)
sont vérifiés arête par arête. On utilisera ces longueurs
avec des chemins du reste de 5, 4 et 2 arêtes.

Appelons un sommet utilisable s’il atteint un seuil de
degré \(\ell\) choisi dans sa part. Un sommet \(x\) de
degré \(d\) dans une part de taille \(a\), face à la
part de taille \(b\), doit voir au moins deux sommets
utilisables si
\[
D<b-d+(d-1)(a-\ell+1).
\]
Sinon ses \(d-1\) voisins non utilisables coûtent
chacun au moins \(a-\ell+1\) défauts, qui ne recoupent
pas les \(b-d\) défauts de \(x\). Les bons sommets sont
ceux dont le degré garantit cette propriété.

Pour deux bons sommets d’une même part, on choisit
deux voisins utilisables distincts. Ils partagent au
moins trois voisins dans la première part par les
seuils choisis. Après retrait des extrémités, on relie
donc les deux bons sommets par quatre arêtes.
Pour deux bons sommets de parts opposées, on choisit
leur voisin utilisable respectif \(x,y\) distinct de
l’autre extrémité. S’il n’y a aucune arête entre les
voisins encore disponibles de \(x,y\), le rectangle
vide et leurs défauts propres coûtent au moins
\[
(\ell_A-2)(\ell_B-2)+(b-\ell_A)+(a-\ell_B)-1 .
\]
Pour cette inégalité, on remplace les degrés réels
par leurs minima. Le produit moins les deux degrés
est croissant dans chaque degré ici. La soustraction
d’une arête couvre l’éventuel défaut \(xy\) compté
deux fois. Si le seuil dépasse \(D\), les deux bons
sommets sont reliés par cinq arêtes.

Deux bons sommets d’une même part ne peuvent donc
s’attacher à des ancres distinctes du noyau de dix
sommets. Si le retour transversal existe, la même
contrainte vaut entre les deux parts. Lorsque les
bons sommets qui s’attachent sont au moins deux, ils
se partagent une seule ancre. L’ensemble des voisins
de cette ancre est stable et contient au plus vingt
sommets. Un seul bon sommet peut envoyer au plus
quatre attaches.

Le [vérificateur](verifier-c13-49-deux-pentagones-ancres.py)
couple ces plafonds avec les fenêtres et les budgets
précédents, pour chaque taille de coupe. Sept lignes
passent au plus à 391 arêtes. Il en reste 50 à deux
pentagones et 91 à trois.
