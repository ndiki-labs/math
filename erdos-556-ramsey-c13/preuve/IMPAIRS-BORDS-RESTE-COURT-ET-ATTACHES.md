# Doubles attaches de C13

## Deux attaches au plus court cycle impair de \(C_{13}\)

On conserve les [couples ordre–maille](IMPAIRS-BLOC2-GAINS-STRUCTURELS.md)
et notons \(z_i\) les sommets d’un plus court cycle bleu impair
\(Z\), d’ordre \(g\in\{5,7,9,11\}\). Un sommet extérieur ayant
deux attaches doit les avoir aux deux voisins \(z_{i-1},z_{i+1}\)
d’un sommet \(z_i\). En effet, joindre les deux attaches par
l’arc impair de \(Z\) ne peut donner un cycle impair plus court.
L’arc pair complémentaire a donc longueur au plus deux.

Supposons adjacents deux sommets extérieurs à deux attaches.
Ils ne peuvent partager une attache, car cela donnerait un triangle.
Pour chacune des quatre paires d’attaches, l’arc pair de \(Z\)
fermé par le chemin extérieur de trois arêtes donne un cycle
impair. L’arc impair complémentaire a donc au plus trois arêtes.
En notant \(d\) la différence entre les indices des deux sommets
centraux, \(d\), \(d-2\) et \(d+2\) doivent appartenir à
\(\{\pm1,\pm3\}\) modulo \(g\). Pour les quatre mailles, cela
impose \(d=\pm1\) modulo \(g\), car \(5\) n’est congru à aucun
des quatre résidus admissibles. Un sommet extérieur est ainsi
rattaché à la classe de son sommet central. Le graphe des
classes sur le cycle et ces sommets n’a d’arêtes qu’entre
classes voisines.

À la maille 11, une arête entre deux sommets à deux attaches
permettrait de remplacer l’arête entre leurs sommets centraux
par un chemin bleu de trois arêtes, donnant \(C_{13}\).
Les sommets à deux attaches forment donc un stable
de taille au plus 20. À l’ordre 46, les 35 sommets extérieurs
envoient au plus \(35+20\) arêtes vers \(Z\). Entre eux il y a
au plus \(\lfloor35^2/4\rfloor=306\) arêtes, ce qui donne
\(e(B)\le11+55+306=372<386\). Le couple \((46,11)\) est exclu.

À l’ordre 47, notons \(L\) le graphe bleu des 36 sommets
extérieurs à \(Z\), et \(X\) ceux d’entre eux qui ont deux
attaches. Le budget donne \(e(L)\ge389-11-36-20=322\) et
\(|X|\ge389-11-36-324=18\). Si \(L\) était non biparti, son
plus court cycle impair aurait longueur \(h\ge11\).
Le même argument d’attaches et la borne de Mantel sur les
sommets restants donneraient
\[
e(L)\le 72-h+\left\lfloor(36-h)^2/4\right\rfloor
       \le 61+156=217.
\]
Ainsi \(L\) est biparti, avec deux côtés \(A,B'\) d’au moins
17 sommets et au plus deux défauts dans leur coupe. Le stable
\(X\) est tout entier d’un même côté, disons \(A\), car le
partager en deux parties non vides coûterait au moins
\(|X|-1\ge17\) défauts. Si aucun sommet de \(B'\) ne touchait
\(Z\), la coupe vers \(Z\) aurait au plus \(2|A|\le38\) arêtes,
et \(e(B)\le11+324+38<389\).

Prenons donc un sommet \(y\in B'\) attaché à \(Z\), et un
voisin \(x\in X\), qui existe puisque la coupe manque au plus
deux arêtes. On fixe une ancre de chacun. Elles sont distinctes
faute de triangle. L’arête \(xy\) et les deux attaches forment
un détour de trois arêtes, donc l’arc impair entre les ancres
a une ou trois arêtes. Dans le premier cas, le détour et l’arc
pair de longueur dix ferment \(C_{13}\). Dans le second cas,
on remplace \(xy\) par un chemin de trois arêtes dans la coupe
\(A,B'\). On choisit un autre voisin de \(x\) dans \(B'\) et
un voisin commun de ce sommet et de \(y\) dans \(A-\{x\}\).
Le détour mesure alors cinq arêtes et l’arc pair en mesure
huit. Le couple \((47,11)\) est donc également exclu.

Le raccord à \(C_{13}\) dans les autres couples reste ouvert.
