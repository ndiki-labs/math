# \(C_{13}\) · Les dix derniers profils du \(K_6\)

On reprend l’oreille de onze arêtes, le
[plafond de quatre attaches supplémentaires](C13-CLIQUE6-EXCEDENT-DES-ATTACHES.md)
et les notations \(M,L\) pour les sommets extérieurs qui
portent respectivement au moins deux attaches, ou au plus
une, vers le \(K_6\). Les deux quantités à coupler sont le
budget du cœur de la coupe \(M,L\) et les chemins que
fournit le côté \(L\) à mesure que ses arêtes augmentent.
Aucun chemin de six à dix arêtes du reste ne joint deux
multiples distincts.

## Préserver toutes les contraintes du cœur à chaque comparaison

On reprend les [composantes marquées et le 3-cœur de la coupe](C13-CLIQUE6-COMPOSANTES-MARQUEES.md).
Dans le cas du cœur vide, on garde ensemble le nombre de
composantes marquées denses et les plafonds des arêtes
internes à \(M\) et de la coupe vers \(L\).

Pour un cœur non vide, on garde aussi son nombre \(c\) de
composantes et son effectif \(l_c\) dans \(L\). On choisit le
triplet de référence d’une composante du cœur. Les données
sur ce triplet, ses voisins marqués et les autres composantes
marquées donnent les plafonds déjà établis de \(e(M)\),
\(e(L)\) et \(e(M,L)\). On conserve le plafond de \(e(L)\)
issu des groupes du cœur au moment où l’on contrôle la
coupe. En particulier la coupe porte au moins \(3l_c\)
arêtes et les retours du cœur retirent au moins \(3c+18r\)
attaches sur \(P\) pour les multiples et \(3l_c\) pour
les autres sommets. Dans chacun des deux ensembles, on
prend le maximum entre ce coût et le coût obtenu par les
[retours de deux à quatre arêtes](C13-CLIQUE6-RETOURS-DANS-LE-RESTE.md).
Cela évite de débiter deux fois une même attache.

## La coupe quand le côté non multiple est dense

Pour \(s\) sommets du côté \(L\), on calcule un plafond
\(F(s)\) lorsque la circonférence est au plus douze.
On alloue \(b-1\) sommets à chaque bloc d’ordre \(b\).
Chaque bloc a au plus le nombre d’arêtes du graphe de
Turán à six parts, car le bloc dense initial ne contient
pas de \(K_7\). Pour \(b\ge13\), on prend en plus le
plafond de Kopylov
\[
\max\left(55+2(b-11),,21+6(b-7)\right).
\]
La somme maximale de ces plafonds sur le budget
\(s-1\) donne \(F(s)\), y compris lorsque le graphe
est déconnecté.
[Kopylov](https://www.mathnet.ru/eng/dan40958)

Si un induit de \(L\) a plus de \(F(s)\) arêtes,
sa circonférence atteint treize. On applique le même
retrait de Brandt–Faudree–Goddard que pour les
[chemins du reste](C13-CLIQUE6-RESTE-ET-CHEMINS-PRESCRITS.md),
avec le plafond \(F(s)\) dans le test de circonférence.
Le retrait paie au plus \(\lfloor(s+1)/3\rfloor\) arêtes
par sommet. Dès que l’induit obtenu est biparti, on nettoie
ses côtés par le [test des défauts](C13-CLIQUE6-RETOURS-DANS-LE-RESTE.md#deux-côtés-du-reste-dense).
Les sommets conservés ont les chemins pairs de deux à dix
arêtes dans un même côté et impairs de trois à onze
arêtes entre côtés.

Si au moins deux multiples touchent ces sommets, ils
doivent tous toucher un seul et même sommet conservé.
En effet, deux voisins distincts dans le même côté donnent
un retour de six arêtes entre deux multiples avec le chemin
de quatre arêtes du biparti. Dans des côtés différents,
le chemin de cinq arêtes donne un retour interdit de sept
arêtes. Si un seul multiple touche les sommets conservés,
ses voisins appartiennent à un seul côté. Deux voisins
sur des côtés différents formeraient avec ce multiple
un \(C_{13}\) via un chemin de onze arêtes dans le biparti.
Ainsi, lorsque \(g\) sommets sont conservés et \(a\)
majore la taille du plus grand côté, on a
\[
e(M,L)\le |M|(|L|-g)+\max(|M|,a).
\]
On conserve le pire arrêt possible du retrait et la pire
répartition des côtés au moment d’appliquer cette borne.

## Comparaison finale

Le [vérificateur](verifier-c13-clique6-derniere-coupe.py)
croise les deux plafonds sur la même coupe, avec les
mêmes budgets \(e(M),e(L)\) et le même excédent d’attaches.
Dans les dix profils le plafond maximal vaut 391,
contre 392 arêtes requises. Cela ferme l’ordre 49 de
la branche \(K_6\). Les ordres inférieurs ont été
écartés par les contrôles antérieurs.
