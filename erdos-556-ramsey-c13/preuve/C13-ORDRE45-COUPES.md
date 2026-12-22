# Exclure la maille cinq à l’ordre 45

Le bloc de maille impaire cinq devrait avoir au moins
382 arêtes. Comme aux ordres précédents, le retrait
d’un seul pentagone laisse encore un cycle impair.
On retire successivement un plus court cycle impair
et on borne le budget du reste biparti. [Cas d’un seul pentagone](C13-CLIQUE11-ET-PENTAGONE.md#le-reste-après-un-pentagone)

## Deux coupes de neuf arêtes

Chaque côté d’une coupe entre deux pentagones a degré
au plus deux dans la coupe. Si la coupe a au moins neuf
arêtes, au moins quatre sommets sont doublement attachés
de chaque côté. Pour toute arête du premier pentagone
entre deux de ces sommets, on choisit des ancres à
distance deux sur le second. L’arc de trois arêtes
entre les ancres donne une oreille de cinq arêtes qui
remplace l’arête du premier pentagone.

S’il y avait deux telles coupes incidentes au même
pentagone, on pourrait choisir deux arêtes distinctes
à y remplacer. Chacune des coupes donne au moins
trois choix, et les intérieurs des oreilles sont
disjoints. Le cycle obtenu aurait \(5+4+4=13\) arêtes.
Les coupes d’au moins neuf arêtes forment donc un
couplage. Entre \(t\) pentagones, le nombre d’arêtes
dans les coupes est au plus
\[
8\binom t2+2\lfloor t/2\rfloor .
\]

## Chemins entre les sommets les moins déficitaires

Pour une part de taille \(a\) du reste biparti, face
à une part de taille \(b\), soit \(D\) le nombre de
défauts total de la coupe. Les cinq sommets de la
première part qui manquent le moins de voisins en
manquent chacun au plus \(v=\lfloor D/(a-4)\rfloor\).
L’un d’entre eux en manque au plus \(u=\lfloor D/a\rfloor\).
Lorsque \(b-2v\ge3\) et \(b-v-u\ge4\), on les ordonne
avec n’importe quelles extrémités prescrites parmi
les cinq. Les listes de voisins communs de paires
successives ont toutes au moins trois éléments,
et une liste au moins quatre. On choisit quatre
voisins distincts en laissant pour la fin une liste
d’au moins quatre éléments. Pour les chemins de
deux, quatre ou six arêtes, trois éléments par liste
suffisent en se restreignant aux sommets nécessaires.

Pour un cycle retiré d’ordre \(g\in\{5,7,9,11\}\),
deux sommets doublement attachés ont une paire d’ancres
non consécutives et distinctes. En effet, l’intersection
des voisinages fermés des deux ancres du premier
sommet contient au plus un sommet. L’arc impair entre
les ancres choisies a de trois à neuf arêtes. Deux
attaches et un chemin de deux, quatre, six ou huit
arêtes dans le reste biparti complètent \(C_{13}\).
Il y a donc au plus un sommet doublement attaché parmi
les cinq. Sur chaque part, le contrôle retient la plus forte
économie entre ce compte et celui des [sommets de faible déficit](C13-ORDRE44-CHEMINS.md#deux-doubles-attaches-suffisent).

Dans le profil \(10+10\) avec six sommets écartés sur
chaque part et \(D\le27\), les six écartés coûtent au
moins 24 défauts sur leur part. Les quatre autres
en portent au plus trois au total. On choisit un
cinquième sommet qui manque au plus quatre voisins.
Deux paires au plus le touchent dans l’ordre choisi.
Chacune a au moins trois voisins communs, et toutes
les autres ont au moins sept choix. On obtient les
quatre longueurs entre toute paire des quatre sommets
gardés, soit une économie d’au moins trois attaches
par cycle sur chaque part.

## Le reste après deux pentagones

Le [contrôle entier](verifier-c13-ordre45-coupes.py)
plafonne les suites à 368 arêtes, sauf celle de deux
pentagones. Dans celle-ci, les deux côtés du reste
biparti ont de 15 à 20 sommets et \(D\le26\). Appelons
bons les sommets qui manquent au plus quatre voisins.
Chaque part a au moins dix bons sommets. Entre deux
bons sommets de parts opposées, on peut choisir une
liste de quatre, cinq ou six bons sommets de la
première part, en partant du premier sommet et en
finissant par un voisin du second. Chaque paire
successive partage au moins sept voisins. En choisissant
des voisins distincts et en évitant la seconde
extrémité, on construit des chemins de sept, neuf et
onze arêtes. Pour deux bons sommets de même part, le
même comptage donne le chemin de huit arêtes.

Vers un pentagone, deux bons sommets de parts
opposées ne peuvent donc être tous deux attachés.
En effet, les longueurs sept, neuf et onze et
l’arc pair du pentagone donnent le cycle interdit.
Dans la seule part où des bons sommets s’attachent,
au plus un est doublement attaché. Si les deux parts
ont \(p,q\) mauvais sommets, leurs défauts coûtent au
moins \(\max(5p,5q,5(p+q)-pq)\). Pour chaque pentagone,
la coupe a au plus \(\max(a-p,b-q)+1+2(p+q)\) arêtes.
Le contrôle donne ainsi 369 arêtes au total, sous le
plancher de 382. Les ordres de maille cinq encore
ouverts sont 46 à 49.
