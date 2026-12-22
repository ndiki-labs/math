# Couplage des cycles à l’ordre 48 et de maille cinq

Le bloc 2-connexe à exclure aurait au moins 391 arêtes,
une indépendance au plus 20, et ni triangle ni \(C_{13}\).
Le [reste après un pentagone](C13-CLIQUE11-ET-PENTAGONE.md#le-reste-après-un-pentagone)
est non biparti. On retire des plus courts cycles impairs
jusqu'au reste biparti. Le [contrôle des coupes](verifier-c13-ordre48-couplage.py)
reprend les budgets mixtes et les fenêtres de
[l’ordre 47](C13-ORDRE47-COUPLAGE.md).
Seize suites de longueurs donnent un plafond inférieur
à 391, dont \((5,7)\) avec 389, \((5,9)\) avec 363
et \((5,11)\) avec 362.

## Deux pentagones et peu de défauts dans le reste

Le reste de 38 sommets a des parts \(18+20\) ou
\(19+19\). Si la coupe dans le reste manque au plus
huit ou neuf arêtes respectivement, tous les sommets
sont utilisables pour les chemins de l'ordre 47.
Le contrôle s'assure que chaque part a au moins
six auxiliaires et qu’un auxiliaire a trois voisins
auxiliaires dans l'autre part. On dispose ainsi des
chemins de longueurs paires de deux à dix du même
côté et de cinq, sept, neuf et onze entre côtés.

Si un pentagone reçoit des attaches du reste, elles
débouchent sur la même ancre dès qu’elles viennent
d’au moins deux sommets du reste. Des sommets de
parts opposées ne peuvent toucher le même pentagone,
et deux sommets d’une même part ne peuvent y toucher
deux ancres distinctes. Si un seul sommet du reste
touche le pentagone, ce sommet sépare le pentagone
du reste en l’absence d’autre passage.

S’il n’y a aucune arête entre les deux pentagones,
chaque pentagone qui touche le reste le fait donc
par un point d’articulation. S’il y a au moins deux
arêtes entre eux, les retours de l’ordre 47 empêchent
deux sommets distincts du reste de toucher des
pentagones différents. Alors seul un pentagone touche
le reste, ce qui crée encore une articulation, ou
les deux le touchent par le même sommet du reste.
Dans ce dernier cas ils n’en reçoivent ensemble
qu’au plus quatre arêtes et le bloc a au plus
\(19^2+20+4=385\) arêtes. Le même argument traite
une coupe d’une arête si un seul pentagone touche le
reste ou si les deux y touchent par le même sommet.

Avec une seule arête entre pentagones et au moins
deux sommets du reste qui touchent leur union,
la 2-connexité impose une attache au reste de chaque
pentagone hors de l’extrémité de cette arête. Si
ces deux ensembles de sommets du reste ne permettent
pas de choisir deux sommets distincts, ils sont tous
deux réduits au même sommet \(x\). Toute autre attache
aboutirait alors à l’extrémité de l’arête entre
pentagones. Elle ne peut coexister avec l’attache de
\(x\) à une ancre différente du même pentagone, par
les chemins prescrits. Ainsi seul \(x\) toucherait
l’union des pentagones, en contradiction avec
l’hypothèse de départ sur les attaches.
On conclut par
les retours pairs ou impairs de l’ordre 47.

Le contrôle exclut ainsi 57 lignes de budget à
deux pentagones. Il reste 106 lignes de cette
famille, toutes avec au moins neuf défauts, et onze
autres suites de longueurs. Ces lignes comptent des
budgets admissibles au filtre, indépendamment de
leur réalisabilité. L’ordre 48 reste ouvert.
