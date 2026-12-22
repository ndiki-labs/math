# Quatre positions sur le chemin du reste à deux pentagones

On reprend les [182 lignes](C13-ORDRE49-COUPES-ET-FENETRES.md).
Les résultats ci-dessous s’appliquent uniquement aux 84 lignes
qui retirent deux pentagones \(P,Q\). Le support d’une position
du chemin du reste est l’ensemble des pentagones vers lesquels
elle a deux attaches.

## Distances et taille de la coupe entre les pentagones

Pour deux positions distantes de \(d\), une arête de \(P\) à
\(Q\) forme un \(C_{13}\) si les deux arcs vers les attaches
ont des longueurs qui somment à \(10-d\). Avec les trois types
d’extrémités \(T=\{0,2,3\}\), \(M=\{1,4\}\) et
\(O=\{1,2,3,4\}\) du
[calcul des coupes mixtes](C13-ORDRE49-COUPES-MIXTES.md),
on obtient les exceptions suivantes.

| Distance \(d\) | Types où la somme manque | Arêtes au plus dans ces types |
| ---: | --- | ---: |
| 2 | Au moins une extrémité de type \(T\) | 8 |
| 3 | \(T,T\) ou \(M,M\) | 5 |
| 4, 6 ou 7 | \(M,M\) | 1 |
| 5 ou 8 | \(T,M\) ou \(M,T\) | 4 |

Un type \(T\) désigne deux positions du pentagone et un type
\(M\) un unique milieu. Chaque position a au plus deux arêtes
dans la coupe. Cela donne huit pour les arêtes incidentes aux
types \(T\) de l’un ou de l’autre côté, quatre pour les arêtes
de \(T\) à \(T\) ou touchant l’un des deux milieux, et une
pour la paire des deux milieux. En ajoutant cette dernière
au type \(T,T\), on obtient cinq dans la deuxième ligne.

On dit que deux positions sont incompatibles entre pentagones
quand la coupe dépasse le plafond de leur distance dans ce
tableau. Il est alors impossible que l’une ait \(P\) dans son
support et l’autre \(Q\), ou inversement. À distance huit
ou neuf, leurs supports sont aussi disjoints, par
[l’oreille dans un seul pentagone](C13-ORDRE48-SUITES.md#supports-dattaches-sur-les-fenêtres).

## Fenêtres de quatre positions

Considérons les positions \(0,a,b,9\) d’une fenêtre, avec
\(0<a<b<9\). Supposons que chaque position du milieu soit
incompatible entre pentagones avec les trois autres. Si une
position du milieu porte les deux pentagones, les trois
autres supports sont vides. Si l’un des supports du milieu
est un singleton, tous les autres sont contenus dans ce
singleton. Les supports d’extrémité étant disjoints, la
somme des quatre tailles vaut au plus trois. Si les deux
supports du milieu sont vides, les supports d’extrémité
somment à au plus deux. Ainsi la fenêtre économise cinq
attaches sur le plafond brut de huit.

Une paire incompatible économise deux attaches. Un triplet
dont les deux positions extrêmes sont à distance huit ou
neuf et incompatibles entre pentagones avec le milieu
économise quatre attaches. Ces crédits s’additionnent pour
des fenêtres à positions disjointes.

Le [contrôle entier](verifier-c13-49-quatre-positions.py)
calcule le meilleur placement disjoint de ces fenêtres
pour chaque longueur de chemin garantie et taille de coupe.
À la position courante, il passe à la suivante ou place une
fenêtre qui part de cette position et évite les positions
réservées. L’état ne retient que les neuf positions suivantes
pour tester les recouvrements. On combine avec les plafonds
d’attaches de l’ordre 47, puis on prend le maximum sur les
onze tailles possibles de la coupe. Vingt-sept lignes
passent au plus à 391 arêtes, toutes avec un reste \(19+20\).
Il reste 57 lignes à deux pentagones, 91 à trois et sept à
quatre, soit 155 en tout.
