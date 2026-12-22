# Les huit coupes uniques entre deux pentagones

On reprend les huit profils du
[contrôle des voisinages disjoints](C13-ORDRE49-VOISINAGES-DISJOINTS.md).
Le reste biparti a les côtés 19 et 20, et \(D\) défauts. Le
noyau fixe de dix sommets est formé de deux pentagones joints
par une seule arête. On impose un budget commun aux fenêtres
d’attaches sur un chemin du reste.

## Compatibilité des listes d’attaches

Chaque sommet du chemin peut porter au plus quatre attaches
vers le noyau. Sa liste est un stable du noyau, car le bloc
est sans triangle. Deux positions de distance \(d\le11\)
ne peuvent porter des ancres reliées dans le noyau par un
chemin de \(11-d\) arêtes. Un tel chemin, les deux attaches
et le tronçon dans le reste fermeraient un \(C_{13}\).
À \(d=11\), le chemin vide autorise l’interdiction d’une
ancre commune. À \(d=1\), une ancre commune est également
interdite, car elle fermerait un triangle.

Le contrôle utilise les listes d’ancres complètes à chaque
position, ce qui conserve à la fois les contraintes de
l’unique arête entre les pentagones et celles des triangles.
On ne choisit aucun graphe pour le reste. On vérifie la
compatibilité de listes dans des fenêtres fixes d’au plus
six positions. Par exemple la fenêtre d’offsets
\((0,1,2,8,9,10)\) a au plus 13 attaches au lieu de 24.
Le même calcul fournit les plafonds des autres fenêtres.
Le vérificateur ne compte deux fois ni une position ni
ses attaches dans un même placement.

## Budget des huit profils

Les [chemins garantis](C13-ORDRE49-QUATRE-POSITIONS.md)
ont 26, 27 ou 29 sommets. Les placements disjoints des
fenêtres économisent respectivement 42, 44 et 49 attaches
sur le budget de quatre par sommet. On compte quatre
attaches pour chacun des sommets hors du chemin, puis
les \(380-D\) arêtes du reste et les onze arêtes dans le noyau.

| Défauts du reste | Ordre du chemin | Plafonds du bloc |
| --- | ---: | ---: |
| 108, 109, 110 | 29 | 390, 389, 388 |
| 122, 123, 124, 125 | 27 | 381, 380, 379, 378 |
| 135 | 26 | 370 |

Le [contrôle des fenêtres](verifier-c13-49-fenetres-coupe-unique.py)
exclut les huit profils sous le plancher de 392. La famille
à deux pentagones est fermée à l’ordre 49. Les 91 profils à
trois pentagones, ainsi que les douze couples de maille trois,
restent ouverts.
