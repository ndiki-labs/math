# Guide de lecture de la preuve de Bondy–Erdős

Soit \(R_3(C_n)\) le plus petit ordre d’un graphe complet dont
tout 3-coloriage contient un cycle monochromatique à \(n\) sommets.
Le [manuscrit maître](../fr/MANUSCRIT.pdf) présente l’argument pour
\(R_3(C_n)\le4n-3\) et la construction qui atteint la borne aux
longueurs impaires. Le [registre de couverture](COUVERTURE.md)
ouvre chaque preuve de tranche et les [lemmes communs](notes/common-lemmas.md)
donnent les hypothèses des raccords.

## La même réduction de départ

Dans la couleur la plus dense, choisir un induit d’ordre minimal
qui dépasse le plafond héréditaire. Le retrait d’un sommet convertit
la différence entre deux plafonds successifs en degré minimal.
Un séparateur fournit deux induits plus petits et un compte des
arêtes partagées. La borne privée de degré s’applique aux sommets
d’un seul côté. Les incidences des ancres du séparateur ont leur
propre budget. C’est le raccord qui permet de réutiliser les
calculs d’arêtes pour des longueurs différentes.

Dans la branche non bipartie, un chemin entre deux ancres d’un
cycle impair fournit deux cycles de longueurs consécutives. On
prend un tel couple maximal sous la longueur cible. Le moindre
gain d’une ou deux arêtes donne alors la longueur voulue. Les
preuves de ce gain vérifient à la fois la position des bouts,
la disponibilité des attaches et la simplicité du chemin.
[Longueur exacte et séparateurs](notes/common-lemmas.md#longueur-exacte-par-raccord-de-bicycle)

## Les cycles pairs

Dans un graphe sans triangle, un quadrilatère se compte soit par
ses deux paires opposées, soit par ses quatre arêtes. La première
façon donne une minoration par degrés et codegrés. La seconde
utilise le plafond d’une coupe bipartie sans long chemin alterné.
Leur comparaison, à l’ordre de l’induit minimal, force le triangle
de référence qui rend possible le raccord à la longueur exacte.
[Argument uniforme](notes/threshold-116.md)
· [Lemme des quadrilatères](notes/four-cycle-count.md)

Le seuil uniforme \(k=116\) suit d’une comparaison stricte de
densité. Dans la fenêtre finie, les mêmes idées s’expriment par
des budgets de séparateurs et de blocs terminaux. Les détours
courts hérités utilisent les positions d’un chemin et les
compatibilités de leurs supports. L’audit r78 simplifie les
deux derniers raccords à excédent 16 et 17 en comptant ensemble
les incidences perdues et les places retirées.
[Queue paire](notes/threshold-116.md)
· [Derniers détours](notes/detours.md#le-budget-simplifié-aux-excédents-16-et-17)

## Les cycles impairs

Un grand biparti peut porter beaucoup d’arêtes dans sa couleur
tout en évitant chaque longueur impaire. On conserve donc les
deux autres couleurs. Dans un départ biparti bleu, les chemins
bleus prescrits interdisent à un sommet extérieur de toucher
les deux côtés. Les sommets à attaches multiples s’ajoutent par
couches et les chemins se transportent. Le budget global de
densité contrôle le nombre de couches et les longueurs encore
disponibles à l’arrêt.
[Transport](notes/transport.md)
· [Budget des couches](notes/layers.md)

Aux ordres finis où la rampe produit deux coupes, les rectangles
opposés de leur tableau d’intersections imposent des défauts dans
les deux couleurs. Le nombre de paires traversant les deux
coupes dépasse le budget de leurs défauts. Au-delà, on conserve
un cœur extérieur, les deux côtés bicolores et un groupe de
témoins. Des transitions fortes et des ancres réservées permettent
d’ouvrir une chaîne de témoins aux bouts d’un chemin prescrit.
L’échec d’une fenêtre de chemin force une ancre compatible dans
l’autre couleur. La réserve croît ainsi sur les deux côtés jusqu’au
raccord par forêts ou par cliques. Les calculs gardent ensemble
l’ordre extérieur, les tailles des côtés et les capacités de retour.
[Deux coupes](notes/cuts.md#recouvrement-des-deux-coupes-impaires)
· [Ordres couplés](notes/detours.md#raccord-des-ordres-couplés)
· [Raccord uniforme](notes/uniform-odd.md)

## Vérification des conclusions

Les longueurs de 4 à 581 sont couvertes par les preuves individuelles et les intervalles. Le [lemme de parité](../lean/src/Erdos556External/MasterTail582.lean#L11) distingue les [longueurs paires à partir de 582](../lean/src/Erdos556External/EvenVariableCycle291.lean#L95) et les [longueurs impaires à partir de 583](../lean/src/Erdos556External/CoupledOddBand291.lean#L103). Les [énoncés dépliés](../lean/Verify556.lean) donnent la borne supérieure, sa formulation sur les paires non ordonnées, le plus petit ordre et l’égalité pour les impairs. L’[audit](../fr/AUDIT.md) indique la portée de chaque contrôle.

Les huit notes mathématiques viennent du complément de la preuve écrite. Elles conservent les noms des arguments et des calculs historiques. Seuls les renvois internes aux pièces retenues sont actifs. Le registre identifie les branches Lean actuelles.
