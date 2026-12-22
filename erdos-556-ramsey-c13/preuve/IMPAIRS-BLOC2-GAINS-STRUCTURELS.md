# Deux vérifications structurelles aux bords de la fenêtre impaire

## Mailles impaires dans le bloc de \(C_{13}\)

On reprend le [budget par blocs](C13-DENSE-BLOCK.md) et les
[exclusions jusqu’à l’ordre 37](C13-NONBIPARTITE37.md).
Soit \(B\) un plus grand bloc non biparti de la couleur la plus dense,
d’ordre \(38\le b\le49\), dans un 3-coloriage de \(K_{49}\) sans
\(C_{13}\) monochromatique. Le reste dispose de \(49-b\) unités de
budget, soit au plus \(\binom{50-b}{2}\) arêtes. Ainsi
\(e(B)\ge392-\binom{50-b}{2}\).

Le même argument d’attaches que dans la réduction par blocs
s’applique dès que la maille impaire \(g\) est au moins cinq.
Notons \(Z\) un plus court cycle impair. Un sommet extérieur ne peut
avoir trois voisins sur \(Z\). En effet, les trois arcs entre les
voisins ont chacun au moins deux arêtes, faute de triangle.
Si un seul arc est impair, il a au plus \(g-4\) arêtes. Si les trois
le sont, le plus court en a au plus \(g/3\le g-4\) pour \(g\ge7\).
À \(g=5\), trois arcs d’au moins deux arêtes sont impossibles.
L’arc impair court et les deux attaches donneraient un cycle impair
plus court. Le cycle est sans corde, par minimalité. Comme
\(b-g\ge27\) pour \(g\in\{5,7,9,11\}\), la borne de
Füredi–Gunderson reprise dans le budget par blocs donne
\[
e(B)\le g+2(b-g)+\left\lfloor\frac{(b-g)^2}{4}\right\rfloor.
\]

La différence entre le plancher et ce plafond décroît d’au moins
cinq à chaque incrément de \(b\), car sa différence première est
\(47-b-\lceil(b-g)/2\rceil\). Aux trois bords \((b,g)=(40,7),
(43,9),(45,11)\), la marge est respectivement de 2, 5 et 14 arêtes.
Ce comptage exclut donc 17 couples ordre–maille. En particulier, aux
ordres 38 à 40 il ne reste que les mailles 3 et 5. Entre 41 et 43,
la maille 7 reste aussi possible. À 44 et 45, la maille 9 s’ajoute.
Le comptage laisse ouverte la recherche du cycle dans les couples
restants et le raccord aux deux autres couleurs.
