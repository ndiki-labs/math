# C₁₃ · Triangle à l’ordre 45, cœur vide et ancres

On reprend les 33 profils du
[couplage des ancres](C13-ORDRE45-ANCRAGES-COMMUNS.md).
L’oreille \(P\) a de 11 à 13 arêtes. Le plancher du
bloc est 382 arêtes et la coupe du reste sépare
les marques \(M\) des autres sommets \(L\).
Un chemin de neuf arêtes entre deux marques donnerait
\(C_{13}\) via deux ancres distinctes et le chemin de
deux arêtes du triangle.

## Budget du 5-cœur vide

Si le 5-cœur de la coupe bipartie est vide, on retire
des sommets de degré au plus quatre jusqu’à en laisser
huit. Le biparti restant a au plus 16 arêtes.
Ainsi, avec \(q=|M|+|L|\),
\[
e(M,L)\le4(q-8)+16 .
\]
Pour une oreille de onze arêtes, \(q=30\), ce qui abaisse
le plafond de 120 à 104. Pour un cœur non vide, on conserve
les [bornes par ses composantes](C13-PETITES-CLIQUES-ATTACHES-ET-COEUR.md#le-cœur-de-la-coupe).

## Coupler les supports sur le triangle et l’oreille

On fixe la longueur de \(P\), une corde de saut maximal si
elle existe, et la taille des listes d’ancres de ses deux
bouts. À permutation des trois ancres près, le
[vérificateur](verifier-c13-k3-ordre45-coeur-et-ancres.py)
contrôle les positions d’attaches sur \(P\), avec ou sans
une attache dans le triangle. Il écarte deux supports
lorsqu’un raccord de longueur un ou deux dans le reste
fermerait \(C_{13}\) ou construirait une oreille plus
courte de longueur au moins neuf. Pour fermer le cycle,
il utilise les segments de \(P\), la corde choisie et les
chemins de zéro, une ou deux arêtes dans le triangle.

Si un raccord de deux arêtes est ainsi interdit pour
tout couple portant au moins \(t\) incidences, leurs
voisinages dans le reste sont disjoints. Pour \(h\)
sommets de cette classe, les arêtes incidentes forment
un budget d’au plus \(q\). Quand le raccord d’une arête
est aussi interdit, la classe est stable et ce budget
descend à \(q-h\). En combinant avec le plafond du
reste sur \(q-h\) sommets et les retours de marques,
on majore le nombre de sommets de forte incidence.

## Verdicts et obligations

Le contrôle ferme les profils à onze arêtes avec
16, 17, 18 et 19 marques au plafond 381.
Il laisse 29 profils. Les effectifs sont 0 à 15
et 20 à 25 pour onze arêtes, 0 à 3 pour douze et 0 à 2
pour treize. Ces profils sont des budgets qui passent
les inégalités du contrôle. Le calcul porte sur
les positions, les effectifs et les budgets d’arêtes.
