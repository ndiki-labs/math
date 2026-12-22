# Coupler les onze suites impaires à l’ordre 48

Dans le bloc à au moins 391 arêtes, on reprend les
onze suites restant après l’[exclusion des deux
pentagones](C13-ORDRE48-TRIPLETS.md). Le reste
biparti a des parts de tailles \(a\le b\le20\).
Le [contrôle entier](verifier-c13-ordre48-suites.py)
emploie les théorèmes 1 et 2 de
[Gyárfás–Rousseau–Schelp](https://users.renyi.hu/~gyarfas/Cikkek/18_GyarfasRousseauSchelp_AnExtremalProblemForPathsInBipartiteGraphs.pdf#page=4)
pour garantir une longueur de chemin d’après
\(a,b\) et le nombre d’arêtes du reste. Sur le
reste \(2+7\) qui manque au plus une arête, les
deux sommets de la petite part ont au moins six
voisins communs. Ils donnent un chemin de cinq
sommets avec trois de ces voisins.

## Supports d’attaches sur les fenêtres

Soient \(t\) le nombre de pentagones et \(F\)
leur graphe de coupes. Une paire est une arête
de \(F\) si la coupe entre ces pentagones
contient au moins deux arêtes. Pour un sommet
\(x\) du chemin, son support est l’ensemble
des pentagones auxquels il est doublement
attaché. On pose
\[
\Delta=\max_{B\subseteq V(F)} (|B|-|N_F(B)|),
\]
où \(N_F(B)\) est l’union des voisinages ouverts.
Cette quantité est non négative car le choix
vide est possible.

Les supports de deux extrémités séparées de
huit ou neuf arêtes sont disjoints : un
pentagone dans les deux supports fournirait
deux ancres à distance deux. On prend son arc
impair de longueur trois pour la fenêtre de
huit, ou son arc pair de longueur deux pour
celle de neuf.

Pour des extrémités séparées de quatre, six
ou sept arêtes, aucune arête de \(F\) ne peut
aller du premier support au second. Pour
joindre deux doubles attaches par une arête
entre les pentagones, les deux ensembles de
longueurs d’arcs ont les trois formes du
[calcul précédent](C13-ORDRE48-TRIPLETS.md#un-chemin-de-24-sommets).
On peut choisir une somme de six, quatre
ou trois respectivement, sauf lorsque les
deux extrémités de l’arête sont les milieux
des deux paires d’ancres. Comme une coupe de
\(F\) a au moins deux arêtes, on évite cette
unique exception et on ferme un \(C_{13}\).

Une paire à distance quatre, six ou sept
a donc une somme de tailles de supports au
plus \(t+\Delta\). Pour un triplet de
distances successives quatre et quatre, soit
\(B\) le support du milieu. Les deux supports
extrêmes sont disjoints et contenus dans le
complément de \(N_F(B)\). La somme des trois
tailles est au plus \(t+\Delta\). Par rapport
au plafond de deux attaches par sommet vers
chaque pentagone, cela fait gagner au moins
\(2t-\Delta\) sur chaque triplet,
\(t-\Delta\) sur chaque paire à petite
distance et \(t\) sur chaque paire à
distance huit ou neuf. Le contrôle emploie
des familles de positions disjointes dont les
distances sont vérifiées explicitement.

## Coupler la perte d’attaches au coût des coupes

Choisissons un ensemble \(B\) qui réalise
\(\Delta\) et posons \(U=B\setminus N_F(B)\),
\(I=B\cap N_F(B)\) et
\(Z=V(F)\setminus(B\cup N_F(B))\).
Chaque paire de \(B\) vers le complément de
\(N_F(B)\) est absente de \(F\). Les paires
distinctes ainsi écartées sont au nombre de
\[
\binom{|U|}{2}+|U|(|I|+|Z|)+|I||Z|.
\]
Chacune donne une coupe d’au plus une arête.
Dans le budget des coupes du
[seuil 47](C13-ORDRE47-COUPLAGE.md),
une telle coupe n’est jamais forte et aurait
reçu un plafond de six ou sept arêtes. On
peut donc déduire au moins cinq arêtes par
coupe absente en plus de la perte d’attaches
sur les fenêtres. La déduction vaut aussi
dans les suites mixtes, car elle ne porte
que sur les termes correspondant à deux
pentagones et conserve les contraintes entre
pentagones et heptagones.

Pour chaque taille de \(B\), de \(N_F(B)\) et
de leur intersection, on prend le meilleur
gain parmi les familles de fenêtres. Cela
borne le total des arêtes sans parcourir
les graphes de coupes ni les graphes du reste.

## Résidu

Neuf suites sont exclues par un plafond d’au
plus 386 arêtes. Il reste 32 lignes de budget
avec trois pentagones, de plafond maximal
397, et deux avec quatre pentagones, de
plafond 391. Ces deux dernières ont un reste
\(11+17\) et respectivement 36 et 40 défauts.
Les 34 lignes sont des budgets compatibles
avec les bornes utilisées. La maille cinq à
l’ordre 48 reste ouverte.
