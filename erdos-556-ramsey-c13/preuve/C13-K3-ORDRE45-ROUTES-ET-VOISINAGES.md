# C₁₃ · Routes prescrites et voisinages du triangle à l’ordre 45

On reprend les 23 profils restants du
[contrôle des cordes fixées](C13-K3-ORDRE45-CORDES-FIXEES.md).
L’oreille \(P\) a 11 ou 13 arêtes. Le reste \(Q\) contient
\(41-|E(P)|\) sommets. Une marque désigne un sommet de \(Q\)
adjacent à deux sommets du triangle. La clique maximale a
trois sommets, donc chaque autre sommet a au plus une attache
vers le triangle.

## Chemins du motif

On fixe les étiquettes des ancres aux bouts de \(P\), et la
position d’une corde de saut maximal si elle existe. Le motif
comprend seulement le triangle, \(P\), la corde fixée et les
attaches des deux bouts. Les chemins simples du motif donnent
des conditions nécessaires pour toute réalisation du profil.

- Un chemin de 12 arêtes dont les bouts sont adjacents dans le
  motif ferme un \(C_{13}\).
- Deux attaches d’un même sommet de \(Q\) aux bouts d’un chemin
  de 11 arêtes du motif ferment un \(C_{13}\). On écarte aussi
  les paires qui raccourcissent l’oreille vers des ancres distinctes,
  avec une longueur comprise entre 9 et \(|E(P)|-1\).
- Si deux sommets de \(Q\) sont reliés dans \(Q\) par un chemin de
  \(r\in\{1,2\}\) arêtes, des attaches aux bouts d’un chemin de
  \(11-r\) arêtes du motif ferment un \(C_{13}\).
  Les parties internes du chemin dans \(Q\) et du chemin dans le
  motif sont disjointes.

Le [contrôle des positions](verifier-c13-k3-ordre45-routes-et-voisinages.py)
majore séparément les attaches des marques et des autres
sommets. Il teste ensuite les chemins de longueur un et deux
entre supports atteignant leur plafond. Les supports sont des
ensembles de positions dans le motif fixé.

## Budget des voisinages

Pour un ensemble \(U\) de sommets à incidence maximale,
l’interdiction des chemins de longueur deux rend leurs
voisinages dans \(Q\) disjoints. Le nombre d’arêtes incidentes
à \(U\) vaut alors au plus \(|Q|\). Si les chemins d’une arête
sont aussi interdits, \(U\) est stable et ce plafond vaut
\(|Q|-|U|\). Quand seuls les chemins d’une arête sont interdits,
le plafond est \(|U|(|Q|-|U|)\).

On applique ces plafonds aux sommets à incidence maximale
dans chaque classe et à leur union lorsque les deux classes
satisfont les mêmes interdictions entre elles. Pour chaque
effectif, on ajoute le plafond du graphe induit sur les
sommets restants. Chaque sommet sous son plafond d’attaches
économise au moins une arête. Le contrôle cumule les économies
en prenant le minimum des bornes applicables sur \(e(Q)\).

Pour l’oreille de 13 arêtes sans marque, l’égalité 382 ne
subsisterait qu’avec une corde entre les positions 1 et 7,
ou sa symétrique, une même ancre aux deux bouts, 196 arêtes
dans \(Q\) et cinq attaches par sommet de \(Q\). Aucun de ces
supports à cinq attaches ne peut être adjacent à un autre.
Cela écarte l’égalité.

Le plafond est de 381 pour les oreilles de 11 arêtes avec
0 à 14 marques, et de 361 ou 362 pour les oreilles de 13 arêtes
avec 0 ou 1 marque. Le plancher est 382 dans tous les cas.
Il reste les six effectifs de 20 à 25 marques à 11 arêtes.
