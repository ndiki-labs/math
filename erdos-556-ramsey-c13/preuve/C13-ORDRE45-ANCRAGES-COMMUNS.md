# \(C_{13}\) · Ancres communes à l’ordre 45

Le bloc d’ordre 45 exige \(392-\binom52=382\) arêtes.
On adapte le [couplage des ancres de l’ordre 44](C13-ORDRE44-ANCRAGES-COMMUNS.md)
à une oreille minimale \(P\) de longueur \(p\). Le seuil
est \(T=12-a\) pour une plus grande clique \(K_a\).

Deux positions de \(P\) qui touchent la clique ne peuvent
choisir deux ancres distinctes si un chemin entre elles
a une longueur dans \([T,p-1]\). Ce chemin serait une
longue oreille plus courte. Le même raisonnement s’applique
à un retour de \(r\) arêtes depuis une marque, suivi d’une
attache à \(P\) et d’un chemin de longueur \(d\) vers une
position ancrée. La longueur qui compte est \(r+1+d\).
Le test reprend également les écarts interdits
\([3,p+2-T]\) entre deux attaches d’un même sommet.

Pour chaque ensemble de positions ancrées, le
[contrôle](verifier-c13-ordre45-ancrages-communs.py)
borne ensemble les incidences de \(P\) et les attaches des
marques. Il conserve les plafonds du reste et les retours
déjà acquis. Le compte ne parcourt que les positions de
l’oreille, ses longueurs admissibles, des effectifs et
des budgets d’arêtes.

| Clique | Profils repris | Exclus par le nouveau couplage | Restants |
| --- | ---: | ---: | ---: |
| \(K_3\) | 45 | 12 | 33 |
| \(K_4\) | 17 | 16 | 1 |
| \(K_5\) | 19 | 11 | 8 |

Pour \(K_3\), survivent les effectifs 0 à 25 pour
\(p=11\), 0 à 3 pour \(p=12\) et 0 à 2 pour \(p=13\).
Pour \(K_4\), il reste \(p=11\) avec 24 marques. Pour
\(K_5\), il reste \(p=11\) avec 16 à 23 marques.
