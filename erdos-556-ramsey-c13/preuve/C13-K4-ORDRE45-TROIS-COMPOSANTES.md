# \(C_{13}\) · Fermeture du dernier \(K_4\) à l’ordre 45

Le [contrôle des ancres communes](C13-ORDRE45-ANCRAGES-COMMUNS.md)
laisse une oreille de onze arêtes, un ensemble \(M\) de
24 marques et un ensemble \(L\) de cinq autres sommets.
Le plancher du bloc est 382 arêtes. Toute chaîne de huit
arêtes entre deux marques dans le reste donne \(C_{13}\),
en choisissant deux ancres distinctes et un chemin de
trois arêtes dans le \(K_4\).

## Le budget impose trois composantes de huit sommets

Le [contrôle des répartitions](verifier-c13-k4-ordre45-trois-composantes.py)
applique les plafonds déjà acquis de Turán et de Kopylov
aux composantes de \(M\). Toute répartition des 24 sommets
autre que \(8+8+8\) donne au plus 67 arêtes. Chaque
composante d’ordre huit porte au plus 24 arêtes.
Ainsi, si \(e(M)\ge69\), il y a trois composantes de
huit sommets et chacune a au moins 21 arêtes. Retirer
un sommet d’une de ces composantes laisse au plus 18
arêtes, par Turán sur les sept sommets restants. Ces
composantes ont donc degré minimal au moins trois.

Si un sommet \(\ell\in L\) touche deux de ces composantes,
on part de chacun de ses voisins et on prolonge de trois
arêtes dans sa composante. Le degré minimal trois suffit
pour construire ces deux chemins. Ils sont disjoints.
Avec les deux arêtes qui passent par \(\ell\), ils
forment le retour interdit de huit arêtes entre marques.
Chaque sommet de \(L\) touche donc au plus une des
trois composantes et \(e(M,L)\le5\cdot8=40\).

## Contradiction au plancher

Le rejeu des budgets d’ancres, de retours et d’arêtes
du reste impose simultanément \(e(M)\ge69\) et
\(e(M,L)>40\) pour atteindre 382 arêtes. Le nouveau
plafond du bloc vaut donc 381. Le contrôle parcourt
les positions possibles sur l’oreille et des budgets
d’arêtes, sans énumérer les graphes ni les coloriages.
