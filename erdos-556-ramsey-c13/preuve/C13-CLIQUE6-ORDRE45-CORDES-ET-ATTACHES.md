# \(C_{13}\) · Fermeture du \(K_6\) à l’ordre 45

La [réduction par les composantes marquées](C13-CLIQUE6-COMPOSANTES-MARQUEES.md)
laisse seize profils à l’ordre 45, chacun avec une plus courte
oreille longue \(P\) de onze arêtes. Le bloc doit compter au moins
382 arêtes. On conserve les [bornes d’incidence de l’oreille](C13-CLIQUE6-BLOCS-ET-OREILLES.md)
et le budget du cœur de la coupe.

## Cordes qui se contrarient

Écrivons \(L_a=a\), \(R_c=11-c\) pour les positions de \(P\) à
partir de ses deux bouts. Les seules cordes sont \(L_aR_c\) avec
\(a+c\le4\). Si les cordes \((a,c)\) et \((b,d)\) vérifient
\(a<b\), \(c>d\), le trajet
\[
0,\ldots,L_a,R_c,R_c-1,\ldots,L_b,R_d,R_d+1,\ldots,11
\]
est simple. Il a \(13-[(b-a)+(c-d)]\) arêtes. Comme les bouts
de \(P\) sont incompatibles, les deux cordes ne peuvent coexister
si \(3\le (b-a)+(c-d)\le7\).

Cela donne les plafonds suivants pour les cordes, en fonction du
plus grand \(t=a+c\) présent. On inclut l’absence de corde dans la
première ligne. Chaque groupe écrit ci-dessous est disjoint des
autres de sa ligne et peut contenir au plus une corde.

| \(t\) | Groupes de cordes incompatibles | Plafond |
| --- | --- | ---: |
| \(\le1\) | Trois positions possibles | 3 |
| 2 | \(\{(0,2),(1,0)\}\), \(\{(0,1),(2,0)\}\) | 4 |
| 3 | \(\{(0,3),(1,1)\}\), \(\{(0,2),(2,1)\}\), \(\{(1,2),(3,0)\}\), \(\{(0,1),(2,0)\}\) | 6 |
| 4 | \(\{(0,4),(1,2),(2,0)\}\), \(\{(0,3),(1,1),(3,0)\}\), \(\{(0,2),(2,1),(4,0)\}\), \(\{(1,3),(3,1)\}\) | 8 |

## Effet de la même corde sur les attaches

Soient \(M\) les sommets à attaches multiples vers \(K_6\) hors
de \(P\), et \(L\) les autres sommets hors de \(P\) et de \(K_6\).
Un sommet de \(M\) ne peut toucher que les positions \(0,1,10,11\)
de \(P\), par la réduction précédente.

Une corde de poids \(t\) donne un chemin de \(t+1\) arêtes entre
les bouts de \(P\). Soit \(v\in M\) qui termine, dans \(M\cup L\),
un chemin de \(4-t\) arêtes vers un sommet de \(M\). Le chemin
peut être trivial si \(t=4\). Si \(v\) touche un bout de \(P\),
on prolonge depuis le bout opposé via la corde, l’attache à
\(v\) et le chemin extérieur. On obtient \(t+1+1+4-t=6\)
arêtes entre deux sommets incompatibles. Ainsi \(v\) perd les
deux bouts comme voisins possibles.

- Si \(t=4\), chaque sommet de \(M\) perd ces deux attaches.
- Si \(t=3\) et \(M\) contient une arête, ses deux extrémités
  perdent chacune deux attaches. Si \(M\) est stable, la
  coupe \(M,L\) et les arêtes de \(L\) suffisent à borner le
  reste, sans contribution de \(M\).
- Si \(t=2\) et il existe un chemin de deux arêtes dans
  \(M\cup L\) entre deux sommets de \(M\), ses deux extrémités
  perdent chacune deux attaches. Sinon \(M\) induit un
  couplage et chaque sommet de \(L\) a au plus un voisin
  dans \(M\). Le budget du reste est alors au plus
  \(\lfloor |M|/2\rfloor+|L|+e(L)\).

## Comparaison au plancher

Le [contrôle exact](verifier-c13-clique6-ordre45.py) applique à
chacun des seize profils le plafond le plus favorable déjà
acquis, avec le nouveau nombre de cordes et le coût d’attaches
correspondant. Dans les deux sous-cas sans chemin prescrit,
il applique aussi le plafond amélioré du reste. Les seuls
paramètres parcourus sont les effectifs et les quatre plages
de poids des cordes.

Les maxima sur les seize profils sont \(381,378,380,368\). Chaque branche
est strictement sous les **382 arêtes** exigées à l’ordre 45.
Le \(K_6\) résiduel se trouve désormais aux ordres 46 à 49.
