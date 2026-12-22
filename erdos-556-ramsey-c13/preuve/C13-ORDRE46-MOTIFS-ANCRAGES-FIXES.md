# C₁₃ · Ancres des deux extrémités fixées à l’ordre 46

On repart des 101 [profils de l’ordre 46](C13-ORDRE46-ROUTES-ET-ANCRES.md)
qui atteignent encore le seuil de 386 arêtes.
Dans une clique maximale \(K_a\), \(a\in\{3,4,5\}\),
on fixe les ensembles d’ancres aux deux bouts de
l’oreille minimale \(P\). À permutation des ancres près,
le type est donné par les deux cardinaux et le cardinal de
leur intersection. L’oreille possède deux ancres distinctes.

On impose dans le motif la clique, le chemin, la corde de
saut maximal quand elle existe et les arêtes d’ancrage
aux deux extrémités. Un chemin du motif de 12 arêtes interdit
une nouvelle arête entre ses extrémités. Le même test écarte
le motif si cette arête y figure déjà. Une attache intérieure
à la clique est aussi interdite lorsqu’elle crée une oreille
plus courte de longueur au moins \(12-a\) vers une autre ancre.

Dans le reste, les sommets à plusieurs ancres peuvent en avoir
de deux à \(a-1\). Pour chaque effectif autorisé, on borne
les supports par les [routes du motif](C13-K3-ORDRE45-ROUTES-ET-VOISINAGES.md).
Les chemins de longueur 11 interdisent deux attaches du même
sommet. Les chemins de longueur 10 ou 9 interdisent des
supports pour les bouts d’un chemin de longueur un ou deux
dans le reste. On rejoue alors le budget des voisinages
saturés, avec le plafond propre à la clique considérée.

| Clique | Profils repris | Profils écartés | Profils ouverts |
| --- | ---: | ---: | ---: |
| \(K_3\) | 44 | 5 | 39 |
| \(K_4\) | 33 | 21 | 12 |
| \(K_5\) | 24 | 13 | 11 |

Le [contrôle](verifier-c13-ordre46-motifs-ancrages-fixes.py)
isole les 62 profils restants. Ceux de \(K_4\) et \(K_5\)
ont tous une oreille de 11 arêtes, avec respectivement
14 à 25 marques et 14 à 24 marques. Le triangle garde
des oreilles de 11 ou 12 arêtes. Les seuls supports
énumérés sont les positions d’attache dans le motif fixe.
