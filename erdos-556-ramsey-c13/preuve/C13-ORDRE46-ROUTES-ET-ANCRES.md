# C₁₃ · Routes et ancres à l’ordre 46

Le bloc d’ordre 46 porte au moins \(392-\binom{4}{2}=386\) arêtes.
Pour une clique maximale \(K_a\), \(a\in\{3,4,5\}\), la
[réduction aux oreilles longues](C13-PETITES-CLIQUES-OREILLES-LONGUES.md)
laisse une oreille minimale de longueur \(p\ge11\) et un reste
de \(45-a-p\) sommets hors de la clique et de l’oreille.
Une marque compte un sommet du reste à au moins deux attaches
vers la clique.

Le [plafond initial](C13-PETITES-CLIQUES-ATTACHES-ET-COEUR.md)
retient les couples \((p,\#\text{marques})\) dont le budget
atteint 386. On refait le compte pour le nouvel ordre en
balayant les positions de la corde de saut maximal et les
multiplicités des ancres aux deux extrémités.

Pour le triangle, les [routes du motif](C13-K3-ORDRE45-ROUTES-ET-VOISINAGES.md)
bornent les supports d’attaches et les arêtes incidentes aux
supports saturés par les retours de longueur un ou deux.
On couple ces bornes aux [raccords du reste](C13-K3-ORDRE45-COEUR-ET-ANCRES.md).
Les cliques d’ordre quatre et cinq reprennent le
[budget commun des ancres](C13-ORDRE45-ANCRAGES-COMMUNS.md)
avec leur propre seuil \(12-a\) et le nombre de sommets du
reste à l’ordre 46.

| Clique | Profils repris | Plafond inférieur à 386 | Profils ouverts |
| --- | ---: | ---: | ---: |
| \(K_3\) | 89 | 45 | 44 |
| \(K_4\) | 82 | 49 | 33 |
| \(K_5\) | 67 | 43 | 24 |

Le [vérificateur](verifier-c13-ordre46-routes-et-ancres.py)
donne chaque longueur et chaque effectif. Les 101 profils
ouverts restent répartis entre les oreilles de 11 à 13 arêtes.
Le contrôle porte sur des positions et des budgets entiers,
sans énumération de graphes candidats.
