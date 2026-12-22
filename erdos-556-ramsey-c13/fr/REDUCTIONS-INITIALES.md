# Réductions initiales de C13 : revue bornée

Christian Hissibini, NDIKI Labs. 12 décembre 2026.

La revue porte sur le passage aux blocs non bipartis d’ordre 38 à 49, sous les hypothèses écrites de stabilité. Elle ne clôt ni la preuve entière C13 ni le maître. Les références, les détails et les commandes sont dans la [note anglaise principale](../review/INITIAL-REDUCTIONS.md).

## Hypothèses et résultats recoupés

Les paramètres 4/13 et 5/13 du théorème 2 de Nikiforov–Schelp sont admissibles et produisent les paires de cliques annoncées. Le passage de ces noyaux à la borne d’indépendance 20 utilise les déductions écrites de C11-STABLES et des noyaux 9+12 et 9+11, pas le seul calcul des paramètres.

Les domaines des bornes de Füredi–Gunderson, Kopylov et de la stabilité pour k=13 ont été recoupés. La borne de Kopylov porte sur un bloc 2-connexe sans cycle d’au moins la longueur testée. Le seuil de Brandt est strict ; sa formulation a été retrouvée dans l’équation (4) de Füredi–Gunderson, sans accès direct à l’article original dans cette passe.

Une énumération indépendante de 916 957 partitions entières de coûts, et non de graphes ou de coloriages, retrouve le plafond 378, avec profil maximal (35,12,4). Les quatorze planchers d’arêtes et bornes de circonférence du bloc sont retrouvés. À l’ordre 37, le budget extérieur maximal 67 impose le profil (12,2). Sans bloc d’ordre 12, il n’est que 59. À l’ordre 36, le plafond sans bloc d’ordre 12 vaut 63.

## Cordes et chemins prescrits

Les témoins de cycles ont été contrôlés indépendamment pour 685 positions possibles d’une arête absente dans les cinq cycles longs. Pour les cordes de même parité du C14, le rejeu contrôle le cas sans défaut et toutes les positions possibles du défaut hors des arêtes déjà observées : 154 cas, dont les 13 chaînes exceptionnelles. Chaque cycle témoin est simple, a treize sommets distincts et n’utilise que des arêtes de la couleur requise.

Le lemme de chemin hamiltonien dans un complet privé d’une arête exige au moins cinq sommets quand les deux extrémités sont prescrites. Les 200 cas sur cinq sommets sont vérifiés. Pour une taille plus grande, choisir cinq sommets contenant les extrémités et celles de l’arête absente, puis insérer les autres sommets, qui voient tout le noyau. Le contrôle rejette aussi un contre-exemple sur quatre sommets. Les chemins réellement utilisés dans les quasi-cliques satisfont la condition de taille.

Les augmentations bicolores et leurs réserves gardent des ensembles disjoints. À l’ordre 36, les plafonds de classes 6 et 8 restent sous les réserves 8 et 10. Aux ordres bipartis 37 à 39, les réserves valent 8,9,10 et le plafond vaut 7. Les chemins des deux couleurs opposées utilisent les nombres de sommets annoncés et se ferment avec les deux ou trois témoins extérieurs.

Pour le bloc non biparti d’ordre 37, le retrait d’un sommet de degré au plus 17 laisse un biparti de 36 sommets et au moins 308 arêtes. Le passage au biparti utilise le seuil strict de Brandt et la borne de circonférence d’Erdős–Gallai. Les parts sont (16,20), (17,19), (18,18), avec au plus 12,15,16 défauts.

Si une extrémité a degré d vers une part de taille q, ses q−d défauts sont distincts des défauts des sommets qui lui sont adjacents. Avec M défauts en tout, au plus ⌊(M−q+d)/4⌋ de ses voisins peuvent manquer au moins quatre arêtes. Il reste un bon voisin distinct de l’autre extrémité. Les 760 couples de degrés, tailles et budgets autorisés donnent tous une marge positive, ainsi que l’intersection finale. On construit donc le chemin de onze arêtes aux extrémités demandées ; on ne tronque pas un chemin arbitraire.

## Corrections et portée conservée

La commande d’espacement mal écrite `,qquad` est corrigée dans C13-COUPLAGE-TROIS-COULEURS de cette copie. Aucun argument mathématique n’est changé par cette retouche. Les deux déclarations méthodologiques complètes et les 77 programmes d’origine sont conservés.

La commande depuis la racine est `python3 -B review/check_initial_reductions.py` ; la sortie de référence est `review/initial-reductions-reference.json`. Ce contrôle ne rejoue pas les preuves des théorèmes externes et ne certifie pas les branches de graphe restantes. Les autres mailles, les petites cliques et les prémisses de génération de profils restent à auditer, ainsi que les raccords du maître. Aucun rejeu Lean nouveau ni revue externe n’est revendiqué.
