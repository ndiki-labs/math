# Les pentagones de la maille cinq à l’ordre 44

On reprend le [budget du reste biparti et des coupes
entre cycles](C13-ORDRE43-ET-ANCRES-K9.md). À l’ordre
44, le bloc bleu \(B\) de maille impaire cinq porte
au moins 377 arêtes. On enlève successivement un
plus court cycle impair jusqu’à obtenir un reste
biparti. Le [contrôle entier](verifier-c13-pentagones44.py)
exclut les suites contenant un cycle de longueur
autre que cinq, et les suites de plus de six
pentagones.

L’unique profil à deux pentagones qui atteint le
plancher a un reste de côtés \(17+17\). Le contrôle
exclut un sommet écarté pour faible degré et donne
le plafond
\[
289+20+2\cdot34=377.
\]
Les 289 arêtes sont celles du biparti complet.
Les 20 comptent les arêtes à l’intérieur des deux
pentagones et leur coupe mutuelle. Les deux termes
34 sont les attaches du reste à chacun. Toute
égalité impose la complétude du reste et exactement
une attache par sommet vers chaque pentagone.

Choisissons un sommet attaché dans chacun des
deux côtés et un pentagone. L’arc pair entre
leurs ancres a longueur zéro, deux ou quatre.
Les deux côtés de taille 17 permettent un chemin
simple alterné entre les sommets choisis de
longueur 11, 9 ou 7 respectivement. Les deux
attaches et cet arc ferment \(C_{13}\), ce qui
exclut la suite à deux pentagones.

À l’ordre 44, il faut donc trois à six pentagones
disjoints dans toute suite de retraits. Ce couple
reste ouvert.
