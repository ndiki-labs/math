# \(C_{13}\) · Les deux derniers profils de \(K_5\) à l’ordre 43

On reprend le [budget des retours courts](C13-PETITES-CLIQUES-RETOURS-COUPLES.md).
Il reste deux profils, avec une oreille de onze arêtes
et 20 ou 21 sommets à attaches multiples à \(K_5\) dans
le reste \(Q\) d’ordre 26. Notons \(M\) les sommets
multiples, \(L=Q-M\), et \(D=|M||L|-e(M,L)\).
Un chemin de sept arêtes dans \(Q\) entre deux sommets
de \(M\) est interdit, car il se referme par \(K_5\).

## Trois colonnes de la coupe

On prend trois sommets de \(L\) dont la somme des défauts
vers \(M\) est minimale. Cette somme est au plus
\(D_3=\lfloor3D/|L|\rfloor\). Si \(|M|-D_3\ge5\),
au moins cinq sommets de \(M\) voient entièrement ces
trois sommets de \(L\).
Une arête de \(M\) dont un bout touche l’une de ces
colonnes donne alors le retour interdit. On suit
l’arête, une attache et le chemin alterné qui utilise
les trois colonnes et trois sommets complets de \(M\)
hors de l’arête initiale. Il compte sept arêtes.
Les arêtes de \(M\) se concentrent donc sur les sommets
qui manquent les trois colonnes. Il y en a au plus
\(\lfloor D_3/3\rfloor\).

## Le retour par les six sommets à au plus une attache

Lorsque \(|L|=6\), treize arêtes rendent \(L\)
hamiltonien-connexe. En effet, une paire non adjacente
compte au plus trois défauts de degré au total, en
comptant deux fois l’arête qui joint ses sommets.
La somme de ses degrés vaut donc au moins \(10-3=7\).
La fermeture de Bondy–Chvátal au seuil sept donne un
chemin hamiltonien entre chaque paire de sommets.
[Bondy–Chvátal](https://doi.org/10.1016/0012-365X(76)90078-9)

Si \(e(M,L)>\max(|M|,|L|)\), deux arêtes de la coupe
ont des bouts distincts dans chaque ensemble. On
raccorde leurs bouts dans \(L\) par le chemin sur les
six sommets. Avec les deux attaches, ce chemin compte
sept arêtes et joint deux sommets de \(M\). On peut
donc plafonner \(e(L)\) à douze dans cette branche.

Le [contrôle des comptes](verifier-c13-k5-43-colonnes.py)
applique les deux bornes aux mêmes retours courts et
aux mêmes fenêtres de cordes. Les deux profils ont au
plus 370 arêtes contre 371 requises. L’ordre 43 est
ainsi exclu pour \(K_5\) comme pour \(K_4\) et \(K_3\).
