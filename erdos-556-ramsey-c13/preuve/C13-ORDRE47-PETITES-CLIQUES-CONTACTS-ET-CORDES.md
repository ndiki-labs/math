# C₁₃ · Fermeture de l’ordre 47 par les contacts et les cordes

Le bloc dense d’ordre 47 doit avoir au moins 389 arêtes. La
[réduction aux petites cliques](C13-CLIQUE6-DERNIERE-COUPE.md)
laisse les nombres de clique 3, 4 et 5. La
[preuve du cas triangulaire](C13-ORDRE47-RETOURS-ET-COLONNES.md)
ferme le premier. Les exclusions de [maille cinq](C13-ORDRE47-COUPLAGE.md)
et des autres mailles du dossier fournissent les branches sans
triangle. Ce chapitre traite les deux nombres de clique restants.

## Transporter les contraintes de l’oreille

Soit \(r\in\{4,5\}\) le nombre de clique. On choisit une
[plus courte oreille longue](C13-PETITES-CLIQUES-OREILLES-LONGUES.md)
hors de la clique, de longueur \(p\ge11\), et on pose \(T=12-r\).
Les chemins entre deux sommets extérieurs ayant des ancres
distinctes ne peuvent avoir une longueur dans \([T,p-1]\).
Ce critère s’applique aussi entre deux positions intérieures de
l’oreille si elles touchent des ancres distinctes. Le segment
entre les deux positions compte sans les attaches. Si deux
positions à distance onze voient la même ancre, le segment et
les deux attaches ferment un \(C_{13}\).

Pour borner les incidences de l’oreille et de la clique, on fixe les
ancres de ses deux bouts et une corde de saut maximal, si une corde
existe. Chaque position intérieure touche au plus \(r-1\) ancres.
Deux positions adjacentes ne peuvent avoir \(r-1\) ancres
communes, car elles formeraient un \(K_{r+1}\). Dans le motif,
une attache proposée aux bouts d’un chemin de douze arêtes est
interdite. Pour deux cordes fixées, on vérifie aussi les longueurs
de chemin entre les bouts de l’oreille dans le graphe formé par
l’oreille et ces cordes. Une corde qui donne un \(C_{13}\) ou
un chemin de longueur dans \([T,p-1]\) est incompatible avec
le motif. On garde le plafond issu d’une corde maximale et on
retire, le cas échéant, les cordes dont le budget est insuffisant.

## Coupler le reste au motif

On appelle marque un sommet du reste \(Q\) ayant au moins deux
ancres dans la clique. Un support dans le motif ne peut contenir
une clique de taille \(r\). Les supports des deux bouts d’une arête
de \(Q\) ne peuvent partager une clique de taille \(r-1\). Pour
tout retour de longueur \(s\) entre deux sommets de \(Q\),
leurs positions d’attache ne peuvent être reliées dans le
motif par un chemin de \(11-s\) arêtes. On combine les retours
pairs dans les mêmes supports par le [comptage des voisinages
communs](C13-ORDRE47-INCIDENCES-ET-VOISINS.md#voisinages-communs-aux-mêmes-extrémités).
Le plafond par niveaux utilise le budget du reste pour la taille
de clique \(r\).

On reprend les [budgets à 4-cœur vide](C13-ORDRE46-COUPE-COEUR-VIDE.md)
et les [plafonds des colonnes et des induits](C13-ORDRE46-CLIQUES4-ET5.md).
Pour une marque à l’extrémité d’un chemin, on peut choisir deux
de ses ancres et supprimer les positions qui refermeraient le
cycle par l’une d’elles. Ce crédit s’applique aux marques qui
terminent les retours et, par la coupe, aux sommets qui voient
une marque. Les deux crédits s’additionnent puisqu’ils portent
sur deux ensembles disjoints. Par nombre total d’arêtes, on les
compare au plafond par niveaux. La même séparation en contacts
intérieurs et cordes que pour le triangle complète le calcul.

Le [vérificateur commun](verifier-c13-petites-cliques-contacts-et-cordes.py)
contrôle les longueurs d’oreille, les positions du motif et les
effectifs du reste. Le [certificat](certificat-c13-ordre47-petites-cliques-contacts-et-cordes.json)
recense les 106 profils de \(K_4\) et les 91 profils de \(K_5\).
Les plafonds valent 388 pour \(K_4\) et 388 pour \(K_5\),
contre 389 arêtes requises. Avec les exclusions antérieures,
cela ferme l’ordre 47. Les ordres 48 et 49 restent ouverts.
