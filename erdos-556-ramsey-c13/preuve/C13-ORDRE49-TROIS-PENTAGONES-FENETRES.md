# Fermer les 91 profils à trois pentagones

On reprend les profils de maille cinq à l’ordre 49 après
la [fermeture des deux pentagones](C13-ORDRE49-FENETRES-COUPE-UNIQUE.md).
Trois pentagones disjoints laissent un reste biparti de 34 sommets.
Pour chaque profil, les tailles \(a,b\) des parts et le nombre \(D\)
de défauts garantissent un chemin de 20 à 29 sommets dans ce reste.

## Motifs garantis dans une coupe

On applique les fenêtres de listes d’ancres pour chaque pentagone
seul et pour chaque paire de pentagones. Dès qu’une coupe est non
vide, la paire contient deux pentagones joints par une arête.
Les fenêtres correspondantes utilisent seulement ce sous-graphe.

Supposons maintenant que la coupe ait au moins six arêtes.
Chacun des cinq sommets d’un côté a au plus deux attaches vers
le pentagone opposé. Cela découle de l’absence de triangle et
de la taille maximale d’un stable dans un pentagone. Un sommet
\(x\) a donc deux attaches. On numérote \(x\) par 0 dans son
pentagone et ses ancres par 1 et 4 dans l’autre, puisqu’elles
sont non consécutives. Au plus quatre arêtes de la coupe touchent
ces deux ancres. Une troisième arête relie donc un autre
sommet du premier pentagone à l’une des positions 0, 2 ou 3
du second. Par réflexion des deux cycles, sa position dans
le premier pentagone est 1 ou 2 et dans le second 0 ou 2.
On obtient les quatre motifs utilisés dans le contrôle.

Chaque liste d’ancres est un stable du motif fixé. Deux listes
à distance \(d\le11\) sont incompatibles si une ancre de chacune
est reliée dans ce motif par un chemin simple de \(11-d\) arêtes.
Avec les deux attaches et le tronçon de reste, ce chemin ferme
un \(C_{13}\). À distance un, une ancre commune fermerait un triangle.
Les fenêtres disjointes d’au plus six positions additionnent
les économies d’attaches. Pour une coupe forte, on prend le
plus faible crédit des quatre motifs. Les autres arêtes possibles
du noyau ne sont pas nécessaires au compte.

## Somme sur les trois paires

Notons \(A_1,A_2,A_3\) les nombres d’attaches du reste vers
les trois pentagones. Les plafonds précédents donnent des bornes
sur chacun et sur chaque somme \(A_i+A_j\), selon que la coupe
entre ces deux pentagones est vide, non vide, ou a au moins six
arêtes. En sommant les trois bornes par paire, chaque attache
est comptée exactement deux fois. On garde aussi le plafond
individuel cumulé et le meilleur plafond d’une paire augmenté
de celui du troisième pentagone.

Le [contrôle](verifier-c13-49-trois-pentagones-fenetres.py)
combine ces plafonds d’attaches avec les [plafonds des coupes](C13-ORDRE49-TRIANGLES-DE-COUPES.md)
et les [restrictions renforcées](C13-ORDRE49-QUATRE-PENTAGONES.md)
qui portent sur toute famille de trois pentagones.
Il compte séparément les 15 arêtes des pentagones et les
\(ab-D\) arêtes du reste. Les certificats portent sur les
[fenêtres fixes](certificat-c13-trois-pentagones-fenetres.json)
et sur les tailles de coupes. Ils ne font aucun choix de graphe
ni de coloriage pour le reste.

Les 91 profils sont tous plafonnés à 391 arêtes contre 392
nécessaires. La maille impaire cinq est exclue à l’ordre 49,
ce qui achève la branche de maille cinq de \(C_{13}\). Il
reste douze couples d’ordre et de maille trois, aux ordres
38 à 49.
