# Chemins prescrits dans le reste biparti à l’ordre 48

On reprend les [34 lignes encore ouvertes](C13-ORDRE48-SUITES.md).
Le bloc a au moins 391 arêtes, est de maille cinq et ne contient pas
de \(C_{13}\). Le reste après retrait des pentagones est biparti,
avec des parts de tailles \(a,b\) et \(D\) arêtes manquantes.

## Un chemin de huit arêtes entre deux sommets de la même part

Dans une part de taille \(a\ge5\), posons
\(f=\lfloor D/(a-4)\rfloor\). Au moins cinq sommets manquent
au plus \(f\) voisins, puisque sinon \(a-4\) sommets en manqueraient
au moins \(f+1\), pour un total supérieur à \(D\).
Supposons \(b-2f\ge4\). Pour deux sommets distincts \(x,y\)
de degré au moins \(f+2\) vers l’autre part, choisissons trois
de ces cinq sommets distincts et différents de \(x,y\).
Les paires successives dans la suite des cinq sommets ont des
voisinages communs de tailles au moins \(2,4,4,2\).
Choisissons d’abord deux voisins distincts pour les intervalles
d’extrémité, puis deux autres pour les intervalles internes.
On obtient un chemin simple de huit arêtes entre \(x\) et \(y\).
La même construction s’applique dans l’autre part.

## Compter les attaches aux pentagones

Un sommet de degré inférieur à \(f+2\) dans cette part manque
au moins \(b-f-1\) voisins. Au moins
\(a-\lfloor D/(b-f-1)\rfloor\) sommets ont donc le degré voulu.
Pour chaque pentagone, au plus un de ces sommets a deux attaches
vers lui. En effet, deux tels sommets donnent un chemin de huit
arêtes dans le reste. La maille cinq force les deux attaches
de chaque sommet à être non consécutives dans le pentagone.
On peut choisir une ancre dans chaque paire à distance deux
dans le pentagone. Pour le voir, les deux voisins consécutifs
d’une première ancre sont les seuls choix distincts à éviter.
Leurs deux ensembles, pour les deux ancres non consécutives
de la première paire, ont un seul sommet commun. Si la seconde
paire contenait une de ces premières ancres, l’autre première
ancre en serait déjà à distance deux. Sinon, la seconde paire
ne peut être incluse dans l’intersection de taille un.
Les deux attaches choisies et l’arc de trois arêtes ferment
alors un \(C_{13}\).

Pour \(t\) pentagones, on gagne donc au moins
\(t(L_a+L_b-2)\) arêtes sur le plafond de deux attaches par
sommet et par pentagone, où \(L_a,L_b\) sont les deux bornes
de taille ci-dessus. En ajoutant le reste et le budget déjà
établi entre les pentagones, le [contrôle entier](verifier-c13-ordre48-chemins-prescrits.py)
donne les plafonds **384** (32 lignes à trois pentagones) et
**363** (deux lignes à quatre pentagones). Ces deux plafonds
sont strictement inférieurs à 391.
