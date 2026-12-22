# Exclusion de K₈ par les attaches triples sur une oreille

On reprend le [budget du bloc principal et l'exclusion de K₉](C13-CLIQUE9-COUPE-ET-OREILLES.md).
Supposons qu'une clique \(K\) d'ordre huit existe dans le bloc \(B\).
Posons \(R=B-K\), \(r=|R|\), et notons \(M\) les sommets de \(R\)
ayant au moins deux ancres dans \(K\). Deux sommets sont incompatibles
s'ils peuvent choisir deux ancres distinctes. Les chemins dans \(R\)
de longueur 4 à 10 entre sommets incompatibles ferment un \(C_{13}\)
avec les deux attaches et un chemin dans \(K\). Chaque sommet extérieur
a au plus sept ancres par l'exclusion de \(K_9\).

## Budget d'attaches

Cinq sommets extérieurs ayant chacun au moins six ancres permettent une
chaîne alternée qui les utilise tous, avec six ancres distinctes.
En les ordonnant arbitrairement, chaque paire consécutive a au moins
quatre ancres communes. On choisit successivement quatre ancres
communes distinctes pour les quatre intervalles, puis une ancre libre
pour chacune des deux extrémités. Les deux derniers sommets de \(K\)
complètent le cycle interdit. Il y a donc au plus quatre sommets ayant
au moins six ancres. Le nombre d'attaches au-delà de la première est
borné par \(A(H)=\min(6H,4H+8)\) pour \(H=|M|\).

## Absence d'une oreille longue

S'il n'existe aucun chemin de longueur au moins quatre dans \(R\)
entre des sommets incompatibles, deux liaisons disjointes de chaque
bloc 2-connexe \(D\) de \(R\) vers \(K\), comme pour \(K_9\),
donnent deux sommets \(x,y\in D\) dont tous les chemins internes ont
longueur au plus trois. Tout autre sommet de \(D\) est sur un
chemin entre \(x,y\), donc adjacent à au moins l'un des deux.
Notons \(X,Y,Z\) les voisins de \(x\) seul, de \(y\) seul et des deux,
dans \(D-\{x,y\}\).

Un sommet de \(X\) doit avoir un voisin dans \(Y\cup Z\) pour se
trouver sur un chemin de longueur trois. Un voisin dans \(X\)
donnerait alors un chemin de longueur quatre. Le raisonnement
symétrique s'applique à \(Y\).
Un sommet de \(X\cup Y\) ayant un voisin dans \(Z\) n'a aucun autre
voisin interne. Le graphe entre \(X,Y\) est une union d'étoiles,
car un chemin de trois arêtes s'y prolongerait par \(x,y\).
Les arêtes dans \(Z\) forment un couplage, et leurs extrémités
n'ont aucun autre voisin interne, toujours par l'interdiction
d'un chemin de longueur quatre. Il en résulte au plus
\(|X|+|Y|+|Z|/2\) arêtes internes. En ajoutant les arêtes incidentes
à \(x,y\), on obtient \(e(D)\le 5(|D|-1)/2\).
Cela vaut aussi pour les ponts et donne
\(28+r+A(r)+\lfloor5(r-1)/2\rfloor\) comme plafond du bloc.

## Plus courte oreille longue

Prenons le plus court chemin \(P\) d'au moins quatre arêtes dans \(R\)
entre sommets incompatibles. Sa longueur \(p\) vaut au moins onze.
Les cordes ne peuvent relier que des positions distantes d'au moins
\(p-2\). Il y en a au plus six. Aucun sommet intérieur de \(P\)
n'a plusieurs ancres, car il est incompatible avec les deux
extrémités et l'une des deux distances est dans \([4,p-1]\).
Avec \(j\) extrémités à plusieurs ancres, il y a au plus \(8-2j\)
sommets attachés sur \(P\), en ne gardant que les positions à distance
au plus trois de l'extrémité avec laquelle le sommet est incompatible
ou l'autre extrémité elle-même. Quand \(j=2\), seules les deux
extrémités peuvent être attachées.

Un sommet hors de \(P\) ne peut voir deux positions distantes de
\(3,\ldots,p-2\). Le raccourci par ce sommet garderait une
longueur strictement entre 3 et \(p\). Il a donc au plus trois
voisins sur \(P\). S'il a une ancre, il est incompatible avec
l'une des extrémités. En orientant \(P\) depuis cette extrémité,
l'extension d'un sous-chemin par ce sommet ne laisse que les
positions \(0,1,2,p-1,p\).
Un sommet attaché à trois positions voit donc soit trois positions
consécutives à un bout, soit l'un des triplets \(\{0,1,p\}\) et
\(\{0,p-1,p\}\). Chaque triplet de la seconde sorte ne se
répète pas. Deux sommets voyant \(0,1,p\) donneraient le chemin
\(0,z,1,z',p\) de longueur quatre, et la symétrie donne l'autre cas.

Soit \(L_3\) l'ensemble des sommets attachés aux positions
\(0,1,2\) ou \(p-2,p-1,p\), et \(k=|L_3|\).
Un sommet du premier type doit être compatible avec l'extrémité
\(p\), sinon le chemin passant par 2 serait interdit. Il n'a donc
qu'une ancre, celle de cette extrémité. Une arête vers un sommet
multiple extérieur ou un autre sommet du premier type donnerait
un chemin de quatre arêtes de ce voisin à 0 par les positions
2 puis 1. Une arête entre les deux types permettrait le chemin
\(0,1,z,z',p\) de longueur quatre. Ainsi \(L_3\) est stable
et sans arête vers les sommets multiples hors de \(P\).
Lorsque \(j=2\), \(L_3\) est vide.

Posons \(u=r-p-1\), \(h=|M\setminus P|\), \(\ell=u-h\).
Le budget cumulé des arêtes depuis l'extérieur vers \(P\) et des
premières attaches depuis l'extérieur vers \(K\) est au plus
\(3u+\min(u,k+2)\).
Les sommets multiples hors de \(P\) ne contiennent aucun
chemin de quatre arêtes. Erdős–Gallai donne au plus
\(\lfloor3h/2\rfloor\) arêtes entre eux. L'argument du chemin de
quatre arêtes utilisé pour \(K_9\) borne la coupe vers les
\(\ell-k\) autres sommets par
\(\min(h(\ell-k),2(\ell-k)+\max(0,h-2))\).
On peut aussi effacer \(L_3\) et lui accorder au plus \(k(\ell-k)\)
arêtes vers le reste. En appelant \(I\) le meilleur plafond des
arêtes hors de \(P\), obtenu par ces deux décompositions et la
borne extrémale sur l'ensemble des \(u\) sommets, on trouve
\[
e(B)\le 41+r+2u-2j+A(h+j)+\min(u,k+2)+I.
\]

## Contrôle des ordres

Le [contrôle entier](verifier-c13-clique8.py) compare les deux
plafonds au budget pour chaque ordre 38 à 49. Au cas le plus
serré, à 49 sommets, le plafond est 381 arêtes face aux 392
requises. La réduction de \(C_{13}\) laisse les blocs avec
triangle et nombre de clique au plus sept.
