# Exclusion de K₉ dans les douze ordres restants de C₁₃

Soit \(B\) un bloc 2-connexe sans \(C_{13}\) d'ordre \(b=38,\ldots,49\),
de nombre de clique au plus neuf, avec
\(e(B)\ge392-\binom{50-b}{2}\).
La [réduction des grandes cliques](C13-CLIQUE10-ET-CYCLES-DISJOINTS.md)
donne le contexte de ce budget. Fixons une éventuelle clique \(K\)
d'ordre neuf, et posons \(R=B-K\) et \(r=b-9\).
Deux sommets de \(R\) sont incompatibles s'ils peuvent choisir deux
ancres distinctes dans \(K\). Tout chemin dans \(R\) de longueur \(p\)
entre de tels sommets, pour \(3\le p\le10\), se ferme avec
deux attaches et un chemin de longueur \(11-p\) dans \(K\).

## Budget d'attaches

Notons \(M\) les sommets ayant au moins deux ancres.
Le [critère des quatre paires d'ancres](C13-ORDRE43-ET-ANCRES-K9.md)
borne la somme des attaches au-delà de la première par
\(A(H)=\min(7H,\max(6H,4H+9))\), où \(H=|M|\).
En effet, si au moins quatre sommets ont chacun six ancres,
l'union de leurs ensembles d'ancres a au plus sept éléments.
Une union d'au moins huit aurait un sous-ensemble témoin d'au plus
trois ensembles, extensible à quatre. Hall, avec deux copies de
chaque sommet, donnerait huit ancres distinctes. Les quatre
chemins de deux arêtes par ces ancres se refermeraient en passant
par les neuf sommets de \(K\). On aurait alors un \(C_{13}\).
Dans l'autre cas, au plus trois sommets ont plus de cinq ancres,
et chaque sommet en a au plus huit par l'exclusion de \(K_{10}\).

## Absence d'une longue oreille

Supposons qu'aucun chemin de longueur au moins trois ne joigne
des sommets incompatibles de \(R\).
Tout bloc 2-connexe \(D\) de \(R\) d'ordre au moins trois a deux
liaisons disjointes vers \(K\), par la 2-connexité de \(B\).
En prenant les liaisons entre leur dernier sommet dans \(D\) et
leur premier sommet dans \(K\), on obtient des extrémités distinctes
\(x,y\in D\) et des ancres distinctes dans \(K\).
Un chemin \(x\)-\(y\) dans \(D\) de longueur au moins deux
impose que les liaisons soient directes, car une arête supplémentaire
dans \(R\) fournirait le chemin interdit. Chaque autre sommet de
\(D\) est sur un chemin \(x\)-\(y\) dans \(D\), par 2-connexité.
Il est donc adjacent à \(x\) et \(y\). Une arête entre deux de ces
sommets donnerait un chemin de longueur trois. Ainsi
\(e(D)\le 2(|D|-1)\), borne valable aussi pour les blocs réduits
à un pont. La somme donne \(e(R)\le 2r-2\).

S'il existe un sommet hors de \(M\), le bloc a donc au plus
\(36+3r-2+A(r-1)\) arêtes. Si tous les sommets sont dans \(M\),
chaque paire distincte est incompatible. L'absence de chemin de
trois arêtes donne des composantes réduites à des étoiles ou des
triangles dans \(R\), donc \(e(R)\le r\). Le plafond est alors
\(36+2r+A(r)\).

## Présence d'une longue oreille

Prenons le plus court chemin \(P\) de longueur \(p\ge3\) dans \(R\)
entre des extrémités incompatibles. On a \(p\ge11\).
Les seules cordes possibles relient des positions distantes d'au
moins \(p-1\), donc il y en a au plus trois. Si \(j\) des deux
extrémités sont dans \(M\), au plus \(6-2j\) sommets de \(P\) ont une
ancre, et aucun sommet intérieur n'est dans \(M\).
En effet, un sommet ayant une ancre est incompatible avec au moins
une extrémité et ne peut se trouver à distance \(3,\ldots,p-1\)
de celle-ci. Une extrémité de \(M\) applique cette interdiction à
chaque autre sommet attaché de \(P\). Tout sommet intérieur de \(M\)
l'appliquerait aux deux extrémités.

Hors de \(P\), soient \(u=r-p-1\) le nombre de sommets,
\(h=|M\setminus P|\) et \(\ell=u-h\).
Un sommet hors de \(P\) n'a pas deux voisins sur \(P\) distants
de \(3,\ldots,p-1\), car le raccourci par ce sommet garderait une
longueur d'au moins trois. Cela laisse au plus trois voisins sur
\(P\). Un sommet attaché à \(K\) ne peut toucher que les quatre
positions d'extrémité \(0,1,p-1,p\), car il est incompatible avec
au moins une extrémité. Il y a alors au plus deux voisins dans
\(P\). Le total des arêtes vers \(P\) et des premières attaches
vers \(K\) est donc au plus \(3u\).

Les \(h\) sommets multiples induisent au plus
\(\min(h,\binom h2)\) arêtes par l'interdiction d'un chemin de
trois arêtes. Deux des \(\ell\) autres sommets ayant au moins deux
voisins multiples, dont l'un en a au moins trois, ont des
voisinages multiples disjoints. Un voisin commun permettrait
sinon un chemin de quatre arêtes entre deux sommets multiples.
Il y a donc au plus
\(\min(h\ell,2\ell+\max(0,h-2))\) arêtes entre ces deux ensembles.
Avec \(f(x)=\operatorname{ex}(x,C_{13})\) tel que majoré dans le
contrôle précédent, on obtient le plafond
\[
44+r-2j+A(h+j)+2u+
\min\left(f(u),f(\ell)+\min(h,\tbinom h2)
  +\min(h\ell,2\ell+\max(0,h-2))\right).
\]

## Contrôle des ordres

Le [contrôle exact](verifier-c13-clique9.py) vérifie le maximum de
ces bornes sur les trois entiers \(u,h,j\). À l'ordre 49, le plafond
sans longue oreille vaut 388 et celui avec longue oreille vaut
368, tous deux sous les 392 arêtes requises. La marge est
d'au moins quatre arêtes sur les douze ordres. Les blocs avec
triangle encore à traiter ont un nombre de clique au plus huit.
