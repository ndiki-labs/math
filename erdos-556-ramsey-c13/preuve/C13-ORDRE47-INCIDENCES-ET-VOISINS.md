# C₁₃ · Attaches du triangle et voisinages communs à l’ordre 47

On reprend le [cadre des oreilles longues](C13-PETITES-CLIQUES-OREILLES-LONGUES.md)
et les [budgets par niveaux d’incidence](C13-ORDRE46-INCIDENCES-PAR-NIVEAUX.md).
À l’ordre 47, le bloc recherché doit avoir au moins
\(392-\binom{3}{2}=389\) arêtes. Le calcul porte sur le triangle sans
\(K_4\) dans la branche où une oreille de longueur au moins 11 est déjà
imposée. La longueur de l’oreille se mesure hors de la clique.
On prend un plus court chemin de longueur au moins 9 entre deux
sommets extérieurs à ancres distinctes. L’absence de \(C_{13}\)
force alors sa longueur \(p\) à être au moins 11. Une marque
désigne un sommet extérieur au motif qui a deux voisins dans le triangle.

## Coupler les attaches internes

On fixe la longueur \(p\) de l’oreille, les voisins de ses extrémités
dans le triangle et la corde de saut maximal, si elle existe. Pour
majorer les incidences à l’intérieur du motif, on affecte à chaque
position interne de l’oreille un sous-ensemble des trois ancres, de
taille au plus deux. On rejette les incidences qui ferment un
\(C_{13}\) ou donnent, avec un bout fixé de l’oreille, une oreille de
longueur dans \([9,p-1]\). Deux positions adjacentes ne peuvent
partager deux ancres, car elles formeraient un \(K_4\).

Pour deux positions internes à distance \(d\) le long de l’oreille,
deux attaches à des ancres distinctes font du segment une oreille de
longueur \(d\). Elle est interdite si \(9\le d<p\). Si \(d=9\) ou
\(d=10\), on ferme un \(C_{13}\) en empruntant respectivement
deux arêtes ou une arête du triangle entre les deux ancres. Pour
\(d=11\), deux attaches à la même ancre ferment un \(C_{13}\).
Maximiser la somme des tailles des sous-ensembles sous ces conditions
donne un plafond sur les attaches internes. Le calcul reprend aussi la
borne précédente sur les cordes compatibles.

Quand ce plafond laisse un profil ouvert, on distingue l’absence
d’attache interne de l’existence d’une telle attache. Dans le second
cas, on fixe cette arête dans le motif avant de recalculer les longueurs
de chemins. Chaque choix situe l’attache sur l’oreille déjà fixée. Les
chemins nouvellement disponibles renforcent les incompatibilités entre
les supports extérieurs.

## Voisinages communs aux mêmes extrémités

Soit \(W\) un ensemble de sommets du reste \(Q\), tous avec au moins
\(j\) attaches au motif. Deux sommets reliés dans \(Q\) par un chemin
de longueur \(r\) ne peuvent avoir d’attaches aux bouts d’un chemin
de longueur \(11-r\) dans le motif. Ce dernier peut avoir longueur
zéro lorsque \(r=11\), auquel cas les deux attaches aboutissent au
même sommet. Le calcul applique cette incompatibilité pour chacun des
retours disponibles et élimine aussi les supports qui contiennent un
triangle du motif. Deux supports aux bouts d’une arête extérieure ne
peuvent partager les deux bouts d’une arête du motif.

Supposons que deux sommets de \(W\) ne puissent jamais avoir
simultanément des retours de toutes les longueurs \(2,4,\ldots,2h\).
Un ensemble de \(h\) sommets de \(Q\) a alors au plus \(h\) voisins
communs dans \(W\). Sinon ces deux ensembles contiennent un
\(K_{h,h+1}\) avec la grande part dans \(W\). Chacune des longueurs
requises se réalise entre deux sommets de la grande part en alternant
entre les deux parts. En comptant les voisinages,
\[
  \sum_{w\in W}\binom{d_Q(w)}{h}\le h\binom{|Q|}{h}.
\]
Le même comptage s’applique aux degrés de \(W\) dans \(W\) ou vers
son complément. Cette inégalité vaut pour la classe marquée, la classe
non marquée ou leur union, selon les paires couvertes par le plafond.
À somme de degrés fixée, la somme des binomiaux est minimale quand les
degrés diffèrent d’au plus un, par convexité discrète.

Ces bornes restreignent les arêtes de \(Q\) pour chaque taille de
niveau. Le contrôle combine les plafonds sur les degrés, les arêtes
internes, la coupe et le complément. Il prend aussi en compte la
décomposition par cœurs, le pivot non isolé et le cas biparti dense
du [contrôle précédent](C13-ORDRE46-INCIDENCES-PAR-NIVEAUX.md).
Le plafond du reste non marqué est le maximum de la borne bipartie et
de la borne à circonférence courte, par Brandt.

## Couverture exacte

Le premier budget laisse 119 couples *(longueur, nombre de marques)*.
Le contrôle en écarte 101 avec un plafond maximal de 388 arêtes,
notamment tous les profils d’oreilles de longueur au moins 12. Il
reste 18 profils, tous avec une oreille de 11 arêtes et entre 4 et
21 marques inclusivement. Les branches dont le nombre de clique est
quatre ou cinq à cet ordre restent à traiter séparément.

Le [certificat exact](certificat-c13-ordre47-incidences-et-voisins.json)
est produit par le [vérificateur](verifier-c13-ordre47-incidences-et-voisins.py).
Le contrôle porte sur les positions, les longueurs de chemins dans
le motif fixé et les budgets entiers.
