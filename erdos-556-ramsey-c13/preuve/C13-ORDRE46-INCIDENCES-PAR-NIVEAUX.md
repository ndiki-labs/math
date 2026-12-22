# C₁₃ · Incidences par niveaux et fermeture de l’ordre 46

On reprend les [33 profils du triangle](C13-ORDRE46-RETOURS-VERS-MARQUES.md)
avec une oreille de 11 ou 12 arêtes. Le bloc d’ordre 46 porte
au moins 386 arêtes. Le motif comprend le triangle, l’oreille,
les attaches de ses bouts et, si elle existe, une corde de saut
maximal. Écrivons \(Q\) pour le reste, \(n=|Q|\) et \(e=e(Q)\).
Une marque a deux voisins dans le triangle.

## Plafonner les attaches selon les chemins du reste

Pour chaque longueur \(r=1,\ldots,8\), deux sommets reliés
dans \(Q\) par un chemin de \(r\) arêtes ne peuvent toucher les
bouts d’un chemin de \(11-r\) arêtes du motif. Avec les deux
attaches, ces chemins disjoints produiraient un \(C_{13}\).
Le contrôle applique cette incompatibilité aux deux ensembles
d’attaches à la fois. Il borne leur somme pour chaque paire
de classes de sommets. Les ensembles contrôlés portent uniquement
sur les positions du motif.

Pour \(j\ge1\), soit \(W_j\) l’ensemble des sommets de \(Q\)
ayant au moins \(j\) attaches vers le motif. Si la borne d’une
paire vaut moins que \(2j\), cette paire ne peut constituer les
bouts du retour considéré. On applique le test à chaque classe
de \(W_j\) et à leur union lorsqu’il couvre les trois paires.

- Sans retour de longueur deux, chaque sommet de \(Q\) a au
  plus un voisin dans l’ensemble testé. Pour un ensemble de
  taille \(w\), il y a donc au plus \(n-w\) arêtes sortantes et
  au plus \(\lfloor w/2\rfloor\) arêtes internes. Sans retour
  de longueur un, ce dernier terme vaut zéro.
- Sans retour de longueur \(r\ge3\), l’induit de l’ensemble
  évite le chemin sur \(r+1\) sommets. Pour \(w=hr+t\) et
  \(0\le t<r\), le plafond est
  \(h\binom r2+\binom t2\). On lui ajoute au plus
  \(w(n-w)\) arêtes sortantes et le plafond du complément.
  [Faudree–Schelp](https://doi.org/10.1016/0095-8956%2875%2990080-5)

Pour chaque \(e\), ces bornes donnent un plafond sur \(|W_j|\).
Le nombre total d’attaches est \(\sum_{j\ge1}|W_j|\).

## Coupler les niveaux aux sommets isolés

Notons \(F(s)\) le plafond acquis sur un reste de \(s\) sommets
et supposons \(e>0\). Prenons un sommet non isolé ayant le
nombre maximal \(a\) d’attaches parmi les sommets non isolés.
Les niveaux au-dessus de \(a\) ne contiennent que des isolés.
S’ils sont au nombre de \(I\), alors \(e\le F(n-I)\).

Soit \(b\) le nombre d’autres sommets ayant au plus \(B-a\)
attaches, où \(B\) est le plafond sur une paire reliée par deux
arêtes. Tous les voisins d’un voisin du sommet choisi, sauf
le sommet choisi lui-même, appartiennent à ces \(b\) sommets.
Si le sommet choisi a \(d\ge1\) voisins, supprimer son voisinage
fermé donne
\[
e\le F(n-d-1)+d(1+b).
\]
On minimise la borne inférieure sur \(b\) sur tous les \(d\)
et l’on en déduit un plafond \(n-b\) aux niveaux au-dessus de
\(B-a\). On peut arrondir ce seuil à zéro s’il est négatif.

## Reste biparti dense et cordes supplémentaires

Au-dessus du plafond de circonférence courte et de
\(\lfloor(n-1)^2/4\rfloor+1\), un reste sans \(C_{13}\) est
biparti. Pour une bipartition de tailles \(u,v\) avec \(D\)
défauts, on utilise le cas où chaque part a deux sommets
complets vers l’autre, quatre sommets à au plus deux défauts,
et au moins neuf sommets. Ces conditions sont garanties par
\(\min(u,v)-D\ge2\) et les deux marges du vérificateur.
Entre deux sommets d’une même part, on peut choisir des
chemins de 2, 4, 6 et 8 arêtes. On utilise deux sommets
complets du côté opposé aux extrémités, puis au plus deux
sommets à faible défaut dans l’alternance. Chaque paire
successive de ces sommets partage au moins \(\min(u,v)-4\)
voisins, de quoi choisir des intérieurs distincts en évitant
les extrémités. Le contrôle joint les quatre exclusions sur
les mêmes paires d’attaches et somme leurs plafonds dans
chaque part. [Brandt](https://doi.org/10.1016/S0166-218X%2897%2900032-2)

Quand le plafond d’un motif reste trop haut, on sépare le cas
à une corde du cas avec au moins une autre corde. Pour chaque
position de cette seconde corde, on la place dans le motif
et on recalcule les plafonds des deux ensembles d’attaches.
Le budget intérieur du motif ne compte plus les cordes
incompatibles avec celle-ci. Une position dont le plafond
est sous 386 est éliminée, puis retirée du budget des positions
restantes. Ce contrôle porte sur les positions des cordes et
les nombres d’arêtes.

Le [rejeu exact](verifier-c13-ordre46-incidences-par-niveaux.py)
ferme les 33 profils par un plafond de **385**. Les nombres
de clique [quatre et cinq](C13-ORDRE46-CLIQUES4-ET5.md)
et la [maille cinq](C13-ORDRE46-COUPLAGE.md) sont déjà écartés.
Cela ferme l’ordre 46 dans le dossier de \(C_{13}\).
Les ordres 47 à 49 restent ouverts.
