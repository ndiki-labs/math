# C₁₃ · Retours vers les marques et contacts du triangle à l’ordre 47

Le bloc recherché a 47 sommets et au moins 389 arêtes. Le nombre
de clique est trois. Une marque est un sommet du reste \(Q\) qui
voit deux sommets du triangle. On reprend les
[oreilles longues](C13-PETITES-CLIQUES-OREILLES-LONGUES.md) et les
[plafonds par voisinages communs](C13-ORDRE47-INCIDENCES-ET-VOISINS.md).

## Convention de longueur et reprise du certificat

La longueur \(p\) se mesure hors du triangle. Si deux positions
internes à distance \(d\) ont des attaches à des ancres distinctes,
le segment entre elles raccourcit l’oreille lorsque \(9\le d<p\).
La version précédente du vérificateur avait gardé \(d+2\) à cette
ligne malgré la correction du texte. Le vérificateur de cette note
rejoue les 119 profils initiaux avec la règle \(9\le d<p\).
La correction seule écarte 99 profils. Les 20 profils à reprendre
ont \(p=11\) et de 3 à 22 marques. Le run précédent reste une
pièce historique retirée pour cette prémisse.

## Retours vers une paire d’ancres

Fixons un motif et un sommet \(z\) de \(Q\) qui termine un chemin de
\(r\) arêtes vers une marque. Cette marque voit une paire d’ancres du
triangle. Pour chacune des trois paires possibles, on enlève du support
de \(z\) toute position située au bout d’un chemin de \(11-r\) arêtes
issu de l’une de ces ancres dans le motif. Un tel chemin et les deux
attaches compléteraient un \(C_{13}\). Le maximum des trois plafonds
vaut pour \(z\), avec un plafond différent selon qu’il est marqué ou
non.

On note \(M\) les marques et \(L=V(Q)\setminus M\). On fixe les trois
nombres \(e(M)\), \(e(M,L)\) et \(e(L)\). Les
[bornes de la coupe et des retours](C13-PETITES-CLIQUES-RETOURS-COUPLES.md)
donnent, pour chaque longueur, un minimum de marques qui terminent un
tel chemin. Au moins \(\lceil e(M,L)/|M|\rceil\) sommets de \(L\)
terminent un chemin d’une arête vers une marque lorsque \(M\) est
non vide. Le calcul prend le meilleur crédit sur \(M\) et lui ajoute
le crédit sur \(L\), dont les sommets sont disjoints. Il compare ce
total au plafond obtenu à partir des niveaux d’incidence, pour le même
nombre d’arêtes de \(Q\).

La [borne par colonnes](C13-ORDRE44-INCIDENCES-ET-COLONNES.md) limite
\(e(M)\) pour chaque coupe \(e(M,L)\). Elle retient les colonnes de
moindre défaut et complète un chemin entre marques grâce à leurs
voisins communs. Les possibilités pour le 5-cœur biparti de la coupe
et le plafond indépendant de \(e(L)\) complètent les bornes sur ces
trois effectifs.

## Fixer les contacts intérieurs dans le motif

Lorsqu’un budget est encore trop grand, on fixe successivement une
attache entre une position interne de l’oreille et une ancre. Les
contacts déjà fixés sont réellement présents dans le motif. Les
chemins qu’ils rendent disponibles réduisent les possibilités pour
les supports de \(Q\). Chaque branche couvre le cas où la liste des
contacts est complète et, s’il reste d’autres contacts, prolonge la
liste avec le premier d’entre eux dans l’ordre fixé des positions.
On peut arrêter le raffinement d’une branche dès que son plafond
passe sous 389.

Si la liste est complète et que le plafond reste trop grand, on
garde les contacts fixés et on met une seconde corde dans le motif.
Une branche à une seule corde se calcule directement. Pour chaque
seconde corde possible, on recalcule les supports de \(Q\) et on
compte les seules cordes encore compatibles avec elle. Une option
dont le plafond est trop bas est retirée du compte pour les options
qui restent. Ce retrait se répète jusqu’à stabilisation. Pour
l’oreille de 11 arêtes, il suffit ainsi de fixer jusqu’à trois
contacts tout en couplant la seconde corde aux retours.

Le calcul porte sur les positions d’une oreille fixée, les attaches et
les trois effectifs d’arêtes du reste. Le
[vérificateur](verifier-c13-ordre47-retours-et-colonnes.py) produit le
[certificat](certificat-c13-ordre47-retours-et-colonnes.json).

## Verdict

La correction seule couvre 99 des 119 profils. Les retours, les
contacts et les cordes écartent les 20 profils restants. Le plafond
des 119 exclusions vaut 388 arêtes, contre 389 exigées. Cela ferme
le triangle sans \(K_4\) à l’ordre 47. Les branches de clique
maximale quatre et cinq, ainsi que les ordres 48 et 49, restent
à traiter dans le dossier de \(C_{13}\).
