# \(C_{13}\) · Oreilles longues pour les cliques d’ordre trois à cinq

**Convention de lecture.** Le paramètre p compte les arêtes du chemin entièrement dans R ; l’oreille complète, avec ses deux attaches à la clique, compte p+2 arêtes.

Soit \(B\) le bloc dense d’ordre \(38\le b\le49\) et
de nombre de clique \(a\in\{3,4,5\}\). On reprend le
[plancher](C13-CLIQUE6-BLOCS-ET-OREILLES.md)
\(392-\binom{50-b}{2}\).
Fixons une clique \(K_a\) et posons \(R=B-K_a\),
\(r=b-a\). Chaque sommet de \(R\) a au plus
\(a-1\) voisins dans la clique. Deux sommets de \(R\)
sont incompatibles s’ils ont des ancres distinctes
dans la clique. Tout chemin entre eux de longueur
comprise entre \(12-a\) et dix ferme un \(C_{13}\).

Supposons d’abord qu’aucun chemin dans \(R\) entre
sommets incompatibles n’atteigne la longueur \(12-a\).
Dans chaque bloc 2-connexe \(D\) de \(R\), les deux
liaisons disjointes vers la clique fournissent des
terminaux distincts \(x,y\) dans \(D\) et restent
hors de \(D\) après leur départ. Aucun chemin
\(x\)–\(y\) dans \(D\) ne dépasse \(11-a\) arêtes.
La rallonge par les deux liaisons donnerait autrement
le chemin supposé absent dans \(R\).

L’inégalité de Fan sur la longueur du plus long chemin
entre deux terminaux donne
\[
2e(D)-d_D(x)-d_D(y)\le(11-a)(|D|-2).
\]
Avec \(d_D(x),d_D(y)\le|D|-1\), on obtient
\[
2e(D)\le(13-a)(|D|-1).
\]
Le même plafond convient aux ponts. En sommant les budgets
\(|D|-1\) sur les blocs de \(R\), il vient
\[
e(B)\le\binom a2+(a-1)r+
       \left\lfloor\frac{(13-a)(r-1)}2\right\rfloor.
\]
Les 36 comparaisons entières excluent cette branche.
Les marges minimales valent 72, 53 et 34 pour \(a=3,4,5\).
[Fan](https://doi.org/10.1016/0095-8956(90)90024-T)

Il reste donc, pour les trois tailles, une plus courte
longue oreille de longueur \(p\ge11\) dans \(R\).
Toute corde relie les positions \(i\) et \(p-j\) avec
\(i+j\le10-a\), puisque la substitution par la corde
produirait sinon une oreille plus courte encore de
longueur au moins \(12-a\). De même, deux attaches
d’un seul sommet extérieur ne peuvent être espacées
de \(3,\ldots,p+a-10\). Ces contraintes gardent la
géométrie du cas \(K_6\) avec des intervalles adaptés.
