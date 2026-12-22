# Deux ordres de maille 5 et la clique de taille 12

On reprend la [réduction aux plus grands blocs bleus](C13-DENSE-BLOCK.md)
et le [comptage des cycles retirés](C13-MAILLES7-5-COUPES.md).
Le [contrôle entier](verifier-c13-mailles3-5.py) isole un
profil à l’ordre 41, quatre à l’ordre 42, et vérifie
les douze budgets liés à la clique de taille 12.

## Les ordres 41 et 42 à la maille 5

Retirons un pentagone bleu \(Z\). Les budgets des
suppressions d’autres cycles impairs excluent les profils
où le reste est encore non biparti, avec des marges
respectives de 34 et 24 arêtes. Dans le reste biparti,
appelons conservés les sommets de degré au moins huit,
et \(p,q\) les nombres de sommets écartés de chaque
côté. La borne des attaches donne les seuls profils
suivants susceptibles d’atteindre le budget du bloc.

| Ordre | Tailles des côtés | \((p,q)\) | Défauts entre les sommets conservés, au plus |
| --- | --- | --- | ---: |
| 41 | \(18+18\) | \((0,0)\) | 9 |
| 42 | \(17+20\) | \((0,2)\) | 0 |
| 42 | \(18+19\) | \((0,1)\) | 10 |
| 42 | \(18+19\) | \((0,2)\) | 0 |
| 42 | \(18+19\) | \((1,1)\) | 0 |

Plus précisément, le nombre de défauts incidents
aux sommets écartés est au moins
\(\max(D_a,D_b,D_a+D_b-pq)\), où
\(D_a=p(b-7)\) et \(D_b=q(a-7)\), pour des côtés
de tailles \(a,b\). Il s’ajoute aux défauts entre
sommets conservés. Si les sommets conservés d’un
côté n’avaient aucune attache, celui-ci fournirait
au plus deux attaches par sommet écarté, ce qui
rendrait le bloc trop peu dense dans chacun des
cinq profils. On peut ainsi prendre deux sommets
conservés et attachés \(x,y\) de côtés opposés.

Le biparti des sommets conservés a au moins 17
sommets par côté et au plus dix défauts. Sur le
côté de \(x\), au plus trois sommets manquent plus
de deux voisins. Choisissons-y un voisin \(a_*\)
de \(y\), distinct de \(x\), qui manque au plus deux
voisins. C’est possible puisque \(y\) a au moins
sept voisins. Choisissons encore, avant \(a_*\),
deux, trois ou quatre autres sommets manquant au
plus deux voisins dans ce même côté, distincts
entre eux et de \(x,a_*\). On joint chaque paire
successive, en partant de \(x\), par un voisin
commun distinct, autre que \(y\), puis on ajoute
\(a_*y\). La première paire a au moins cinq
voisins communs, et les suivantes au moins treize.
On dispose ainsi de chemins de longueurs 7, 9
et 11 dans le reste. Si les ancres de \(x,y\)
sur \(Z\) sont distinctes, l’arc pair entre elles
est de longueur deux ou quatre. Sinon il est de
longueur zéro. Les deux attaches et le chemin
approprié ferment un \(C_{13}\) dans tous les cas.

## Exclure une clique bleue de taille 12

Supposons que le bloc contienne une clique \(K\) de
taille 12, et notons \(R=B-K\). Un sommet extérieur
a au plus un voisin dans \(K\), car deux attaches
et un chemin hamiltonien dans \(K\) ferment \(C_{13}\).
La 2-connexité du bloc assure qu’une composante de
\(R\) possède deux ancres distinctes dans \(K\).
Choisissons un chemin extérieur \(P\) de longueur
minimale \(p\) entre deux sommets dont les ancres
diffèrent. Si \(p\le 10\), les deux attaches et un
chemin de longueur \(11-p\) dans \(K\) ferment
\(C_{13}\). Ainsi \(p\ge 11\).

Aucun sommet intérieur de \(P\) ne touche \(K\),
sinon il donnerait un chemin plus court vers une
des deux ancres. Le chemin est sans corde. Un
sommet de \(R-P\) a au plus trois voisins sur
\(P\), car deux voisins séparés de trois arêtes
ou plus donneraient un raccourci. Avec \(r=|R|\)
et \(f\) le plafond de Füredi–Gunderson pour un
graphe sans \(C_{13}\), on obtient
\[
e(B)\le 66+(r-10)+p+3(r-p-1)+f(r-p-1).
\]
Le membre de droite décroît en \(p\), puisqu’il
perd deux arêtes dans ses termes linéaires et que
\(f\) est non décroissante. À \(p=11\), il est
inférieur au plancher du bloc pour chacun des
ordres 38 à 49. Cela impose \(\omega(B)\le 11\)
sur toute la branche de maille 3.

Il reste 19 couples ordre–maille. La maille 3
subsiste aux ordres 38 à 49 sous cette borne de
clique, et la maille 5 aux ordres 43 à 49.
