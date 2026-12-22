# Le bloc non biparti d’ordre 37

On reprend la [réduction par blocs](C13-DENSE-BLOCK.md) d’un
contre-exemple sur \(K_{49}\). Soit \(G\) le plus grand bloc bleu,
d’ordre 37 et non biparti. La couleur bleue totalise au moins
392 arêtes. Le budget des autres blocs est au plus 67, donc
\(e(G)\ge325\). Comme sa circonférence est au moins 13,
le [seuil de Brandt](https://www.sciencedirect.com/science/article/pii/S0166218X97000322)
donne \(e(G)\le\lfloor36^2/4\rfloor+1=325\). On est bien dans
le cas d’égalité. Les 67 arêtes restantes imposent le \(K_{12}\)
extérieur et un pont. En effet, sans bloc d’ordre 12, le plafond
avec douze unités serait de 59. Une fois les onze unités du
\(K_{12}\) dépensées, la dernière unité donne le pont, et les deux
blocs doivent saturer leurs plafonds.

## Un retrait passe au-dessus du seuil strict

Par la moyenne des degrés, il existe \(v\in V(G)\) de degré au plus
17, car \(2\cdot325<37\cdot18\). Posons \(H=G-v\). Il a ordre 36
et au moins \(325-17=308\) arêtes. S’il était non biparti, son
budget serait strictement au-dessus du seuil de Brandt à l’ordre
36, soit \(\lfloor35^2/4\rfloor+1=307\). Sa circonférence est au
moins 13 par [Erdős–Gallai](https://arxiv.org/pdf/1704.02866#page=2),
car \(308>6(36-1)=210\). Il contiendrait donc \(C_{13}\).
Ainsi \(H\) est biparti.

Les deux côtés, étant stables bleus, ont au plus 20 sommets.
Ils ont donc l’un des profils \(16+20,17+19,18+18\).
Pour chaque profil, \(pq-308\) majore le nombre de défauts entre
les côtés, et \(p-(pq-308)\) minore le degré minimal pour \(p\le q\).

| Côtés | Défauts au plus | Degré minimal au moins |
| --- | ---: | ---: |
| \(16+20\) | 12 | 4 |
| \(17+19\) | 15 | 2 |
| \(18+18\) | 16 | 2 |

## Un chemin de longueur 11 entre deux extrémités prescrites

Appelons bon un sommet qui manque au plus trois voisins dans le
côté opposé. Il y a au plus quatre autres sommets par côté,
puisque les défauts incidents aux sommets d’un même côté sont
disjoints et qu’il y a au plus seize défauts au total.

Fixons \(x,y\) dans des côtés opposés. Chacun a un bon voisin
différent de l’autre extrémité. Pour une extrémité de degré au
moins six, il suffit d’éviter au plus quatre sommets qui ne sont
pas bons et l’autre extrémité. Pour un degré de trois à cinq,
au moins \(16-5=11\) défauts sont incidents à l’extrémité,
donc au plus cinq défauts ne le sont pas. Parmi ses voisins,
au plus un peut manquer au moins quatre arêtes. Pour un degré
deux, au plus deux défauts ne sont pas incidents à l’extrémité,
donc ses deux voisins sont bons.

Prenons un bon voisin \(b_1\ne y\) de \(x\) et un bon voisin
\(a_1\ne x\) de \(y\). Il reste au moins onze bons sommets par
côté après exclusion de \(x,y\). On construit
\[
x,b_1,a_2,b_2,a_3,b_3,a_4,b_4,a_5,b_5,a_1,y
\]
en choisissant successivement les sept sommets \(a_2,b_2,a_3,b_3,
a_4,b_4,a_5\). Chacun est bon, adjacent au précédent et distinct des
sommets déjà choisis et de l’extrémité réservée \(a_1\).
À chaque choix, on exclut au plus trois défauts et quatre
sommets déjà pris ou réservés. Pour \(b_5\), on prend un bon voisin
commun de \(a_5,a_1\), distinct des quatre \(b_i\) déjà choisis.
Il en reste au moins \(11-6-4=1\). Le chemin a onze arêtes.

Comme \(G\) est non biparti alors que \(H\) est biparti, \(v\) a
un voisin dans chacun des côtés de \(H\). En utilisant ces deux
voisins comme extrémités du chemin, leurs arêtes vers \(v\)
ferment un \(C_{13}\) bleu. Cela exclut l’ordre 37 non biparti.
Le \(K_{12}\) extérieur intervient par le budget initial de
l’égalité. Le retrait et la fermeture se déroulent dans le
grand bloc, sans recherche de coloriages.

Avec le [pontage biparti 37 à 39](C13-BIPARTITE37-39.md), les seuls
ordres restants du plus grand bloc bleu sont \(38,\ldots,49\),
tous non bipartis. La borne générale de Ramsey pour \(C_{13}\)
reste ouverte.
