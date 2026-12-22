# Chemins alternés depuis le bloc extérieur de C₁₃

Dans le profil du [bloc bleu d’ordre 36](C13-DENSE-BLOCK.md), les
sommets du bloc bleu d’ordre 12 hors du premier bloc sont dans une
même composante bleue extérieure. En effet, les deux blocs partagent
au plus un sommet, et le bloc d’ordre 12 privé de ce sommet reste
connexe, même s’il manque une arête. Cette composante a au plus
un voisin dans le bloc d’ordre 36. Prenons exactement onze de ses
sommets dans le bloc d’ordre 12 pour former \(W_0\). Retirons son
éventuel voisin bleu des côtés \(A,B\) du bloc d’ordre 36. On a
\(|A|+|B|\ge35\). Chacune des coupes de \(W_0\) vers ces côtés est
entièrement rouge ou verte, ainsi que les arêtes internes de \(A\)
et de \(B\). Les éventuels défauts dans les deux blocs bleus
n’interviennent plus dans ces coupes.

## Des extrémités aux cinq intersections

Fixons une couleur \(c\), une arête \(xy\) interne à \(A\) de couleur
\(c\) et six sommets distincts \(w_1,\ldots,w_6\) de \(W_0\).
Supposons \(xw_1,yw_6\) de couleur \(c\). Pour \(i=1,\ldots,5\),
posons \(D_i=B\cap N_c(w_i)\cap N_c(w_{i+1})\).
Le chemin
\[
x,w_1,b_1,w_2,b_2,w_3,b_3,w_4,b_4,w_5,b_5,w_6,y
\]
existe précisément lorsque les \(D_i\) ont des représentants
distincts \(b_1,\ldots,b_5\). En particulier, si chaque \(D_i\) a au
moins cinq sommets, on les choisit successivement. Le chemin a
12 arêtes et se ferme par \(xy\). On peut échanger \(A,B\) et
rouge, vert. Si les intermédiaires sont autorisés dans les deux côtés,
on remplace \(B\) par \((A\cup B)\setminus\{x,y\}\).

## Portée du critère avec une seule arête interne

Même avec les deux coupes entièrement colorées, elles ne forcent
pas, à elles seules, un cycle constitué de douze arêtes alternées
et d’une seule arête interne. Partageons \(W_0=L\sqcup M\) de tailles
5 et 6. Dans chacun des deux côtés, répartissons les sommets en
deux types \(U,V\), tous deux présents dans chaque côté. Colorons
\(L-U\) et \(M-V\) en rouge, \(L-V\) et \(M-U\) en vert. Les arêtes
internes à un type \(U\) dans chaque côté sont rouges, celles d’un
type \(V\) sont vertes. Les arêtes entre types dans chaque côté
peuvent être de l’une ou l’autre couleur.

Un chemin rouge de 12 arêtes qui alterne entre \(W_0\) et \(A\cup B\)
doit utiliser six sommets du même groupe de \(W_0\). Il reste donc dans
\(M\cup V\) et ses extrémités internes au même côté ne peuvent être
jointes en rouge. De même, un tel chemin vert reste dans \(M\cup U\)
et ne se ferme pas par une arête verte interne au même côté.
Ce patron n’est pas un contre-exemple à la borne de Ramsey.
Le lemme qui suit en exclut même une version avec défauts.

## Une famille d’attaches presque uniformes est exclue

Soit \(T\subseteq A\cup B\) de taille \(t\), et partageons \(W_0\) en
deux groupes, de tailles \(s\) et \(11-s\), avec \(2\le s\le5\).
Supposons que chaque sommet du petit groupe voit \(T\) dans une
couleur \(c\), et que chaque sommet du grand groupe le voit dans
l’autre couleur \(c'\), avec au plus \(q\) exceptions par sommet de
\(W_0\). Les ensembles d’exceptions peuvent différer d’un sommet à
l’autre. Alors un \(C_{13}\) rouge ou vert est forcé dès que
\[
t\ge 2q+7
\qquad\text{et}\qquad
t-\lfloor6q/5\rfloor-sq\ge13-s. \tag{1}
\]

Choisissons six sommets du grand groupe. Un sommet de \(T\) qui a moins
de deux attaches de couleur \(c'\) vers ces six sommets consomme au
moins cinq des \(6q\) exceptions. On peut en écarter au plus
\(\lfloor6q/5\rfloor\). Pour tout couple distinct \(x,y\) restant
dans un même côté, on peut choisir des attaches distinctes vers le
groupe de six, puis ordonner le groupe avec ces extrémités.

Deux membres de ce groupe de six ont au moins \(t-2q\) voisins
communs de couleur \(c'\) dans \(T\). Après exclusion de \(x,y\),
il en reste au moins cinq. La construction précédente, avec les
intermédiaires dans les deux côtés, donne un chemin de longueur 12
de couleur \(c'\). Si \(T\) compte au moins \(2q+5\) sommets dans
le côté opposé à \(x,y\), on peut même choisir les cinq
intermédiaires dans ce seul côté. En l’absence de \(C_{13}\),
les arêtes internes aux deux morceaux restants de \(T\) sont donc
toutes de couleur \(c\).

Retirons maintenant de \(T\) les sommets touchés par une exception
dans le petit groupe. On écarte au plus \(sq\) sommets de plus.
Par (1), il en reste au moins \(13-s\) tous reliés au petit groupe
dans la couleur \(c\). Choisissons \(13-s\) d’entre eux et divisons-les
en \(s\) suites non vides, chacune dans un seul côté. Il suffit de
séparer d’abord les deux côtés, puis de découper les suites, car
\(2\le s\le 13-s\). Les suites sont des chemins monochromes. En les
reliant en cercle par les \(s\) sommets distincts du petit groupe,
on obtient un \(C_{13}\) de couleur \(c\). Ce cycle utilise
\(13-2s\) arêtes internes et \(2s\) arêtes de la coupe.

Le seuil est \(t\ge14\) pour \(q=1\) et \(t\ge15+s\) pour \(q=2\).
Le patron exact ci-dessus est exclu en choisissant le plus grand type,
de taille au moins 18, et en prenant \(s=5,q=0\). Plus généralement,
le résultat couvre toute division en deux types complémentaires,
avec au plus un défaut par sommet de \(W_0\) vers le type choisi,
et \(2\le s\le5\). La [vérification des seuils](verifier-c13-w0.py)
n’engendre aucun graphe. Les profils de voisinage quelconques
et l’exclusion bleue à l’ordre 36 restent ouverts.
