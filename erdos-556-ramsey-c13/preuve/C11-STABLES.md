# Erdős #556 · Grands stables autour de \(C_{11}\)

Dans tout 3-coloriage de \(K_{4\ell-3}\) sans \(C_\ell\) monochromatique,
pour \(\ell\ge11\) impair, chaque graphe de couleur a un nombre
d’indépendance au plus \(2\ell-5\). À \(\ell=11\), la borne est 17.
Un stable de taille 17 à cet ordre ne peut pas non plus donner une
décomposition \(8+8\) après le retrait d’un sommet dans le théorème
de stabilité bicolore. La preuve prolonge l’argument d’answer-4 du dossier C9 (renvoi historique ; l’argument utilisé ici est développé dans la présente note).

## Coupes entre deux cliques

Écrivons \(\ell=2m+1\), avec \(m\ge5\), et appelons bleu et vert les deux
couleurs présentes sur un éventuel stable rouge. Le théorème 2 de
Nikiforov et Schelp, appliqué à ce stable d’ordre \(2\ell-4\) avec
\(\beta=4/\ell\), donne deux cliques bleues \(A,B\) après retrait d’un
sommet \(q\). La coupe entre les cliques est verte complète. Les deux
tailles possibles sont \((\ell-4,\ell-1)\) et \((\ell-3,\ell-2)\),
puisque leur somme est \(2\ell-5\) et qu’une clique bleue a au plus
\(\ell-1\) sommets. [Nikiforov et Schelp, théorème 2](https://arxiv.org/pdf/math/0602627#page=2)

Dans le premier cas, si \(q\) voit un sommet vert de chaque côté, un
chemin vert de longueur \(2m-1\) entre ces voisins ferme un \(C_\ell\).
Le sommet \(q\) voit donc un côté entièrement en bleu. Le côté de
taille \(\ell-1\) formerait alors une clique bleue de taille \(\ell\),
donc \(q\) rejoint le côté de taille \(\ell-4\). Deux voisins bleus
de \(q\) sur le grand côté fermeraient un \(C_\ell\) avec un chemin
hamiltonien bleu de ce côté. La nouvelle coupe entre des cliques de
tailles \((\ell-3,\ell-1)\) manque donc d’au plus une arête verte.

Nous prouvons ci-dessous qu’un tel noyau est impossible, plus
généralement dès que les deux cliques ont des tailles dans
\(\{\ell-3,\ell-2,\ell-1\}\), et que la coupe est verte complète ou
que toutes ses arêtes manquantes se trouvent sur un même sommet qui
conserve au moins deux voisins verts vers l’autre côté. Dans le noyau,
les paires de sommets de côtés opposés ont un chemin vert de longueur
\(2m-1\). Les paires distinctes du même côté ont un chemin vert de
longueur \(2m-2\). Si le sommet qui porte les arêtes manquantes est
une extrémité, commencer par un de ses voisins verts, distinct de
l’autre extrémité. Si ce sommet est libre, l’éviter. Les autres
sommets complètent le chemin alterné, qui utilise au plus \(m\)
sommets de chaque côté.

## Attaches bleues et chemins rouges

Fixons un côté \(D\). Pour un sommet extérieur \(v\), notons \(B_D(v)\)
l’ensemble de ses voisins bleus dans \(D\). Dans une clique bleue,
une famille d’arêtes formant une forêt de chemins se prolonge en un
cycle hamiltonien, en orientant les chemins et en reliant leurs
extrémités dans un ordre quelconque. On peut alors remplacer chaque
arête choisie par les deux arêtes bleues passant par son sommet
extérieur. Si \(|D|=\ell-j\), cette insertion de \(j\) sommets
donnerait un \(C_\ell\).

- Si \(|D|=\ell-1\), chaque sommet extérieur a au plus un voisin bleu.
- Si \(|D|=\ell-2\), au plus un sommet extérieur a plus de deux voisins
  bleus. En effet, un tel sommet et un autre sommet à au moins deux
  voisins bleus pourraient choisir deux arêtes distinctes, qui
  forment une forêt de chemins. Après retrait de l’éventuel sommet
  exceptionnel, deux ensembles \(B_D(v)\) de taille deux sont égaux.
- Si \(|D|=\ell-3\) et au plus deux sommets extérieurs ont au moins
  trois voisins bleus, les retirer. Si au moins trois en ont au
  moins trois, ils ont tous le même voisinage bleu \(T\) de taille
  trois. En effet, parmi trois triplets choisis dans leurs voisinages,
  deux triplets différents permettent de choisir deux arêtes
  disjointes, une dans chacun. Le troisième triplet offre une arête
  distincte des deux premières, ce qui donne une forêt de trois
  arêtes. Si les trois voisinages ne sont pas tous le même triplet,
  on peut choisir les triplets de cette façon. De plus, tout voisinage
  bleu de taille exactement deux est contenu dans \(T\). Sinon sa
  seule arête et deux arêtes de \(T\) forment une forêt de chemins,
  en choisissant comme sommet de degré deux de ces deux arêtes un
  sommet de \(T\) évité par la première.

En tout, on retire au plus \(\ell-1-|D|\) sommets par côté. Pour les
sommets retenus, l’union des voisinages bleus de toute paire est de
taille au plus quatre. Dans chaque groupe de trois sommets extérieurs
retenus, il existe une paire dont l’union des voisinages bleus est
de taille au plus trois. Dans le cas où les voisinages sont tous
de taille au plus deux, un échec exigerait trois paires disjointes
qui fourniraient les trois arêtes d’insertion. Dans le cas du triplet
commun, deux des trois sommets sont dans la même classe, celle des
triplets ou celle des voisinages de taille au plus deux.

Dans un groupe de sommets extérieurs sans arêtes vertes vers \(D\),
deux sommets ont donc au moins \(|D|-4\ge m-1\) voisins rouges
communs dans \(D\). Toute suite de \(m\) sommets distincts du groupe
peut être reliée par un chemin rouge de longueur \(2m-2\), en
choisissant un représentant distinct pour chacun des \(m-1\) couples
consécutifs. Sur \(m+1\) sommets distincts, on peut aussi relier deux
extrémités fixées par un chemin de longueur \(2m\). Parmi les
\(m-1\ge4\) sommets intérieurs, choisir une paire dont les voisinages
bleus ont une union de taille au plus trois. La placer
consécutivement. Son ensemble de représentants rouges a au moins
\(|D|-3\ge m\) éléments. Tous les autres ensembles en ont au
moins \(m-1\), ce qui suffit pour Hall.

## Fermeture sur les sommets extérieurs

La somme des tailles du noyau et des retraits est au plus
\(2\ell-2\). Retenons exactement \(2\ell-1=4m+1\) sommets
extérieurs. Chacun évite le vert vers au moins un côté, par les
chemins verts de longueur \(2m-1\) dans le noyau. Affectons les
sommets suivant un côté sans vert. Appelons \(X\) le plus grand
groupe, \(Y\) l’autre, et \(A,B\) leurs côtés respectifs. Ainsi
\(|X|\ge\ell\). Un groupe de taille au moins \(m+1\) est rouge
indépendant, puisque toute arête rouge fermerait le chemin de
longueur \(2m\) du paragraphe précédent.

Soit \(W\subseteq X\) l’ensemble des sommets ayant au plus un
voisin vert dans \(B\). Pour \(w\in W\), \(y\in Y\), ils ont au
moins \(|B|-5\ge3\) voisins rouges communs dans \(B\), puisque
leurs voisinages bleus y ont une union de taille au plus quatre et
\(y\) n’a aucun voisin vert dans \(B\). Les sommets de \(X\setminus W\)
forment une clique bleue. Ils n’ont aucune arête rouge dans \(X\),
et on ferme toute arête verte entre deux d’entre eux via deux
voisins verts distincts dans \(B\) et un chemin de longueur
\(2m-2\). En particulier \(W\) est non vide.

Pour \(x\in X\), \(y\in Y\), si \(w\in W\setminus\{x\}\),
relier \(x\) à \(w\) en rouge par un chemin de longueur \(2m-2\)
via \(A\) et d’autres sommets de \(X\), puis ajouter deux arêtes
rouges de \(w\) à \(y\) via \(B\). Cela interdit une arête rouge
\(xy\).

- Si \(|W|\ge2\), cette règle interdit tout rouge entre \(X\) et
  \(Y\). Pour toute arête rouge \(y_1y_2\) dans \(Y\), prendre deux
  sommets distincts \(w_1,w_2\) de \(W\) et deux représentants
  distincts dans \(B\) pour \(y_1,w_1\) et \(w_2,y_2\). Relier
  \(w_1,w_2\) par un chemin rouge de longueur \(2m-4\), avec
  \(m-2\) représentants distincts dans \(A\) et \(m-3\)
  intermédiaires dans \(X\). Les deux rallonges via \(B\)
  donnent un chemin rouge de longueur \(2m\) qui ferme \(y_1y_2\).
- Si \(W=\{w\}\), alors \(|X|\le(\ell-1)+1=\ell\), d’où
  \(|X|=\ell\) et \(|Y|=\ell-1\). Le groupe \(Y\) est rouge
  indépendant. Pour exclure un éventuel \(wy\) rouge, choisir
  \(m-1\) autres sommets dans \(Y\), ordonnés entre \(w\) et \(y\).
  La première intersection rouge dans \(B\) a au moins trois
  éléments. Les \(m-1\) autres en ont au moins \(m-1\), et au
  moins l’une en a \(m\) grâce à une paire consécutive judicieusement
  choisie parmi les intermédiaires. Ces tailles vérifient Hall
  et donnent un chemin rouge de longueur \(2m\).

Dans les deux cas, \(X\cup Y\) est un stable rouge de taille
\(2\ell-1\). Son coloriage bicolore contient un \(C_\ell\)
monochromatique par \(R(C_\ell,C_\ell)=2\ell-1\). Ceci termine
la contradiction et donne \(\alpha\le2\ell-5\) dans chaque couleur.
[Bondy et Erdős](https://www.renyi.hu/~p_erdos/1973-22.pdf)

## Ce qui reste pour un stable de taille 17

À \(\ell=11\) et à l’ordre 17 du stable, le théorème de stabilité
avec \(\beta=5/11\) donne trois paires de tailles après retrait du
sommet \(q\). Les noyaux \((8,8)\) sont exclus par la fermeture
ci-dessus. Pour \((7,9)\), si \(q\) rejoint la clique de sept et
possède au moins deux voisins verts vers la clique de neuf, le
noyau \((8,9)\) est exclu par la même fermeture. Dans le cas
\((6,10)\), \(q\) rejoint la clique de six et a au plus un voisin
bleu vers la clique de dix.

Il reste donc les noyaux \((7,10)\) après réinsertion de \(q\),
et le cas \((7,9)\) où \(q\) rejoint le petit côté mais a au
plus un voisin vert vers le grand côté. Pour viser
\(R_3(C_{11})\le41\), la prochaine question est de coupler les
attaches d’un côté de taille sept avec celles du grand côté.
Sur ce petit côté, il faudrait insérer quatre sommets
extérieurs pour fermer un \(C_{11}\) bleu.

## Le cas où le \(K_7\) reçoit au moins quatre fortes attaches bleues

Pour \(C_{11}\), considérons un côté bleu \(D=K_7\). Soient quatre
sommets extérieurs avec au moins quatre voisins bleus chacun. Le
rejeu vérifie exactement les \(73\,815\) multiensembles de quatre
4-sous-ensembles de \(D\). Tous, sauf ceux qui répètent quatre fois
le même quadruplet, permettent de choisir quatre arêtes distinctes
formant une forêt de chemins. Leur insertion donne un \(C_{11}\)
bleu. Par monotonie, les quatre voisinages doivent être exactement
le même quadruplet \(T\), car un voisinage de taille supérieure
permettrait deux choix différents. En répétant le test avec
n’importe quels quatre sommets à au moins quatre voisins bleus,
on obtient le même \(T\).

Le rejeu vérifie également trois copies de \(T\) et une paire non
contenue dans \(T\). Les quatre arêtes d’insertion existent pour
chacune des 15 paires de ce type dans \(D\). Dès lors, tout sommet
extérieur qui a au moins deux voisins bleus dans \(D\) les a dans
\(T\), en utilisant trois autres sommets à voisinage \(T\).

Supposons en outre que la coupe de \(D\) vers l’autre clique \(B\)
fournisse les chemins verts de longueur neuf entre côtés opposés et
de longueur huit entre deux sommets du même côté. Soit \(H\)
l’ensemble des sommets au profil \(T\) qui ont au moins deux voisins
verts dans \(B\). Chacun voit \(U=D\setminus T\) entièrement en
rouge, car un voisin vert dans \(D\) fermerait un \(C_{11}\) via
un voisin vert dans \(B\) et un chemin vert de longueur neuf.

Entre \(x,y\in H\) distincts, une arête verte se ferme par un
chemin vert de longueur huit dans la coupe, avec deux voisins
verts distincts de \(x\) et \(y\) dans \(B\). Une arête bleue se
ferme également. Pour deux autres sommets \(h_1,h_2\) au profil
\(T\), utiliser le chemin bleu de longueur dix
\[
  x,t_1,h_1,t_2,u_1,u_2,u_3,t_3,h_2,t_4,y .
\]
Ainsi \(H\) forme une clique rouge entièrement reliée en rouge à
\(U\). Huit sommets de \(H\) suffiraient pour un cycle rouge de
longueur huit dont trois arêtes permettent d’insérer les trois
sommets de \(U\). On en déduit \(|H|\le7\) sous ces hypothèses.

## Rejeu des calculs finis

Le script vérifie exactement les configurations de trois et quatre arêtes
d’insertion, les budgets de stabilité et les conditions de Hall
aux plus petites tailles de noyau. Les arguments sur les
coloriages complets sont donnés ci-dessus.

~~~sh
python3 -B verify-stable-attachments.py | cmp - stable-attachments-certificate.json
~~~
