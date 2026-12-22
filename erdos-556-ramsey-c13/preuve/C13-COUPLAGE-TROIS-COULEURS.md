# Erdős #556 · Deux stables couplés par une clique bleue

Soit \(m\ge6\) et \(\ell=2m+1\). Dans un 3-coloriage de
\(K_{8m+1}\) sans \(C_\ell\) monochromatique, la
[borne d’indépendance](C11-STABLES.md) donne
\(\alpha\le4m-3\) dans chaque couleur. Les couleurs
sont appelées rouge, bleue et verte.

## Hypothèses locales

Soient \(A,B\) deux ensembles disjoints, avec \(|A|=a\ge m\),
\(|B|=2m\), aucune arête verte dans \(A\), une clique bleue
sur \(B\) et toutes les arêtes entre \(A\) et \(B\) vertes.
On admet également une unique arête non verte dans la coupe
si \(a\ge m+1\).
Posons \(U=V\setminus(A\cup B)\). On note \(d_C(x,B)\)
le nombre de voisins de couleur \(C\) dans \(B\).

Tout \(x\in U\) vérifie \(d_{\mathrm{bleu}}(x,B)\le1\).
Deux voisins bleus distincts se relieraient par un chemin
hamiltonien dans \(B\), fermé par \(x\) en un \(C_\ell\).

Tout sommet extérieur qui voit \(B\) en vert évite le
vert vers \(A\). Deux voisins verts sur des côtés opposés
se relient dans la coupe par un chemin vert de longueur
\(2m-1\), qui se referme par le sommet extérieur. Soit
\(G=\{x\in U:d_{\mathrm{vert}}(x,B)\ge2\}\).
Deux sommets de \(G\) ont des représentants verts
distincts dans \(B\). S’ils sont reliés en vert, on ferme
l’arête via ces représentants et un chemin alterné
de longueur \(2m-2\) dans la coupe. Ce chemin utilise
\(m\) sommets de \(B\) et \(m-1\) de \(A\).
Si une arête de coupe manque, évitons son extrémité dans
\(A\) pour le chemin de longueur \(2m-2\). Pour le chemin
de longueur \(2m-1\), on peut également l’éviter, sauf si
c’est l’extrémité prescrite dans \(A\). Dans ce cas, on
commence par un sommet de \(B\) qui diffère de son unique
non-voisin vert et de l’extrémité prescrite dans \(B\),
puis on prend les autres sommets de \(A\) parmi ceux qui
voient tout \(B\) en vert.
Ainsi \(A\cup G\) est indépendant en vert.

## Partition et fermeture des chemins rouges

Soit \(Z=U\setminus G\). La borne d’indépendance donne
\[
|Z|\ge (8m+1-a-2m)-(4m-3-a)=2m+4.
\]
Tout sommet de \(Z\) manque au plus deux voisins rouges
dans \(B\), puisqu’il a au plus une attache bleue et
au plus une attache verte vers ce côté.

Posons
\[
S=\{x\in U:d_{\mathrm{rouge}}(x,B)\ge4\},
\qquad T=U\setminus S.
\]
On a \(Z\subseteq S\). Pour deux sommets distincts
\(x,y\in S\), choisissons \(m-1\) sommets distincts de
\(Z\setminus\{x,y\}\) et plaçons-les entre \(x\) et \(y\).
Les deux paires consécutives aux extrémités ont chacune
au moins deux voisins rouges communs dans \(B\).
On leur assigne deux représentants distincts.
Chaque paire intérieure a au moins \(2m-4\ge m\)
représentants rouges possibles. On choisit ensuite
les \(m-2\) représentants intérieurs distincts en
évitant ceux déjà pris. On obtient un chemin rouge
simple de longueur \(2m\) entre \(x\) et \(y\). Leur
arête ne peut donc pas être rouge. **\(S\) est un
stable rouge**.

Chaque sommet de \(T\) a au plus trois attaches
rouges et une bleue vers \(B\), donc au moins
\(2m-4\) vertes. En particulier \(T\subseteq G\)
et **\(A\cup T\) est un stable vert**. Puisque les
deux stables ont au plus \(4m-3\) sommets, on obtient
\[
2m+4\le |S|\le4m-3,\qquad
2m+4-a\le |T|\le4m-3-a.
\]

## Premier test à l’ordre 49

Pour \(m=6\), un stable rouge de taille 21 relève
du [théorème 2 de Nikiforov et Schelp](https://arxiv.org/pdf/math/0602627#page=2).
On prend \(\beta=5/13\le6/13\). Après retrait d’un
sommet du stable, on a deux cliques bleues et une
coupe verte complète, avec les tailles \((8,12)\),
\((9,11)\) ou \((10,10)\). Le noyau \((10,10)\) est exclu
par la [fermeture sur les sommets extérieurs](C11-STABLES.md#fermeture-sur-les-sommets-extérieurs).
Dans le noyau \((8,12)\), le sommet retiré du stable rouge
ne peut toucher en vert les deux côtés, grâce au chemin
de longueur 11 entre côtés opposés. Il ne peut être
entièrement bleu vers la clique de taille 12, car il
donnerait un \(C_{13}\) bleu. Il rejoint donc en bleu
la clique de taille huit. Vers \(B\), il a au plus une
arête bleue, par le chemin hamiltonien de \(B\).
On applique ainsi le lemme avec \(a=9\) et \(|B|=12\),
avec au plus une arête non verte dans la coupe. Il reste
\[
|U|=28,\qquad 16\le|S|\le21,\qquad 7\le|T|\le12.
\]
Chaque sommet de \(T\) a au moins huit attaches
vertes vers \(B\). Les deux bornes sur \(S,T\)
sont compatibles. La preuve donne une réduction
à trois couleurs pour la branche du grand côté,
en vue d’un couplage ultérieur avec les attaches
vers \(A\) et les arêtes entre \(S\) et \(T\).
