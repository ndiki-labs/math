# Erdős #556 · Exclusion du noyau \(9+12\)

Soient \(m\ge6\) et \(\ell=2m+1\). Dans le cadre du
[couplage des trois couleurs](C13-COUPLAGE-TROIS-COULEURS.md),
on suppose que \(A\) et \(B\) sont deux cliques bleues de
tailles \(2m-3\) et \(2m\), avec au plus une arête non verte
entre elles. On garde la partition \(A\sqcup B\sqcup S\sqcup T\)
de \(K_{8m+1}\), la borne d’indépendance \(4m-3\) dans chaque
couleur et la réserve \(Z\subseteq S\) de taille au moins
\(2m+4\). Les sommets de \(Z\) manquent au plus deux voisins
rouges dans \(B\). Posons \(X=A\cup T\). Il est indépendant
en vert et \(S\) est indépendant en rouge.

## Chemins prescrits

Entre deux sommets distincts de \(S\), on dispose de chemins
rouges de longueurs \(2m-2\) et \(2m-4\), avec les intermédiaires
dans \(B\cup S\). On choisit respectivement \(m-2\) ou \(m-3\)
sommets de \(Z\), distincts des extrémités. Pour les deux paires
consécutives aux extrémités, on choisit deux représentants rouges
distincts dans \(B\), puisque chaque paire a au moins deux voisins
communs. Les paires intérieures ont au moins \(2m-4\) représentants
possibles. On peut donc compléter avec des représentants distincts.

Entre deux sommets distincts de \(X\), un chemin vert de longueur
\(2m-2\) utilise \(m-2\) autres sommets de \(A\) et
\(m-1\) représentants dans \(B\). Chaque paire consécutive
a un sommet dans \(A\), donc au moins \(2m-5\ge m-1\) voisins
verts communs dans \(B\). Entre \(x\in X\) et \(b\in B\), on
peut prescrire un chemin vert de longueur \(2m-1\). On choisit
\(m-1\) sommets de \(A\) différents de \(x\) qui voient tout
\(B\) en vert. On commence en \(x\) vers un voisin vert dans
\(B\) distinct de \(b\), et on termine au sommet prescrit \(b\).
Il y a suffisamment de sommets, car \(2m-5\ge m-1\).

Ainsi, un \(s\in S\) qui a un voisin vert dans \(X\) ne peut avoir
aucun voisin vert dans \(B\). Les deux attaches et le chemin vert
entre côtés opposés formeraient un \(C_\ell\).

## Plafond de la clique bleue dans \(S\)

Posons \(V=\{s\in S:d_{\mathrm{vert}}(s,X)\ge2\}\).
Une arête verte entre deux sommets de \(V\) se fermerait par deux
représentants verts distincts dans \(X\), reliés par le chemin
de longueur \(2m-2\). Comme \(S\) est indépendant en rouge,
\(V\) est une clique bleue.

Supposons que \(V\) contienne une clique \(D\) de taille
\(2m-2=\ell-3\). La coupe \(B,D\) est rouge ou bleue.
Deux arêtes bleues disjointes de cette coupe donneraient un
\(C_\ell\) bleu, en utilisant une arête dans \(D\) et un chemin
de longueur \(2m-2\) dans \(B\). Les arêtes bleues de la coupe
forment donc une étoile. Si son centre est dans \(D\), elle
a au plus une arête, par la borne d’attache bleue vers la
clique \(B\) d’ordre \(2m\). Si son centre est dans \(B\), on
retire ce sommet et on obtient une coupe rouge complète entre
deux cliques bleues de tailles \(2m-1\) et \(2m-2\). Dans
chaque cas, on applique, en échangeant rouge et vert,
[l’exclusion des deux cliques à coupe presque complète](C11-STABLES.md#coupes-entre-deux-cliques).
Les tailles et l’unique arête manquante éventuelle satisfont
les hypothèses de cette exclusion. Il vient
\[
|V|\le 2m-3 .
\]

## Attaches vers \(A\) et fermeture de la branche

Dans la clique bleue \(A\), choisissons une forêt linéaire
maximale en nombre d’arêtes dont chacune a un témoin extérieur
différent relié en bleu à ses deux extrémités. Quatre arêtes
munies de témoins distincts permettraient quatre insertions
dans un cycle hamiltonien de la clique, donnant un \(C_\ell\) bleu.
La forêt a donc \(j\le3\) arêtes. Appelons \(E\) ses
\(j\) témoins. Dans chaque composante, gardons une extrémité
seulement, ainsi que tous les sommets isolés de la forêt.
L’ensemble \(A_0\) conservé vérifie \(|A_0|=|A|-j\ge2m-6\).
Tout extérieur hors de \(E\) a au plus une attache bleue
vers \(A_0\). Deux attaches vers des extrémités de composantes
distinctes ajouteraient une arête à la forêt linéaire.

Soit \(H=(S\setminus V)\setminus E\). On a
\[
h=|H|\ge(2m+4)-(2m-3)-3=4.
\]
Chaque sommet de \(H\) a au plus une attache verte vers \(A_0\)
par définition de \(V\), et au plus une bleue par la forêt.
Il en a donc au moins \(|A_0|-2\) rouges.
Posons \(P=\{a\in A_0:d_{\mathrm{rouge}}(a,S)\ge2\}\) et \(p=|P|\).
Le comptage des incidences entre \(H\) et \(A_0\) donne
\[
h(|A_0|-2)\le ph+(|A_0|-p),\qquad p\ge |A_0|-2\ge4,
\]
la seconde inégalité utilisant \(h\ge4\) et l’intégralité.

Si \(t\in T\setminus E\) a une attache rouge vers \(S\), alors
tout \(a\in P\) doit lui être relié en bleu. En effet,
\(X\) est indépendant en vert et une arête rouge \(at\) se
fermerait par deux représentants rouges distincts dans \(S\)
et un chemin rouge de longueur \(2m-2\). Ceci contredit la
borne d’une attache bleue vers \(A_0\). Donc les arêtes
de \(T\setminus E\) vers \(S\) évitent le rouge.

Or \(|S|+|T\setminus E|\ge4m+1>4m-3\). Une arête rouge
\(tt'\) doit donc exister dans \(T\setminus E\).
Chaque extrémité est rouge vers tout \(P\) sauf au plus
un sommet. Choisissons deux voisins rouges distincts
\(a,a'\in P\), puis deux voisins rouges distincts \(s,s'\in S\)
respectivement de \(a,a'\). On joint \(s\) à \(s'\)
par le chemin rouge de longueur \(2m-4\) déjà établi.
Le cycle formé par \(tt'\), les quatre attaches et ce
chemin est un \(C_\ell\) rouge. Les sommets introduits
dans les quatre attaches sont distincts des intérieurs
du chemin, par la disjonction de \(A,B,S,T\).

## Application à C₁₃

Pour \(m=6\), ceci exclut le noyau \(9+12\) pour les six
couples \((|S|,|T|)=(16,12),\ldots,(21,7)\). Cela exclut
aussi, pour tout \(m\ge6\), le noyau \((\ell-5,\ell-1)\)
issu d’un stable de taille \(2\ell-5\), après réinsertion
du sommet écarté par la stabilité bicolore. Cette réinsertion
donne une coupe avec au plus une arête bleue, par le
[même raisonnement que pour \(C_{13}\)](C13-COUPLAGE-TROIS-COULEURS.md#premier-test-à-lordre-49).
Les autres branches de la borne pour \(C_{13}\) restent ouvertes.
