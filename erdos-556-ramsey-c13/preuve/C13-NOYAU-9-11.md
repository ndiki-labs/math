# Erdős #556 · Le sommet spécial du noyau \(9+11\)

Soit \(m\ge6\), \(\ell=2m+1\) et supposons que les trois
couleurs de \(K_{8m+1}\) évitent \(C_\ell\). La
[borne acquise](C11-STABLES.md) est \(\alpha\le4m-3\)
dans chaque couleur. On examine un stable rouge formé
de deux cliques bleues \(A,B\) de tailles \(2m-3,2m-1\)
avec coupe verte complète, et d’un sommet \(q\).

## Attaches imposées par le sommet \(q\)

Dans la coupe verte \(A,B\), deux sommets placés sur des
côtés opposés se relient par un chemin vert de longueur
\(2m-1\). Si \(q\) a des attaches vertes des deux côtés,
elles ferment un \(C_\ell\). Ainsi, \(q\) est entièrement
bleu vers au moins un côté. S’il est entièrement bleu
vers \(B\), sa valence bleue vers \(B\) est \(2m-1\).
Sinon, \(q\) rejoint \(A\) en bleu. Si \(q\) a au moins
deux attaches vertes vers \(B\), on obtient alors deux
cliques bleues de tailles \(2m-2\) et \(2m-1\). Toutes
les arêtes non vertes de la coupe touchent \(q\), qui
garde au moins deux attaches vertes. C’est le
[cas exclu des deux cliques](C11-STABLES.md#coupes-entre-deux-cliques).
Ainsi, dans tous les cas encore possibles,
\[
d_{\mathrm{bleu}}(q,B)\ge2m-2.
\]

Posons \(U=V(K_{8m+1})\setminus(A\cup B\cup\{q\})\).
Si un \(u\in U\) a deux attaches bleues dans \(B\), on
choisit deux arêtes distinctes de cette clique, chacune
dans le support bleu de l’un des deux sommets \(u,q\).
C’est possible car le support de \(q\) a au moins trois
éléments. Ces deux arêtes forment une forêt linéaire.
On les prolonge en un cycle hamiltonien de \(B\), puis
on insère \(u,q\) sur les deux arêtes choisies. On obtient
un \(C_\ell\) bleu. Chaque sommet de \(U\) a donc au plus
une attache bleue vers \(B\). On garde désormais les
deux côtés d’origine, qui ont une coupe verte complète.

## Partition de l’extérieur

Soit \(G=\{u\in U:d_{\mathrm{vert}}(u,B)\ge2\}\).
La coupe verte fournit des chemins de longueur \(2m-1\)
entre côtés opposés et de longueur \(2m-2\) entre deux
sommets de \(B\). Le premier interdit une arête verte
d’un sommet de \(G\) vers \(A\). Le second interdit une
arête verte entre deux sommets de \(G\), en choisissant
deux représentants verts distincts dans \(B\).
Ainsi \(A\cup G\) est un stable vert. Avec \(Z=U\setminus G\),
\[
|U|=4m+4,\qquad
|Z|\ge (4m+4)-(4m-3-|A|)=2m+4.
\]
Chaque \(z\in Z\) manque au plus deux voisins rouges dans
\(B\), une arête pouvant être bleue et une autre verte.

Posons \(S=\{u\in U:d_{\mathrm{rouge}}(u,B)\ge4\}\),
\(T=U\setminus S\) et \(X=A\cup T\). On a \(Z\subseteq S\).
Entre deux sommets de \(S\), on peut prescrire des chemins
rouges alternés dans \(S\cup B\) de longueurs \(2m\),
\(2m-2\) et \(2m-4\). On prend respectivement \(m-1\),
\(m-2\) et \(m-3\) sommets intermédiaires dans \(Z\).
Les deux paires consécutives aux extrémités ont chacune
au moins deux voisins rouges communs dans \(B\).
On leur réserve deux représentants distincts. Les
paires intérieures ont chacune au moins
\(|B|-4=2m-5\ge m\) voisins rouges communs dans \(B\).
On choisit les autres représentants distincts en
évitant ceux déjà réservés.

Le chemin rouge de longueur \(2m\) montre que \(S\)
est un stable rouge. Tout \(t\in T\) a au plus trois
attaches rouges et au plus une bleue vers \(B\), donc
au moins \(2m-5\) vertes. Ainsi \(T\subseteq G\) et
\(X\) est un stable vert. Pour \(m=6\), on retrouve
\(|S|+|T|=28\), \(16\le|S|\le21\), \(7\le|T|\le12\).

## Plafond de la clique bleue et fermeture rouge

Entre deux sommets de \(X\), un chemin vert de longueur
\(2m-2\) se construit avec \(m-2\) intermédiaires de \(A\).
Chaque paire consécutive rencontre \(A\) et a au moins
\(2m-5\ge m-1\) représentants verts possibles dans \(B\).
On peut aussi joindre \(x\in X\) à \(b\in B\) par un
chemin vert de longueur \(2m-1\), en prenant \(m-1\)
autres sommets de \(A\), et en commençant vers un voisin
vert de \(x\) dans \(B\) distinct de \(b\).

Notons \(V=\{s\in S:d_{\mathrm{vert}}(s,X)\ge2\}\).
Une arête verte dans \(V\) se fermerait par deux
représentants verts distincts dans \(X\) et un chemin
de longueur \(2m-2\). Comme \(S\) est stable rouge,
\(V\) est une clique bleue. Ses sommets n’ont pas de
voisins verts dans \(B\), car ils possèdent une attache
verte vers \(X\) et le chemin entre \(X\) et \(B\) a
longueur \(2m-1\).

Supposons \(|V|\ge2m-2\) et prenons \(D\subseteq V\) de
taille \(2m-2\). Deux arêtes bleues disjointes entre
\(D\) et \(B\) se ferment par une arête de \(D\) et un
chemin hamiltonien dans \(B\), de longueur \(2m-2\).
Il reste donc au plus une étoile d’arêtes bleues entre
les deux cliques. Si l’étoile est centrée dans \(D\),
elle a au plus une arête, car \(D\subseteq U\). Si elle
est centrée dans \(B\), on retire son centre et les deux
cliques ont taille \(2m-2\) et coupe rouge complète.
Dans chacun des cas, on applique l’exclusion des deux
cliques dans le coloriage entier, en permutant les
couleurs rouge et verte. On conclut que \(|V|\le2m-3\).

La [forêt d’insertion dans \(A\) et le comptage final](C13-NOYAU-9-12.md#attaches-vers-a-et-fermeture-de-la-branche)
se reprennent sur les témoins de \(U\). On choisit une
forêt linéaire d’au plus trois arêtes, avec témoins
\(E\subseteq U\) distincts. Une quatrième insertion
fermerait un \(C_\ell\) bleu. En gardant une extrémité
par composante et tous les isolés, on obtient \(A_0\)
de taille au moins \(2m-6\). Chaque extérieur de \(U\setminus E\)
a au plus une attache bleue vers \(A_0\).

Les \(h\ge(2m+4)-(2m-3)-3=4\) sommets de
\((S\setminus V)\setminus E\) manquent au plus deux
voisins rouges vers \(A_0\). Si \(P\) désigne les
sommets de \(A_0\) ayant au moins deux attaches rouges
vers \(S\), alors
\[
h(|A_0|-2)\le h|P|+|A_0|-|P|
\quad\Longrightarrow\quad
|P|\ge |A_0|-2\ge4.
\]
Un \(t\in T\setminus E\) ayant une attache rouge vers
\(S\) devrait être bleu vers tout \(P\). En effet,
une arête rouge \(ta\) avec \(a\in P\) se fermerait
par deux représentants rouges distincts dans \(S\)
et le chemin de longueur \(2m-2\). La borne d’une
attache bleue vers \(A_0\) force donc l’absence de
rouge entre \(S\) et \(T\setminus E\).

Puisque \(|S|+|T\setminus E|\ge4m+1>4m-3\), il existe
une arête rouge \(tt'\) dans \(T\setminus E\).
On choisit deux voisins rouges distincts \(a,a'\in P\)
de \(t,t'\), puis deux voisins rouges distincts
\(s,s'\in S\) de \(a,a'\). Le chemin rouge de longueur
\(2m-4\) entre \(s,s'\) ferme alors un \(C_\ell\) avec
les quatre attaches et \(tt'\). Cela exclut le noyau
avec sommet spécial pour tout \(m\ge6\).

## Corollaire sur les stables

Supposons qu’une couleur ait un stable de taille
\(2\ell-5=4m-3\). Sur lui, le
[théorème 2 de Nikiforov et Schelp](https://arxiv.org/pdf/math/0602627#page=2)
avec \(\beta=5/\ell\le\lfloor\ell/2\rfloor/\ell\)
donne deux cliques après retrait d’un sommet et une
coupe complète dans l’autre couleur. Les ordres des
cliques totalisent \(4m-4\), sont strictement
supérieurs à \(2m-5\), et sont au plus \(2m\).
Les trois couples ordonnés sont
\[
(2m-4,2m),\qquad (2m-3,2m-1),\qquad (2m-2,2m-2).
\]
Le premier couple est exclu par la
[réinsertion dans le noyau à grand côté](C13-NOYAU-9-12.md).
Le deuxième est exclu ci-dessus. Le troisième relève
de l’exclusion des deux cliques à coupe complète.
Ainsi, dans chaque couleur d’un contre-exemple,
\[
\boxed{\alpha\le 4m-4\qquad (m\ge6).}
\]
En particulier, \(\alpha\le20\) pour \(C_{13}\).
Les graphes de couleur dont les stables ont au plus
20 sommets restent à traiter pour la borne de Ramsey à 49.
