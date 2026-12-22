# La clique de taille 11 et le retrait d’un pentagone dans \(C_{13}\)

On reprend la [réduction par blocs](C13-DENSE-BLOCK.md).
Le bloc bleu \(B\) est 2-connexe, de stabilité au plus 20 et
d’ordre \(b\in[38,49]\). Il a au moins
\(392-\binom{50-b}{2}\) arêtes. Le
[contrôle entier](verifier-c13-clique11-pentagone.py)
vérifie les budgets de ce dossier.

## Une clique de taille 11

Supposons qu’il y ait une clique \(K\) de taille 11.
Posons \(R=B-K\) et \(r=|R|\). Appelons attachés les
sommets de \(R\) qui ont un voisin dans \(K\), et
multiples ceux qui en ont au moins deux.
Un chemin simple de \(R\) de longueur \(p\in[1,9]\)
dont les deux extrémités ont des ancres distinctes
dans \(K\) produirait \(C_{13}\). On ajoute ses deux
attaches puis un chemin de longueur \(11-p\) dans \(K\).

Ainsi les sommets multiples forment un stable. Leurs
voisinages dans \(R\) sont disjoints et évitent tous les
sommets attachés. En effet une arête entre un sommet
multiple et un autre sommet attaché, ou un chemin de
longueur deux entre deux multiples, fournirait les
ancres distinctes requises. Si \(X\) est l’ensemble des
sommets multiples, on obtient
\[
e(K,R)+e(X,R-X)\le r+10|X|.
\]
La stabilité au plus 20 exclut que les \(r\ge27\)
sommets de \(R\) soient tous isolés dans \(R\).
Dans une composante non triviale, la 2-connexité
assure au moins deux sommets attachés et deux ancres
distinctes. Il existe donc un chemin extérieur aux
extrémités munies d’ancres distinctes.

Soit \(P\) un plus court tel chemin sur l’ensemble
de \(R\), de longueur \(p\ge10\). Il est sans corde
et ses sommets internes ne touchent pas \(K\).
Chaque sommet hors de \(P\) a au plus trois voisins
sur \(P\), sinon deux d’entre eux espacés d’au moins
trois donneraient un raccourci. Un sommet multiple hors
de \(P\) n’a aucun voisin sur \(P\), car la première
extrémité de \(P\) qu’il peut rejoindre donnerait
une paire d’ancres distinctes à distance
au plus \(\lfloor p/2\rfloor+1<p\).

Notons \(j=|P\cap X|\le2\), \(h=|X-P|\),
et \(\ell=r-p-1-h\). Après retrait de \(X\), il
reste \(p-j\) arêtes sur le chemin et au plus
\(3\ell\) arêtes vers les \(\ell\) autres sommets.
Avec \(f(\ell)=\operatorname{ex}(\ell,C_{13})\),
la borne de [Füredi–Gunderson](https://arxiv.org/pdf/1310.6766#page=3)
donne \(f(\ell)\le7\ell\) pour \(0\le\ell\le27\).
Ainsi
\[
\begin{aligned}
e(B)&\le55+r+10(h+j)+p-j+3\ell+f(\ell)\\
    &\le11r-27+f(\ell)-7\ell
     \le11r-27 .
\end{aligned}
\]
Le plafond est strict aux douze ordres. Au cas le
plus serré \(b=49\), il donne \(391<392\).

## Le reste après un pentagone

Pour \(43\le b\le49\), supposons qu’un pentagone
\(Z\) laisse un reste biparti bleu. On reprend le
[comptage des sommets de degré au moins huit](C13-MAILLES7-5-COUPES.md).
Leurs nombres de chaque côté sont au plus 18.
Le comptage des défauts incidents et des attaches
laisse des profils numériques aux seuls ordres
43, 44 et 45, en nombres respectifs 6, 3 et 4.
Dans ces profils, chaque côté conservé a au moins 17
sommets, leur coupe manque au plus 19 arêtes,
et chaque sommet conservé y a au moins cinq voisins.

Si les deux côtés conservés touchent \(Z\), prenons
des sommets attachés \(x,y\) de côtés opposés.
Dans chaque côté conservé, au plus trois sommets
manquent cinq voisins ou plus. On choisit
\(b_0\in N(x)-\{y\}\) et \(a_0\in N(y)-\{x\}\)
qui manquent chacun au plus quatre voisins, car
chaque ensemble de choix contient au moins quatre
sommets. On peut ensuite partir de \(b_0\) vers
un sommet \(a_1\ne x,a_0\) qui manque au plus
quatre voisins, puisque \(b_0\) a au moins treize
voisins. On choisit jusqu’à trois autres sommets du
même côté, distincts de \(x,a_0,a_1\), et avec
au plus quatre défauts chacun. Chaque paire
successive dans la liste de \(a_1\) à \(a_0\)
a au moins neuf voisins communs. On les choisit
distincts et hors de \(\{b_0,y\}\). Avec les
arêtes \(xb_0,b_0a_1,a_0y\), cela donne des
chemins de longueurs 7, 9 et 11 entre \(x,y\).
L’arc pair de \(Z\), qui a longueur 0, 2 ou 4,
et les deux attaches ferment alors \(C_{13}\).

Il reste le profil \(20+20\) avec deux sommets
écartés de chaque côté à l’ordre 45, lorsque
l’un des côtés conservés ne touche pas \(Z\).
Son plafond dans ce cas est 383, pour un budget
de 382. Il n’y a au plus qu’un écart par rapport
à toutes les bornes qui donnent ce plafond.
En particulier, les sommets écartés du côté qui
ne touche pas \(Z\) envoient au moins trois arêtes
vers \(Z\), et chacun a degré au moins six dans
la coupe bipartie initiale. En effet leurs défauts
ainsi que ceux du côté opposé comptent au moins
\(26+26-4=48\) arêtes manquantes distinctes. Un sommet de degré
au plus cinq porterait 15 défauts, deux de plus
que les 13 imputés à ce sommet. Il y a un sommet écarté
attaché \(y\) avec au moins quatre voisins dans
le côté conservé opposé. La coupe entre les
deux côtés conservés manque maintenant au plus
une arête. En effaçant les autres sommets écartés
et en prenant un \(x\) conservé attaché de l’autre
côté, on applique le même raccord. Le choix
d’un voisin de \(y\) distinct de \(x\) ne demande
que deux voisins, puisqu’il n’y a aucun sommet
conservé avec cinq défauts.

Ainsi, dans les sept couples de maille 5 encore
ouverts, le retrait de tout pentagone doit laisser
un cycle impair. Le cas à plusieurs cycles
impairs disjoints reste à traiter.
