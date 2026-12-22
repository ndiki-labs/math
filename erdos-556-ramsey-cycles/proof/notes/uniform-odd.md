# Fermer uniformément le cadre nettoyé du Bloc 1 impair

Soit \(m\ge1499\). On considère deux côtés bicolores \(S,T\),
chacun d'ordre dans \((72m/25-2,3m+1]\), et une coupe
rouge–verte vers une famille \(J\) d'au moins
\(\lfloor7m/6\rfloor+2\) témoins. On suppose que les côtés
ne contiennent pas de clique monochromatique d'ordre
\(\lceil9m/5+1\rceil\), et qu'aucun \(C_{2m+1}\)
n'est monochromatique. Les arêtes entre les deux côtés
ne sont pas utilisées. Les dénombrements de ce texte
sont contrôlés par le certificat arithmétique du rejeu.

## Ordre cyclique et réserve commune pour les pivots

Posons \(N=|S|+|T|\), \(g=\lceil7m/12\rceil\),
\(d=2m+1-2g\) et \(L=\lfloor72m/25\rfloor-1\).
Au moins \(g\) témoins atteignent \(\lceil N/2\rceil\) en
une couleur, car \(|J|\ge2g-1\) et chaque témoin atteint
ce seuil dans une couleur. Appelons-la verte et prenons
pour \(W\) les \(g\) témoins de plus grand degré vert.
Le plafond au seuil bas
fournit au moins \(|J|-m-4\ge73\) témoins de degré vert
strictement supérieur à \(N/2+2m/5\).
On en choisit 73 dans \(W\) comme pivots. Chacun a pour
codegré vert avec tout autre témoin de \(W\) au moins
\(D=\lfloor2m/5\rfloor+1\).

Déclarons fortes les paires de codegré au moins
\(2m-g+1\). Sur 65 témoins, le nombre de paires comptées
à chaque ancre de multiplicité \(j\) est au moins
\(32j-528\), parce que \((j-32)(j-33)\ge0\) pour \(j\)
entier. La somme des codegrés atteint au moins \(512N\),
et
\[
512N>512(144m/25-4)>2080(2m-g).
\]
La stabilité du graphe fort est donc au plus 64.
Après retrait des pivots, une couverture minimale par
chemins forts possède \(r\le64\) chemins, en prenant un
bout de chacun. On place ces chemins en cercle, avec
un pivot entre chaque paire de chemins consécutifs et
tous les pivots supplémentaires dans le même bloc. Ce
bloc contient au moins \(73-(r-1)\ge10\) pivots. Les
transitions incidentes aux blocs de pivots sont au plus
\(73+r\le137\) et ont chacune au moins \(D\) ancres.
On leur attribue d'abord des ancres distinctes, dans
un ensemble \(R_0\).

Pour chaque côté \(X\), choisissons une réserve qui
contient l'autre côté hors de \(R_0\), et tirons
uniformément dans \(X\setminus R_0\) en laissant exactement
\(f=\lfloor53m/20\rfloor-8\) sommets libres. Une paire
avec pivot dont moins de trois ancres communes sont
disponibles dans l'autre côté a encore au moins
\(c=\lfloor2m/5\rfloor-138\) ancres communes dans
\(X\setminus R_0\). On en marque \(c\). Si la réserve
en retient moins de trois, on peut omettre deux marques
et trouver \(c-2\) marques toutes libres. Pour un choix
fixé de ces marques, la probabilité vaut au plus
\[
\prod_{i=0}^{c-3}\frac{f-i}{L-137-i}.
\]
Le dénominateur est le plancher pour \(|X\setminus R_0|\).
Les rapports sont au plus \(949/1000\), et au plus
\(946/1000\) dès l'indice \(229\). Ces deux comparaisons
suivent en multipliant les fractions et en utilisant
\(m\ge1499\).

La somme des probabilités d'échec pour toutes les
paires est donc au plus
\[
\binom g2\binom c2(949/1000)^{229}(946/1000)^{c-231}.
\]
Pour \(m=1499+5h+i\), \(0\le i<5\), on a
\(g\le877+3h\) et \(461+2h\le c\le463+2h\).
Au rang \(h=0\), le majorant obtenu avec
\(\binom{877}2,\binom{463}2\) et l'exposant \(230\)
est inférieur à \(0{,}729\). À chaque incrément de
\(h\), chacun des quatre facteurs linéaires des
coefficients binomiaux augmente d'un rapport au plus
\(101/100\), tandis que la puissance gagne un facteur
\((946/1000)^2\). Le produit de ces rapports est
strictement inférieur à un. Ainsi, dans chaque côté,
il existe une réserve commune avec trois choix de
remplacement pour chaque paire impliquant un pivot.

Pour deux témoins prescrits, on ouvre le cycle par
une coupure s'ils sont consécutifs. Sinon, on coupe
les deux transitions entrantes et on déplace un pivot
intérieur au grand bloc, distinct des quatre bouts
des deux chemins obtenus. On raccorde ses deux anciens
voisins et on l'intercale entre les deux autres bouts,
comme dans la preuve au premier ordre.
Les trois nouvelles transitions impliquent chacune
un pivot. Elles prennent trois ancres distinctes de
la réserve commune, hors de \(R_0\). Après choix d'un
chemin intérieur de \(d\) arêtes, les transitions
fortes rencontrent au plus \((d+1)+(g-2)=2m-g\)
ancres interdites. Le retour ajoute \(2g\) arêtes et
ferme le \(C_{2m+1}\).

## Les quatre fenêtres à longueur variable

On utilise la borne chemin–cycle FLPS.
Sur \(n\) sommets libres, elle garantit, dans la
couleur demandée, un chemin de
\[
 q(n)=\min\bigl(\lfloor(n+1)/2\rfloor,\ 2(n-2m)+1\bigr)
\]
sommets en l'absence du cycle adverse, dans les
plages ci-dessous. Un chemin sur \(q\) sommets
donne \(q-D'\) paires de bouts disjointes à écart
\(D'\) lorsque \(D'<q\le2D'\). Dans chaque cas on
applique la rotation ou un retour alterné si les
deux bouts sont admissibles.

Notons \(B\) les ancres à au plus une attache verte
vers \(W\), \(F\) celles à au plus deux attaches
rouges, et \(U\) celles à au plus trois attaches
vertes. Le premier chemin se cherche dans les
\(f\) sommets libres et donne
\(b=q(f)-d\) ancres de \(B\) dans chaque côté.
Comme \(3f<8m\), on a \(q(f)=2(f-2m)+1\).

On transporte les
retours à bouts admissibles
et le retour rouge pondéré.
Les coûts locaux maximaux et les bornes de fenêtres
sont les suivants, où \(x_+=\max(0,x)\).

| Retour | Arêtes du chemin | Singletons à réserver | Coût local | Ancres forcées par côté |
|---|---:|---:|---:|---:|
| Rouge | \(d+4\) | \(g-3\) dans \(B\) | \(\ell_1=(g-3-b)_+\) | \(f_0=q(L-\ell_1)-d-4\) dans \(F\) |
| Vert | \(d+8\) | \(g-5\) dans \(F\) | \(\ell_2=(g-5-f_0)_+\) | \(u_0=q(L-\ell_2)-d-8\) dans \(U\) |
| Rouge pondéré | \(d+4\) | \(g-3\) dans \(U\), dont quatre de \(B\) | \(\ell_3=(g-3-u_0)_+\) | \(f_1=q(L-\ell_3)-d-4\) dans \(F\) |
| Vert | \(d+8\) | \(g-5\) dans \(F\) | \(0\) | \(u_1=q(L)-d-8\) dans \(U\) |

Les réserves prennent d'abord les ancres dans le côté
opposé au chemin. Les quatre ancres de \(B\) du retour
pondéré peuvent toutes être prises dans ce côté. Pour
les bornes du tableau, on a
\[
\begin{gathered}
b\ge 7m/15-18,\qquad
\ell_1\le7m/60+16,\qquad f_0\ge329m/600-14,\\
\ell_2\le7m/200+10,\qquad
u_0\ge707m/1200-15,\qquad \ell_3\le4,\\
f_1\ge91m/150-8\ge g-5,\qquad
u_1\ge91m/150-10.
\end{gathered}
\]
Dans les quatre dernières fenêtres, le premier terme
de \(q(n)\) suffit. Les ordres libres sont au moins
\((8m+1)/3\). Les nombres de fenêtres sont positifs
et au plus les écarts demandés, car le chemin a au
plus \(\lfloor(3m+2)/2\rfloor\) sommets et
\(d+4\ge5m/6+3\). La même vérification vaut pour
la première fenêtre, où \(q(f)\) est plus petit.
En particulier, la marge finale commune est
\(M=\min(f_1,u_1)\ge3m/5-1\).

## Fermer les forêts et les cas sans amorce

Une amorce rouge est une arête rouge dans \(U\) au
sein d'un côté, ou un chemin rouge de trois arêtes
dont seuls les bouts appartiennent à \(U\). Pour
l'amorce verte on échange \(U,F\) et les couleurs.
Supposons les deux amorces disponibles.
Dans chaque côté, on retire au plus huit sommets
de leurs supports et on extrait des chemins de six
arêtes dans la coupe \(U,F\), aux bouts dans la
classe compatible avec leur couleur. Comme dans le
raccord avec les deux amorces,
si les deux parts restantes ont au moins treize
sommets, la couleur majoritaire contient un
sous-graphe de degré minimal quatre. Un chemin de
six arêtes s'y construit gloutonnement. Un chemin
retire au plus quatre sommets de chaque part. On
obtient au moins \(\lceil(M-20)/4\rceil\) chemins
disjoints par côté et, sur les deux côtés réunis,
au moins autant dans une même couleur.

On utilise \(w=g-6\) témoins en rouge ou \(w=g-4\)
en vert. La longueur interne requise est
\(D=2m+1-2w\le d+12\). Une amorce impaire et
les chemins pairs, éventuellement tronqués par
deux arêtes à la fin, suffisent puisque
\[
 6\left\lceil(M-20)/4\right\rceil \ge d+11.
\]
Le nombre de chemins sélectionnés, amorce comprise,
est au plus \(\lceil(d+11)/6\rceil+1\le g-6\).
On complète par des singletons compatibles jusqu'à
\(w\) composants. Le nombre total d'ancres compatibles
nécessaires est \((D-e)/2+w+1\le m+1\), où \(e\) est
la longueur de l'amorce. Les deux côtés en fournissent
au moins \(2M\). Chaque intervalle entre composants a
au moins \(w\) choix de témoin, par les trois défauts
au plus des ancres de \(U\) en rouge ou les deux des
ancres de \(F\) en vert. On ferme le cycle.

Si une amorce manque, on applique le
raccord par clique.
Dans un côté, la classe compatible avec la couleur
de l'amorce manquante est une clique \(A\) de l'autre
couleur. Hors de \(A\), les sommets ayant deux
attaches vers \(A\) dans la couleur manquante
forment une deuxième clique \(P\) de l'autre
couleur. Les autres, dans \(Q\), manquent au plus
une attache vers \(A\) dans cette dernière couleur.
On demande un chemin de \(n=d+9\) sommets en vert
ou \(n=d+5\) en rouge, avec deux bouts hors de \(A\).
Si \(|Q|\le1\), \(|P|\ge L-\lceil9m/5\rceil-1\ge n\)
suffit. Sinon, \(|A|+|Q|\ge L-\lceil9m/5\rceil\ge n+2\)
et \(2|A|\ge n+4\). On prend
\(q=\max(2,n+2-|A|)\) sommets de \(Q\), on alterne
par des voisins communs dans \(A\) et on complète
dans la clique jusqu'à \(n\) sommets. Les deux bouts
sont admissibles pour le retour vert ou rouge
pondéré du tableau, dont toutes les ancres sont
dans l'autre côté. Cela ferme aussi ce cas.

La contradiction vaut pour chaque entier \(m\ge1499\)
dans le cadre nettoyé. Elle utilise le plafond de degré
et le plafond des cliques énoncés au départ.
