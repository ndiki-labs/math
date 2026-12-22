# Lemmes communs du raccord d’Erdős #556

## Réduction héréditaire et séparateurs

Soit \(G\) la couleur examinée dans un 3-coloriage arbitraire et
\(F(s)\) un plafond revendiqué à l'ordre \(s\). Choisissons un
induit \(H\) de moindre ordre tel que \(e(H)>F(s)\). Pour chaque
\(v\in V(H)\), la minimalité donne \(e(H-v)\le F(s-1)\), donc
\(d_H(v)\ge F(s)+1-F(s-1)\). Le degré obtenu est celui dans \(H\).
Pour une séparation \(H[L]\cup H[R]\) avec intersection \(J\),
le degré d'un sommet privé garde cette borne dans son côté.
Le degré d'une ancre de \(J\) demande un calcul distinct.

Écrivons \(a=|L|,\ b=|R|,\ j=|J|\), et \(K=\binom j2\).
On a trois bornes simultanées sur \(e(H)\), à savoir
\(F(a)+F(b)\), \(F(a)+\binom b2-K\) et
\(F(b)+\binom a2-K\). La première vient de l'addition des
deux plafonds, les deux autres du nombre d'arêtes du côté opposé
qui ne sont pas dans \(J\). Leur minimum est
\[
 F(a)+F(b)-\max\!\left(0,\ K-\min(\binom a2-F(a),\binom b2-F(b))\right).
\]
Ceci justifie le crédit dans les deux sens, même si les degrés
des ancres sont petits. Les retours supplémentaires utilisent le
comptage des incidences privées et la fermeture au seuil de
l'induit réellement conservé. Garde corrigée r66
· Rejeux r69

Les bornes de Woodall interviennent quand la circonférence est
courte. Le seuil de Brandt traite le cas non biparti avec
circonférence assez longue. Pour Kopylov, l'entrée est un bloc
2-connexe sur au moins \(k\) sommets, de circonférence strictement
inférieure à \(k\). Dans les bases impaires, le seuil supérieur à
\(h(s,k,2)\) écarte ce modèle et le dépassement de
\(\max(h(s,k,3),h(s,k,\lfloor(k-1)/2\rfloor-1))\) autorise le
modèle dense. Le cas de forêt d'étoiles du théorème 2.2 est celui
de \(k\) pair. L'égalité dans un plafond conserve le profil au
niveau de la comparaison entière. [Woodall](https://doi.org/10.1007/BF01902497)
· [Brandt](https://doi.org/10.1016/S0166-218X(97)00032-2)
· [Kopylov et FKLV, théorèmes 1.3 et 2.2](https://arxiv.org/pdf/1704.02866#page=3)

## Longueur exacte par raccord de bicycle

Une référence impaire de longueur \(2r+1\) donne entre les deux
ancres choisies deux arcs de longueurs \(r\) et \(r+1\). Un chemin
standard \(P\) de longueur \(p\), intérieurement disjoint de la
référence, donne les deux cycles simples de longueurs
\(p+r\) et \(p+r+1\). Si un cycle de longueur \(L\) manque, les
bicycles de grandes longueurs \(L\) et \(L+1\) sont donc interdits.
Partant d'un bicycle court, des extensions de une ou deux arêtes
restent sous \(L\) et finissent en un bicycle de grande longueur
au plus \(L-1\), sans les deux successeurs possibles.

Les lemmes 4.3 et 4.6(c) de Brandt–Faudree–Goddard s'appliquent
dans le graphe privé des sommets de référence hors de \(P\).
Dans 4.3, les deux chemins doivent être disjoints et l'inégalité
est stricte, \(e(P,Q)>p+q+1\). Dans 4.6(c), les deux sommets et
leur voisin commun évitent \(P\). Le lemme 4.7 réclame
\(\delta\ge |G|/4+8\) et \(3\le q\le p/6+2\). Le lemme 4.9
réclame \(\delta\ge |G|/4+3\) et fournit une longueur de 3 à 9.
Les seuils plus fins font intervenir leurs propres preuves
de raccourcissement et d'extension. On doit appliquer les
qualifications au degré et à l'ordre **après** chaque retrait.
[Brandt–Faudree–Goddard, §§3–4](https://doi.org/10.1002/%28SICI%291097-0118%28199803%2927%3A3%3C141%3A%3AAID-JGT3%3E3.0.CO%3B2-O)

Soient \(u,v\) deux départs sur \(P\), d'écart \(\mu\ge3\).
Les deux premiers sommets des liaisons hors de \(P\) doivent
être distincts, et le chemin qui les joint doit éviter \(P\)
et la référence retirée. Si sa longueur est \(\mu-1\) ou
\(\mu\), les deux attaches donnent un détour de \(\mu+1\) ou
\(\mu+2\) arêtes. Le remplacement du segment \(P[u,v]\) produit
le même chemin standard avec le gain exact. Pour obtenir la
fenêtre voulue par allongements de une ou deux arêtes, il suffit
que le premier détour ait longueur \(3\le q_0\le\mu\), puis de
s'arrêter au premier terme d'au moins \(\mu-1\). Les contrats
d'allongement sont utilisés seulement jusqu'à \(\mu-2\).

Dans la queue paire, on peut partitionner les \(p+1\) sommets
de \(P\) en trois segments de diamètre au plus
\(\lfloor p/3\rfloor\). Les 26 liaisons de Menger ont des
extrémités distinctes et au plus une part du troisième sommet
du triangle. Parmi les 25 départs sur \(P\), neuf se trouvent
dans un même segment. Le premier et le dernier donnent
\(8\le\mu\le\lfloor p/3\rfloor\). Le raccourci démontré au seuil
170 donne \(q_0\le8\), et l'allongement du seuil 134, avec le
degré résiduel du seuil 116, va jusqu'à \(p/3-2\). Si le bloc
extérieur fournit les deux liaisons, leurs intérieurs évitent
ce bloc. Une liaison interne au bloc et les deux tronçons
extérieurs forment donc un chemin simple. [Preuve du seuil pair
116](threshold-116.md)
· Bloc terminal et liaisons

## Erratum du comptage pair des quadrilatères

À la section 2 de la note anglaise, les extrémités d'un chemin
de deux arêtes sont **non adjacentes**, puisque le graphe est
sans triangle. La minoration imprimée emploie bien les
\(\binom s2-e(H)\) paires non adjacentes. Pour une telle paire
\(\{x,y\}\), notons \(j_{xy}\) le nombre de voisins communs.
Chaque \(P_3\) a pour milieu l'un de ces voisins et chaque
quadrilatère a deux paires opposées, d'où
\[
\sum_{\{x,y\}\notin E(H)} j_{xy}=\sum_v\binom{d(v)}2,\qquad
\sum_{\{x,y\}\notin E(H)}\binom{j_{xy}}2=2q_4.
\]
Dans l'autre sens, pour \(uv\in E(H)\), les voisinages privés
de \(u,v\) sont stables et disjoints. Un chemin de \(2k-2\)
sommets dans leur coupe, de longueur \(2k-3\) et de bouts
opposés, se ferme avec les trois arêtes passant par \(u,v\)
en un \(C_{2k}\). Le théorème 1 et la table III de
Gyárfás–Rousseau–Schelp s'appliquent donc avec \(c=k-2\).
La somme du nombre d'arêtes des coupes sur tous les \(uv\)
compte chaque quadrilatère quatre fois. Les deux identités
justifient la comparaison au véritable ordre \(s\) de \(H\).
[Note anglaise figée](four-cycle-count.md#section-2)
· [Gyárfás–Rousseau–Schelp](https://users.renyi.hu/~gyarfas/Cikkek/18_GyarfasRousseauSchelp_AnExtremalProblemForPathsInBipartiteGraphs.pdf#page=4)

## Départ biparti et longueur transportée

Dans un induit biparti minimal d'ordre \(s\ge4m+1\) avec
\(\delta\ge\lceil s/4\rceil+3\), enlever au plus trois sommets
laisse un degré au moins \(\delta-3\). Deux composantes
nécessiteraient au moins \(4(\delta-3)\ge s\) sommets. Après
le retrait de deux bouts, et après celui d'un éventuel sommet
d'articulation supplémentaire, il reste moins de \(s\)
sommets. Le graphe privé des bouts est donc 2-connexe.
Dans le profil déséquilibré d'au moins deux sommets, sa petite
part \(b'\) est au plus \(s/2\), même si les deux retraits
tombent dans la grande part. Jackson donne un cycle couvrant
cette petite part puisque
\(2(\delta-2)-2\ge b'\). Chaque bout, ou son intermédiaire
hors du cycle, y a plus de \(b'/2\) attaches sur la parité
appropriée. Pour deux bouts du petit côté avec un seul
intermédiaire commun disponible, on utilise cet intermédiaire
pour un seul bout. L'autre prend ses voisins directement sur
le cycle. La rotation de distance donnée couple les listes.
On obtient les longueurs d'au moins 6 dans la fenêtre prescrite.
Dans le cas presque équilibré, on applique directement le
théorème de Du–Faudree–Lehel–Yoshimoto.
[Jackson 1985](https://www.sciencedirect.com/science/article/pii/0095895685900772)
· [Du–Faudree–Lehel–Yoshimoto](https://doi.org/10.1016/j.disc.2017.08.024)
· Les quatre configurations de bouts

Pour les départs plus petits, les coupes nettoyées
garantissent deux parts d'au moins \(m\) et au moins \(m\)
voisins communs pour chaque paire de même côté. Pour un retour
opposé de longueur \(2j+1\), on choisit d'abord le voisin
de l'extrémité finale, distinct du départ. On réserve cette
extrémité dans les listes de voisins communs, qui ont alors
au moins \(m-1\) choix pour \(j\le m-1\) places.
La récurrence de départs par retrait héréditaire utilise
\((a-1)e/a\) pour la moyenne de \(e(H-v)\) en retirant dans
la part de taille \(a\), et le symétrique sur \(b\).
Ces moyennes justifient les ratios entiers du vérificateur.

Le chemin croisé de longueur \(2m-1\) interdit à tout témoin
extérieur de voir les deux parts. Un témoin qui a au moins deux
attaches est ajouté au côté opposé. Une arête entre deux
témoins ajoutés du même côté se ferme via deux anciennes
ancres distinctes et un chemin de \(2m-2\) arêtes.
Pour deux bouts du nouvel induit, un bout ancien sert d'ancre
directement. Un bout ajouté a au moins deux choix dans la part
opposée. Les deux ancres se choisissent distinctes, et le
chemin ancien a la longueur demandée diminuée du nombre de
bouts ajoutés. Cette construction garde les longueurs maximales
de chaque parité et augmente le minimum de la fenêtre d'au
plus deux par couche. L'arrêt préalable à la dernière couche
doit être distingué de l'arrivée au seuil de pontage.
[Transport](transport.md)
· Pontage et réserve de trois couches

## Maille impaire et portée des bornes d'indépendance

Le théorème 1.2 de Messuti–Schacht, au paramètre 3, exige
\(\delta>s/4\) pour une maille impaire au moins sept. Le seuil
\(2s/9\) ne convient pas à cette application. Les sept classes
de l'homomorphisme vers \(C_7\) sont non vides dans le cas non
biparti. Ainsi \(a_{i-1}+a_{i+1}\ge d\) pour chacun des sept
indices. Les six classes hors d'une classe donnée s'apparient
en trois paires à distance deux, donnant \(a_i\le s-3d\).
On a alors
\[
e(H)\le \tfrac12\bigl(sd+(s-3d)(2s-7d)\bigr)\le 5s^2/32.
\]
Pour la dernière comparaison, \(s/4\le d\le2s/7\) et la
différence est \((d-s/4)(27s/8-21d/2)\). La réduction à la
maille trois ou cinq utilise aussi \(F(s)\ge5s^2/32\) à
la marche concernée. [Messuti–Schacht](https://arxiv.org/pdf/1602.03904#page=2)
· Application à la rampe impaire

Les bornes d'indépendance impaires portent sur une couleur
d'un 3-coloriage de \(K_{8m+1}\) sans cycle cible dans les
trois couleurs. Un stable de taille \(4m+1-h\) porte le
bicoloriage complémentaire auquel s'applique Nikiforov–Schelp
avec \(\beta=(h+1)/(2m+1)\). Pour les tailles
\(4m-3,4m-4,4m-5,4m-6\), les numérateurs de \(\beta\) sont
\(5,6,7,8\), et la garde du théorème est \(m\ge5,6,7,8\)
respectivement. L'affinage pour \(m=7\) au dernier seuil
repose sur le résultat Wang–Chen pour \(\{C_{15},C_{16}\}\)
dans les deux couleurs, suivi du lemme 14 de Nikiforov–Schelp
sur le \(C_{16}\). L'extraction de deux cliques ne ferme
l'argument qu'après leurs pontages tricolores respectifs.
[Nikiforov–Schelp, théorème 2 et lemme 14](https://arxiv.org/pdf/math/0602627)
· [Wang–Chen](https://doi.org/10.1002/jgt.22564)
· Borne à 21 sur \(K_{57}\)

Le contrôle adversarial de la portée est le graphe
\(K_{2m}\sqcup K_{3m,3m+1}\) sur \(8m+1\) sommets. Son
indépendance vaut \(3m+2\le4m-4\) pour \(m\ge6\), son degré
minimal vaut \(2m-1\), et ses \(11m^2+2m\) arêtes dépassent le
tiers de \(\binom{8m+1}{2}\). Il évite pourtant \(C_{2m+1}\).
Le raccord tricolore doit donc rester une prémisse explicite
de la couverture impaire.

## Charge exacte des petits détours et marges à une arête

Pour deux chemins disjoints \(P,Q\) et leur complément \(Z\),
posons \(p=|E(P)|,\ q=|E(Q)|,\ z=|Z|\).
Pour \(v\in Z\), la liste d'attaches dans \(Q\) de taille \(t\)
donne \((t-1)_+\) paires de positions **successives dans la
liste triée**. Ce sont des écarts dans le chemin \(Q\).
La somme \(D\) de ces contributions donne \(e(Q,Z)=z-w+D\),
où \(w\) compte les listes vides. Le balayage 4.3 borne
\(e(P,Q)\le p+q+1\). Avec \(\mu\) cordes absentes de \(Q\) et
\(\sigma=p+q+1-e(P,Q)\), l'inégalité de degré est
\[
 (q+1)d\le q(q+1)-2\mu +p+q+1-\sigma+z-w+D.
\]
Chaque corde absente se paie deux fois dans les degrés de \(Q\).
Chaque liste de trois a exactement deux paires successives.
Les reconstitutions de listes et les transversaux de cordes
gardent le même budget. Une famille des cordes exigées par
les chemins possibles est bloquée exactement si un ensemble
de cordes absentes la rencontre. L'impossibilité d'un
transversal dans le budget autorise le raccord, à condition
que ses sommets et ses arêtes déjà garanties soient ceux de
la configuration auditée.

Sur le bord \(p=12,q=4\), dans \(K_5\) privé d'au plus une
corde, une position à plusieurs attaches interdit toute
autre position occupée à distance 1 à 5. À distance 1,
on a soit une ancre commune, soit une arête entre ancres.
Aux distances 2 à 5, les chemins entre ancres distinctes
de longueurs 2 à 4 suffisent. Quatre positions simples
consécutives demanderaient une alternance sur les deux
bouts de la corde absente, et les positions extrêmes
se raccorderaient par deux ou trois arêtes dans \(Q\).
Ainsi \(e(P,Q)\ge12\) impose trois positions multiples
aux indices \(0,6,12\), et leur charge ne dépasse pas 15.
Une liste ancrée dans \(Q\) évite alors \(P\), en choisissant
parmi ces trois positions un écart de 2 à 6. Si le seul
type double est \(04\), les trois classes intérieures
sont disjointes du voisinage dans \(Z\) du témoin de type
\(04\). Leurs tailles sont chacune au moins \(d_0-7\).
Le témoin et ses voisins coûtent au moins \(d_0-1\)
sommets, d'où \(4d_0\le n_0+4\) puisque \(z=n_0-18\).
Lorsque les listes sont toutes simples, un témoin ancré
en 1 évite les classes 0, 2 et 3 et coûte avec ses voisins
au moins \(d_0\) sommets. Pour la classe 3, un raccord via
\(a_0a_2\) ou \(a_2a_4\) subsiste. Les trois classes
coûtent chacune au moins \(d_0-7\), d'où \(4d_0\le n_0+3\).
Contrats de \(C_{15}\)
· Transversal de \(C_{17}\)

Les petits plafonds de \(C_{15}\) utilisent deux états de
la preuve. Le seuil 17 donne d'abord des plafonds sur
tout induit de la couleur. On emploie ces plafonds sur le
complément des départs d'ordre 14, puis on abaisse les
plafonds aux ordres 11 à 15. Pour une non-arête \(uv\) d'un
support \(Q\), \(d_Q(u)+d_Q(v)=e(Q)-e(Q-\{u,v\})\).
À l'ordre 13 avec 62 arêtes, le plafond 47 sur le reste
donne 15. Après un retrait hors des deux bouts, la somme
est au moins 13 dans le graphe de 12 sommets. À l'ordre
14 avec 72 arêtes, le plafond 57 donne 15. À l'ordre 15
avec 76 arêtes, le plafond 61 donne 15, suffisant pour le
cycle hamiltonien. La rampe révisée de \(C_{15}\) utilise
ces gardes dans cet ordre. Les 32 profils réintégrés du
filtre de triangles restent dans leur archive.
Base et ordre des dépendances
· Rampe et six gains

## Recouvrement de deux coupes

Les deux coupes appartiennent à des couleurs différentes.
Avec des restes d'ordres \(p,q\) et des parts de taille
au plus \(3m+1\), les quatre intersections forment un
tableau dont les sommes de lignes et de colonnes valent
au moins \(\lambda=5m-p-q>0\). Son total atteint au moins
\(8m+1-p-q\ge4\lambda\) quand \(p,q\ge2m\).
Rangeons la première ligne \(x,y\) pour qu'elle soit la
plus grande et \(x\ge y\), la seconde étant \(z,w\).
Le nombre d'arêtes qui traversent les deux coupes est
\(xw+yz=y(z+w)+(x-y)w\).

Si \(y\ge\lambda\), la première contribution suffit.
Si \(y\le\lambda/2\), les deux contributions donnent au
moins \(\lambda y+(2\lambda-2y)(\lambda-y)\ge\lambda^2\).
Si \(\lambda/2\le y<\lambda\), on utilise d'abord
\(w\ge\lambda-y\) et \(x-y\ge0\), puis
\(x-y\ge4\lambda-(z+w)-2y\). On obtient une expression
croissante en \(z+w\) puisque \(2y-\lambda\ge0\).
Son minimum au bord \(z+w=\lambda\) vaut
\(3\lambda^2-4\lambda y+2y^2\ge\lambda^2\).
Chaque arête traversant les deux coupes est absente d'au
moins une couleur prescrite. Lorsque les plafonds de
reste majorent les défauts cumulés strictement sous
\(\lambda^2\), les coupes sont incompatibles. Il faut
obtenir le **deuxième** départ au plancher de la deuxième
couleur avant de comparer ces défauts.
Recouvrement et planchers

## Sortie de la forêt sur huit ancres de \(C_{15}\)

Dans le dernier cas du pontage, \(A\) est la clique bleue
de taille huit, \(S\) le stable rouge de taille 21 ou 22,
et \(X=A\cup T\) est stable vert. Chaque \(h\in H\subset S\)
a au plus une attache verte à \(X\). Pour les listes rouges
\(L(u)\subseteq S\), la borne héritée 22 impose
\[
 \left|\bigcup_{u\in I}L(u)\right|\ge |S|+|I|-22.
\]
Ainsi, à \(|S|=21\), au plus une liste est vide et au plus
deux sont incluses dans un singleton donné. Si une liste
est vide, les sept autres sont non vides et deux à deux
compatibles. À \(|S|=22\), toutes sont non vides et deux à
deux compatibles. La compatibilité veut dire que l'on
peut choisir un représentant distinct par liste. Le
retour rouge de longueur 12 interdit alors une arête
rouge de \(T\) vers \(A\) si leurs deux listes dans \(S\)
sont compatibles. Le retour de longueur 10 permet de
fermer une arête dans \(T\) par deux ancres de \(A\) à
listes compatibles.

La forêt a \(j\) insertions bleues sur huit ancres et
\(8-j\) composantes. Avec \(j=5\), un raccord entre deux
composantes doit apporter deux témoins pour atteindre
sept. Avec \(j=6\), un raccord entre composantes en demande
un. Un raccord entre les deux bouts d'une même composante
doit laisser la forêt acyclique. On retire une ancienne
insertion de cette composante, d'où un besoin de trois
témoins pour \(j=5\), ou deux pour \(j=6\).
Les bouts du raccord sont d'anciennes ancres. Les témoins
de \(T_0=T\setminus E\) et \(H\) évitent tous les témoins
d'insertion \(E\).

Pour \(j=6\) et deux composantes non singletons, un témoin
\(t\in T_0\) rouge vers \(S\) qui évite un des deux couples
de bouts bleus doit avoir un seul représentant \(s\in S\).
Les deux bouts manqués ont leurs listes incluses dans
\(\{s\}\). Un sommet de \(H\setminus\{s\}\) qui voit ces
bouts avec une bleue et une verte permet le raccord bleu
par \(t\) et ce sommet. Sinon il est bleu aux deux bouts,
et doit consommer sa verte vers \(t\). Deux tels témoins
\(t\) sont donc impossibles. Un autre témoin sans rouge
vers \(S\) voit alors tous ces \(h\) en bleu, ce qui donne
le raccord à trois témoins quand les deux bouts sont
sur le même chemin.

Si une composante est un singleton, le retour à deux
témoins entre cette ancre et l'autre composante, et le
retour à trois témoins entre les deux bouts du grand
chemin, se complètent au même seuil de sept insertions.
Lorsqu'une liste d'ancre est vide, on peut employer tout
\(T\) et reconstruire le cycle bleu sans réserver la
forêt. Les sept autres ancres \(D_*\) ont des listes
compatibles. Les témoins qui voient au moins deux
sommets de \(S\) en rouge sont bleus à \(D_*\) et
forment une clique bleue, donc ils sont au plus sept.
Sur les autres témoins, chacun manque au plus une attache
bleue à \(D_*\) après retrait d'un éventuel témoin à
plusieurs rouges. Il reste au moins 13 témoins qui
vérifient ce budget, dont \(v\ge6\) ont au plus une
attache rouge dans \(S\).

Avec \(h=|H|\ge5\), la coupe bleue vers ces \(v\) témoins
a au moins \(h(v-1)-v>v+3(h-1)\) arêtes. Cette inégalité
force deux sommets de \(H\) ayant chacun au moins quatre
voisins bleus dans ces \(v\) témoins. Ils donnent deux
intervalles disjoints de deux arêtes. On complète à sept
témoins cycliques et choisit cinq ancres distinctes
de \(D_*\) pour les cinq intervalles libres, dont les
listes ont taille au moins cinq. Une des deux ancres
inutilisées est bleue à un bout d'un intervalle et,
étant dans la même clique \(D_*\), s'insère à côté de
l'ancre déjà allouée à cet intervalle. Le cycle a
\(7+2+6=15\) sommets. Cette reconstruction vérifie les
coûts locaux de la dernière forêt avec la borne héritée
22 et les retours prescrits de la coupe nettoyée.
Forêt et cas du singleton
