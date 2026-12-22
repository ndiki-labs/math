# Exclusion du plus grand bloc bleu d’ordre 36

On conserve les hypothèses de la [réduction par blocs](C13-DENSE-BLOCK.md).
Le bleu désigne une couleur la plus dense dans un 3-coloriage de
\(K_{49}\) sans \(C_{13}\) monochromatique. Pour les profils
\(17+19\) et \(18+18\), la contradiction vient de deux noyaux
bicolores. Chacun est obtenu en agrandissant un côté avec au plus
deux sommets extérieurs. Le raccord ne suppose aucune partition
des attaches de \(W_0\) en types complémentaires.

## Deux couleurs sur 19 sommets avec un défaut

Dans un coloriage rouge–vert de \(K_{19}\) auquel il manque au plus
une arête, il y a un \(C_{13}\) ou un \(C_{14}\) monochromatique.

Supposons le contraire. Un cycle monochromatique d’ordre \(l\) pour
\(15\le l\le19\) force ses cordes de sauts \(l-13,l-12\) à être de
l’autre couleur, à l’exception de l’unique arête absente. En effet
une corde joignant deux sommets à ce saut referme avec l’arc long
un cycle de 14 ou de 13 sommets. Pour chacun des cinq ordres,
le [certificat des cordes](c13-bloc36-temoins-cordes.json) donne un
\(C_{13}\) sur ces sauts. L’intersection des ensembles d’arêtes
de toutes ses rotations est vide. Une rotation évite donc le
défaut éventuel. Les deux circonférences sont au plus 12.

Prenons la couleur la plus dense, disons rouge. Elle a au moins
85 arêtes. Si son plus grand bloc a ordre \(r\le8\), un bloc d’ordre
\(a\) coûte \(a-1\) et a au plus \(4(a-1)\) arêtes. Le total est au
plus \(4\cdot18=72\). Pour \(9\le r\le11\), on peut choisir sept
sommets hors du bloc en évitant l’extrémité extérieure de l’éventuel
défaut de la coupe. Chacun a au plus un voisin rouge dans le bloc
et chaque paire a au moins \(r-2\ge7\) voisins verts communs.
Pour \(r=12\), les sept sommets extérieurs restent tous disponibles,
et une paire a au moins \(r-3\ge9\) voisins verts communs, même avec
le défaut. En ordonnant les sept sommets en cercle et en choisissant
successivement sept représentants verts distincts dans le bloc,
on obtient un \(C_{14}\) vert.

Pour \(13\le r\le17\), la [borne de Kopylov](https://arxiv.org/pdf/1704.02866#page=2)
et le budget extérieur donnent
\(e_{\rm rouge}\le K(r,13)+\binom{20-r}{2}\le84\).
Ici les autres blocs coûtent au total au plus \(19-r\) et le
plafond est atteint dans le budget en les concentrant dans un
seul bloc. Pour \(r=18,19\), le bloc rouge a respectivement au moins
84 et 85 arêtes. Ces minima dépassent les seuils de stabilité
78 et 83 et les plafonds 69 et 71 de \(H_{r,13,2}\).
Le [théorème 2.3 de Füredi–Kostochka–Luo–Verstraëte](https://arxiv.org/pdf/1704.02866#page=4)
impose alors que le bloc soit un sous-graphe de \(H_{r,13,6}\).
Ce dernier contient un stable de taille \(r-6\). Si \(r=19\),
le vert forme sur ce stable un \(K_{13}\) privé d’au plus une
arête, qui possède un cycle hamiltonien. Si \(r=18\), le stable
a douze sommets formant un quasi-\(K_{12}\) vert. Le sommet extérieur
a au plus un voisin rouge dans le bloc et il y a au plus une
arête absente, donc il possède au moins dix voisins verts sur ces
douze sommets. Un chemin hamiltonien vert à deux extrémités
choisies parmi ces voisins ferme le \(C_{13}\). Dans un complet
privé d’une arête sur au moins cinq sommets, un tel chemin
entre extrémités fixées se construit en ordonnant les sommets
intérieurs pour éviter la seule paire interdite.

## Du C₁₄ au noyau, avec le défaut

Sur les quatorze sommets d’un \(C_{14}\) rouge, numérotés en ordre
cyclique, une corde rouge de saut 2 fermerait \(C_{13}\). Les seules
autres cordes dans une même parité, à rotation et réflexion près,
sont \(0\,4\) et \(0\,6\). Sous l’hypothèse que cette corde soit rouge,
le certificat fournit des cordes forcées vertes et des \(C_{13}\)
verts possibles. Une corde est forcée à l’autre couleur lorsque
la colorer dans la couleur testée compléterait un \(C_{13}\) dont
les douze autres arêtes sont déjà établies. Le défaut unique
est évité systématiquement. Seules les arêtes communes à tous
les premiers cycles de chaque cas nécessitent une chaîne distincte.
Le certificat couvre ces huit et cinq positions respectivement.
Le [rejeu](verifier-c13-bloc36-pontage.py) contrôle chaque implication
par son cycle témoin. Il n’énumère aucun coloriage.

Chaque parité forme donc une clique verte, avec éventuellement le
défaut unique. Deux arêtes vertes disjointes entre parités donnent
un \(C_{13}\) vert en choisissant des chemins de 6 et 7 sommets
dans les deux quasi-cliques et en les reliant par ces arêtes.
Les arêtes vertes traversant la coupe forment donc une étoile
éventuellement vide. En retirant son centre, ou un sommet
arbitraire si la coupe verte est vide, on obtient deux quasi-cliques
vertes de tailles 6 et 7 avec une coupe rouge, à la seule arête
absente près. On peut échanger les couleurs.

Dans la coupe de couleur opposée, une paire d’extrémités de côtés
différents se joint par un chemin de 11 arêtes. Prenons six
sommets par côté avec les deux extrémités. Dans le complet biparti
on les alterne, puis on ordonne les cinq places libres de chaque
côté pour éviter le défaut. Si une extrémité du défaut est un
sommet intérieur, elle a au plus deux places interdites une fois
l’autre fixée. Si les deux extrémités du défaut sont celles du
chemin, l’arête n’est jamais utilisée. Cela suffit aussi quand le
défaut n’est dans aucune coupe.

## Deux noyaux dans les profils bleus

Appelons \(A,B\) les côtés du bloc bleu d’ordre 36. Le bloc bleu
extérieur d’ordre 12 est un complet avec au plus un défaut.
S’il ne rencontre pas le grand bloc, au plus un de ses sommets
a un voisin bleu dans le grand bloc. En effet, dans sa composante
extérieure toutes les attaches vont au même sommet du grand bloc.
Deux arêtes de ce sommet vers le bloc d’ordre 12 l’agrandiraient
en un sous-graphe 2-connexe. On peut donc choisir onze sommets
\(W_0\) sans attache bleue vers \(A\cup B\). Si les deux blocs
se rencontrent en \(v_0\), on prend les onze sommets autres que
\(v_0\). On retire \(v_0\) du côté qui le contient pour obtenir les
côtés propres, c’est-à-dire entièrement reliés à \(W_0\) en rouge
ou en vert.

Au moins un côté propre a 18 sommets ou plus. Il fournit un
ensemble rouge–vert de 19 sommets en gardant 18 sommets de
ce côté et en ajoutant un sommet de \(W_0\). Ce grand côté
perdra au plus un sommet auxiliaire dans son noyau.

Si l’autre côté propre a au moins 17 sommets, on en garde 17 et
on ajoute deux sommets de \(W_0\). Le seul défaut possible se trouve
entre les deux sommets ajoutés. Au plus trois sommets de \(W_0\)
ont été employés dans les deux augmentations. Après restriction
des noyaux aux côtés propres, l’autre côté perd au plus deux
sommets auxiliaires. Ses deux tailles de clique dominent
coordonnée par coordonnée, après tri, l’un des couples \((4,7),(5,6)\).
Le grand côté domine \((5,7)\) ou \((6,6)\).

Le dernier cas est un côté propre de taille 16 issu du côté de 17,
avec \(v_0\) sur ce côté. Le bloc bleu principal a exactement
323 arêtes. Le budget extérieur exige 69 arêtes, donc un
\(K_{12}\) et un triangle complets, et aucun autre bloc non trivial.
Le graphe bleu est connexe, puisque les coûts des trois blocs
totalisent 48. Comme \(K_{12}\) rencontre déjà le bloc principal
en \(v_0\), le triangle est accroché par un sommet à leur union.
S’il était accroché au côté original de taille 17, le côté de 19
et deux sommets extérieurs indépendants en bleu donneraient
un stable de taille 21. Il est donc accroché soit au côté de 19,
soit à un sommet extérieur du \(K_{12}\). Ses deux nouveaux
sommets ne touchent pas en bleu le côté de 17. On ajoute ces deux
sommets au côté original de 17, formant encore \(K_{19}\) privé
d’une arête dans les couleurs rouge et verte. Dans ce noyau,
on retire jusqu’à trois sommets pour avoir les cliques dans
le côté propre, les deux auxiliaires et \(v_0\). Les tailles
dominent alors \((3,7),(4,6)\) ou \((5,5)\). Les deux auxiliaires
sont hors de \(W_0\). Il reste donc au moins dix sommets de
\(W_0\) après exclusion de l’unique auxiliaire du grand côté.

Dans tous les cas, on possède deux noyaux, un sur chaque côté,
et une réserve \(W^\ast\) qui exclut du \(W_0\) les auxiliaires.
Les cliques à l’intérieur des côtés propres sont complètes.
Une arête manquante éventuelle dans les noyaux agrandis ne
touche que leurs auxiliaires. Pour chaque \(w\in W^\ast\), dans
chaque noyau, \(w\) doit être entièrement joint à au moins une
des deux cliques propres dans leur couleur interne. Sinon,
deux attaches dans la couleur de la coupe vers deux cliques
opposées fermeraient le chemin de 11 arêtes dans le noyau
agrandi. Ce chemin est disjoint de \(w\), qui n’est dans aucune
augmentation.

## Pontage des deux noyaux

**Même couleur interne.** Affectons chaque sommet de \(W^\ast\)
à une paire de cliques auxquelles il est entièrement joint
dans la couleur interne commune, une sur chaque côté. Pour
deux cliques de tailles \(x,y\), si la classe affectée contient
\(j=\max(2,13-x-y)\) sommets, on choisit \(13-j\) sommets dans les
cliques et on les divise en \(j\) chemins non vides internes
aux cliques. Ici \(x+y\ge8\), donc \(2\le j\le5\), et les chemins
se forment en divisant d’abord selon les deux cliques, puis en
coupant les suites. Les \(j\) sommets de \(W^\ast\) relient
les chemins en un \(C_{13}\). La classe a donc au plus
\(\max(1,12-x-y)\) sommets. La somme des quatre plafonds est au
plus 6 dans le cas ordinaire et au plus 8 dans le dernier cas.
Ces plafonds sont strictement inférieurs à \(|W^\ast|\), qui
vaut au moins 8 ou 10 respectivement. Le vérificateur établit
la comparaison sur les dix couples minimaux, par monotonie.

**Couleurs internes opposées.** On nomme rouge la couleur
interne des cliques du côté le plus petit, vert celle des
cliques du grand côté. Au moins quatre sommets de \(W^\ast\)
sont entièrement rouges vers une même clique du petit côté,
qui a au moins trois sommets. Appelons-les \(L\). Si deux
sommets \(w,w'\) de \(L\) possédaient deux voisins rouges
distincts \(x,y\) dans l’union des deux cliques vertes du grand
côté, on construirait un \(C_{13}\) rouge par pontage. En effet,
la coupe rouge est complète entre ces cliques, chacune d’ordre
au moins cinq. Si \(x,y\) sont dans la même clique, on les
joint par un chemin rouge de neuf sommets dans cette coupe,
en prenant cinq sommets d’un côté et quatre de l’autre, puis
on utilise deux sommets dans la petite clique rouge. Si \(x,y\)
sont dans des cliques différentes, le chemin dans la coupe
emploie huit sommets, et on en utilise trois dans la petite
clique rouge. Les deux sommets \(w,w'\) complètent le cycle
dans les deux cas.

Ainsi au plus un membre de \(L\) a deux voisins rouges ou plus
vers l’union des cliques vertes. Au moins trois membres de \(L\)
sont verts vers chacune de ces cliques à une exception au
plus. Choisissons trois tels sommets. Dans la première clique
verte, un chemin sur cinq sommets relie les deux premiers
par leurs attaches. Dans la seconde, choisissons deux chemins
disjoints de deux et trois sommets pour relier respectivement
le deuxième au troisième et le troisième au premier. Les
quatre extrémités de ces deux chemins se choisissent distinctes
parmi cinq sommets, parce que chacune a une liste d’au moins
quatre choix. Le dernier sommet complète le chemin de trois.
Cela donne un \(C_{13}\) vert avec dix sommets des cliques et
trois de \(W^\ast\).

La contradiction exclut l’ordre bleu 36 pour les deux
bipartitions, y compris les défauts et les placements
possibles des blocs extérieurs. Les ordres du plus grand bloc
de la couleur dense passent de \(36,\ldots,49\) à
\(37,\ldots,49\). La borne supérieure de Ramsey pour \(C_{13}\)
reste ouverte.
