# \(C_{13}\) · Composantes des sommets à attaches multiples de \(K_6\)

On reprend les notations des [bornes par le cœur de la coupe](C13-CLIQUE6-COEUR-ET-CHEMINS-INTERNES.md).
Dans le graphe hors de l’oreille, \(M\) contient les sommets à attaches
multiples et \(L\) les autres. Il n’y a aucun chemin de six arêtes dont
les deux extrémités appartiennent à \(M\).

## Composantes de \(M\) et budget de la coupe

Une composante de \(M\) de taille \(a\ge7\) a au plus \(2a-2\) arêtes. En
ajoutant un sommet universel, on obtient un graphe 2-connexe de
circonférence au plus sept, auquel s’applique la borne de Kopylov
au seuil huit. Pour \(a\le5\), on emploie \(\binom a2\). Pour \(a=6\),
on distingue les composantes à au plus onze arêtes des composantes
denses, qui ont au moins douze arêtes.

Chaque sommet d’une composante dense termine un chemin de quatre
arêtes. Si au moins deux des trois défauts possibles lui sont
incidents, les cinq autres sommets ont au plus un défaut. On prend
un chemin hamiltonien sur ces cinq sommets, partant d’un de ses
voisins, puis on prolonge et tronque. Sinon les cinq autres sommets
ont au moins sept arêtes et contiennent un \(P_5\) par Erdős–Gallai.
Au moins une de ses extrémités est adjacente au sommet choisi, ce
qui permet la même construction.

Un sommet de \(L\) qui touche une composante dense a exactement un
voisin dans \(M\). Deux voisins dans la composante sont déjà interdits
par le lemme du noyau de six sommets. Un voisin dans une autre
composante, suivi du sommet de \(L\), du voisin dans la composante
dense, puis des quatre arêtes internes, donnerait le chemin interdit.

Si le 3-cœur de la coupe \(M,L\) est vide, on retire d’abord les
composantes denses et les sommets de \(L\) qui les touchent. Avec \(r\)
composantes denses et \(s\) tels sommets de \(L\), le budget de la coupe
est \(s\) plus celui d’un biparti 2-dégénéré sur
\(n-6r-s\) sommets, où \(n=|M|+|L|\). Un tel biparti sur \(u\ge3\)
sommets a au plus \(2u-4\) arêtes, en inspectant les trois derniers
sommets du retrait. Les ordres \(0,1,2\) donnent respectivement les
plafonds \(0,0,1\). Il vient \(2(n-6r)-4\) si \(n-6r\ge4\), et
\(2(n-6r)\) suffit aux ordres inférieurs.

Si le 3-cœur de la coupe est non vide, ses composantes sont les
\(K_{3,t}\) déjà obtenus. Aucune composante dense de \(M\) ne les touche
par la coupe, car tout sommet de degré au moins trois du côté \(L\)
évite les composantes denses. Pour \(c\) composantes de cœur et
\(l_c\) sommets actifs du côté \(L\), le plafond de la coupe devient
\(2n+l_c-6c-12r\). On conserve le meilleur de ce gain et du gain
antérieur des réserves. Pour borner \(e(M)\), un triplet de cœur,
ses voisins marqués et le reste se traitent suivant le découpage
précédent. En particulier aucune arête ne joint les composantes
marquées résiduelles au triplet ou à ses voisins marqués.

## Budget des arêtes internes à \(L\)

Soit \(L_t\) le côté non marqué d’une composante \(K_{3,t}\) du
3-cœur. Un sommet non marqué extérieur à \(L_t\) a au plus un voisin
dans \(L_t\). Avec deux voisins, le motif
\(a-l_1-z-l_2-b-l_3-c\), où \(a,b,c\) sont les trois sommets marqués
du cœur, donnerait six arêtes entre deux sommets marqués. Si
\(t\ge4\), un chemin de deux arêtes dans \(L_t\) donnerait le même
motif avec le quatrième sommet non marqué. On a donc
\(e(L_t)\le\lfloor t/2\rfloor\) pour \(t\ge4\), et \(e(L_3)\le3\).
Entre deux groupes de tailles \(t_i,t_j\), la coupe a au plus
\(\min(t_i,t_j)\) arêtes.

Le [vérificateur](verifier-c13-clique6-composantes-marquees.py)
combine les plafonds des composantes marquées, de la coupe, du plus
grand \(L_t\) et de l’ensemble du cœur. Il parcourt les tailles,
les comptes d’arêtes et les nombres d’attaches de bouts. Les
contributions de l’oreille viennent de la réduction précédente.

À l’ordre 44, le plafond devient **375**, contre **377** arêtes
requises. Les 32 profils encore ouverts sont exclus. Aux ordres
45 à 49, les nombres de profils restants sont \(16,88,168,255,351\).
À l’ordre 45, seule une oreille minimale de onze arêtes subsiste.
