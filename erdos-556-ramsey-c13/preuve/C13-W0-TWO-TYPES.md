# Exclusion de deux types d’attaches complémentaires

Conservons \(W_0,A,B\) de la
[réduction des attaches](C13-W0-ALTERNATING.md). Supposons que
\(A\cup B=U\sqcup V\) et que l’on puisse diviser \(W_0\) en deux
groupes. Pour chaque sommet du premier groupe, les arêtes vers \(U\)
sont rouges et celles vers \(V\) vertes, à au plus une exception
dans chaque type. Pour chaque sommet du second groupe, les couleurs
attendues sont échangées, avec la même marge d’erreur. Les exceptions
peuvent dépendre du sommet. Nous excluons ce patron pour toute taille
des deux groupes.

Si le plus petit groupe a de deux à cinq sommets, le plus grand
type parmi \(U,V\) en a au moins 18. Le lemme précédent avec \(q=1\)
s’applique, puisqu’il suffit de 14 sommets.

Supposons maintenant que le plus petit groupe a au plus un sommet.
Quitte à échanger les couleurs, les sommets du grand groupe sont
presque entièrement verts vers \(U\) et rouges vers \(V\).
Choisissons six d’entre eux. Dans chaque type, au plus un sommet
a moins de deux attaches de la couleur attendue vers ces six.
Appelons bons les autres sommets du type.

Le plus grand type a au moins 18 sommets. Comme dans la construction
du chemin de 12 arêtes, pour toute paire de bons sommets de ce type,
les couples successifs parmi les six attaches ont au moins
\(18-2-2=14\) voisins communs disponibles dans ce type après retrait
des deux extrémités. Un tel chemin force les bons sommets du type
dans chaque côté à former une clique de couleur opposée. En l’absence
de \(C_{13}\), ces deux cliques ont au plus 12 sommets chacune.
Le plus grand type a donc au plus 25 sommets en comptant son
éventuel mauvais sommet. L’autre type a au moins \(35-25=10\)
sommets. Le même argument s’y applique, avec \(10-2-2\ge5\).
Ainsi, dans chacun des côtés, les bons sommets de \(U\) forment
une clique rouge et les bons sommets de \(V\) une clique verte,
chacune de taille au plus 12.

Il reste au moins 33 bons sommets dans les deux côtés. Un côté en
contient au moins 17 et y possède donc au moins cinq bons sommets
de chaque type. Prenons trois arêtes disjointes entre les deux types
dans ce côté. Deux sont de la même couleur.

Si ces deux arêtes sont rouges, notons-les \(u_1v_1,u_2v_2\).
L’arête \(u_1u_2\) est rouge. Les bons sommets \(v_1,v_2\) ont des
attaches rouges distinctes parmi les six sommets choisis de \(W_0\).
Prenons ces deux attaches et trois autres parmi les six. Dans cet
ordre, quatre représentants distincts dans \(V\setminus\{v_1,v_2\}\)
se choisissent successivement. Chaque intersection de deux
voisinages contient au moins \(10-2-2=6\) sommets disponibles.
On obtient ainsi un chemin rouge alterné de 10 arêtes entre
\(v_1,v_2\). Les trois arêtes \(v_2u_2,u_2u_1,u_1v_1\) ferment
un \(C_{13}\) rouge. Si les deux arêtes sont vertes, on échange
les deux types et les deux couleurs.

La preuve couvre les deux profils du bloc bleu et les deux
configurations de ses blocs extérieurs. Les attaches de \(W_0\)
qui ne se laissent pas diviser en ces deux types complémentaires
restent à traiter.
