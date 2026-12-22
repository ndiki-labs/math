# C₁₃ · Retours prescrits pour le triangle à l’ordre 48 et pour K₅ à l’ordre 49

On reprend les 65 profils du triangle du bloc d’ordre 48 et
les neuf profils de clique maximale cinq du bloc d’ordre 49.
Les planchers sont 391 et 392 arêtes. Les longueurs d’oreille se
mesurent hors de la clique. Les pièces précédentes donnent les
plafonds des deux supports aux extrémités d’un retour ainsi que
les bornes par niveaux d’attache. [Dossier de reprise](C13-ORDRES48-49-BUDGETS.md)

## Restreindre la coupe d’un ensemble à fortes attaches

Si deux sommets de \(M\) portent chacun au moins \(u\) attaches
au motif et que le plafond d’un retour de longueur \(r\) est
inférieur à \(2u\), il n’existe aucun chemin de longueur \(r\)
entre de tels sommets dans le reste. En particulier, le
sous-graphe induit par eux évite ce chemin. On lui applique
le plafond par blocs de Faudree–Schelp utilisé précédemment.
[Plafonds des chemins du reste](C13-ORDRE46-INCIDENCES-PAR-NIVEAUX.md)

Pour un retour de longueur \(2h\), on peut aussi borner la coupe
bipartie entre l’ensemble \(S\) de ces marques et l’ensemble
\(L\) des sommets non marqués. Un induit de cette coupe où les
degrés minimaux sont au moins \(h\) sur \(S\) et \(h+1\) sur
\(L\) contient un chemin alterné de \(2h\) arêtes à extrémités
dans \(S\). On part de \(S\) et on prolonge en évitant les
sommets utilisés, au plus \(h-1\) dans \(L\) et \(h\) dans \(S\).
Si ce chemin est interdit, on retire donc successivement un
sommet de degré au plus \(h-1\) dans \(S\) ou au plus \(h\)
dans \(L\). On s’arrête aux tailles \(|S|=h\) ou
\(|L|=h-1\). Le plafond du biparti complet s’y combine aux
coûts des retraits pour donner
\[
e(S,L)\le (h-1)|S|+h|L|-h(h-1).
\]
On utilise le plafond du biparti complet quand une des parts
est sous la taille de départ de ce calcul. La même inégalité de
coupe s’applique à tout ensemble dont les paires d’extrémités
sont incompatibles, notamment un niveau complet d’attaches.

On additionne les plafonds intérieur et de coupe à celui du
reste non marqué. En comparant au nombre d’arêtes présent, on
obtient un minimum de marques à retirer pour descendre sous
le seuil d’attaches \(u\). Ces marques manquent de tous les
niveaux à partir de \(u\). Le calcul diminue donc simultanément
leurs plafonds au lieu de déduire une seule unité par sommet.

## Composantes des sommets sans départ de trois arêtes

Dans un graphe où aucun chemin simple de trois arêtes ne part
d’un sommet \(x\), les sommets à distance deux de \(x\) ont
chacun un seul voisin. Les arêtes entre voisins de \(x\)
forment un couplage. Les deux bouts d’une telle arête n’ont
aucun voisin supplémentaire dans la composante. La composante
consiste donc en arbres de profondeur au plus deux depuis \(x\)
et en triangles dont seul \(x\) peut se retrouver dans plusieurs.
Sur \(s\) sommets, elle a au plus \(\lfloor3(s-1)/2\rfloor\)
arêtes.

On applique ce comptage aux marques à haut niveau, après
avoir retiré les autres marques et les sommets non marqués
sous un niveau qui interdit les retours de trois arêtes.
La restriction vaut aussi si le chemin passe par un sommet
retiré, pourvu que ses extrémités restent éligibles. Si un
sommet retiré touche au moins trois marques de haut niveau,
tous ses voisins conservés sont isolés dans l’induit restant.
En effet, une arête du reste incidente à un de ces voisins
prolongerait un départ de trois arêtes depuis une des trois
marques distincte de ses deux extrémités. S’il touche
exactement deux marques de haut niveau, la même observation
n’autorise, en plus des voisins isolés, que l’arête reliant
ces deux marques. Avec au plus une marque de haut niveau
attendue, son degré dans le reste est borné par le nombre
de sommets conservés non marqués augmenté d’une unité.
On combine les trois cas avant de réintroduire les arêtes
des sommets retirés.

Pour les retours de deux arêtes, chaque voisin conservé
d’un sommet de haut niveau est une feuille ou l’autre bout
d’une arête entre deux sommets de haut niveau. Lorsque le
retour d’une arête est aussi interdit entre deux hauts
niveaux, ces arêtes sont absentes. Un sommet retiré qui
voit un haut niveau ne peut voir aucun autre sommet conservé.
On couple ainsi la borne des composantes en étoiles à
celle des arêtes perdues lors du retrait. [Première borne des étoiles](C13-ORDRES48-49-BUDGETS.md#cas-à-légalité-et-voisins-de-degré-un)

## Allonger les retours dans une coupe bipartie nettoyée

Sur une coupe de parts \(A,B\) ayant au plus \(D\) défauts,
on garde, de chaque côté, les sommets à au plus \(d_A,d_B\)
défauts. Il en reste au moins
\(|A|-\lfloor D/(d_A+1)\rfloor\) et
\(|B|-\lfloor D/(d_B+1)\rfloor\). Pour disposer de tous
les retours pairs de deux à dix arêtes sur \(A\), on impose
six sommets utilisables dans \(A\) et \(|B|-2d_A\ge5\).
On ordonne les sommets de \(A\) choisis en commençant et
finissant aux extrémités prescrites, puis on choisit des
voisins communs distincts dans \(B\) entre deux sommets
consécutifs. La condition symétrique vaut sur \(B\).

Pour un retour impair de trois à onze arêtes de \(A\) vers
\(B\), on peut conserver l’orientation de construction du
côté \(A\) si \(|B|-2d_A\ge6\) et si deux sommets utilisables
de \(A\) au moins voient le bout dans \(B\). On choisit un
tel sommet différent du départ. Il est le dernier sommet
de \(A\) sur le chemin. Le choix de cinq voisins communs
successifs au plus se fait comme pour le cas pair, en
évitant le bout fixé dans \(B\). Le calcul vérifie aussi
l’orientation symétrique. Cela permet des tolérances
différentes sur les deux parts. Le plafond d’une paire se
combine avec les deux attaches au moins d’une marque
présente dans la coupe nettoyée.

Quand il y a au plus une marque et que les deux plafonds
pair et impair des sommets non marqués valent au plus
six, on teste également deux supports de chaque côté.
Pour atteindre douze attaches cumulées sur quatre sommets,
toutes les inégalités de paire doivent être à l’égalité.
Il faut donc que les quatre supports aient taille trois.
Le contrôle des supports sur le motif fixé peut exclure
cette possibilité. Pour des parts non marquées de tailles
\(a,b\ge2\), la somme sur toutes les paires de chaque part
donne alors \(2b A+2a B\le11ab\), où \(A,B\) sont leurs
sommes d’attaches. On combine cette borne au plafond
individuel de trois attaches en moyenne dans chaque part.

Le calcul explore des positions d’attache sur un motif fixé,
des tailles de parts et des budgets de degrés. Le
[vérificateur](verifier-c13-retours-et-composantes.py)
produit le [certificat](certificat-c13-48-triangle-49-k5-retours.json).

## Fermetures obtenues

Les 65 derniers profils du triangle à l’ordre 48 donnent au
plus 390 arêtes, contre 391 nécessaires. Les exclusions
antérieures des cliques de tailles quatre et cinq et les
réductions de maille ferment donc l’ordre 48.

Les neuf derniers profils de clique maximale cinq à l’ordre 49
donnent au plus 391 arêtes contre 392 nécessaires. À cet ordre,
le dossier conserve les 127 profils de clique maximale trois
et les 35 de clique maximale quatre du certificat précédent.
