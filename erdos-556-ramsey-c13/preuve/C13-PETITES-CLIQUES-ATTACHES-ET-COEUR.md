# \(C_{13}\) · Attaches et cœur des petites cliques

On reprend le [bloc dense et sa longue oreille minimale](C13-PETITES-CLIQUES-OREILLES-LONGUES.md).
Le nombre de clique est \(a\in\{3,4,5\}\), le seuil des
chemins interdits entre extrémités incompatibles est
\(T=12-a\), et l’oreille \(P\) a \(p\ge11\) arêtes.
Notons \(Q=B-(K_a\cup P)\), \(M\) les sommets de \(Q\)
à au moins deux attaches dans \(K_a\) et \(L=Q\setminus M\).

## Compter ensemble les deux familles d’attaches

Pour les cordes, on reprend le trajet à deux cordes du
[cas \(K_6\)](C13-CLIQUE6-ORDRE46-CORDES-ET-ATTACHES.md#cordes-pour-les-deux-longueurs).
Si les cordes \((i,p-j)\) et \((i',p-j')\) vérifient
\(i<i'\) et \(j>j'\), le trajet obtenu a longueur
\(p+2-(i'-i+j-j')\). La paire est donc incompatible quand
la différence entre parenthèses est dans \([3,p+2-T]\).
Chaque paire disjointe de cordes ainsi incompatible
retire une unité au plafond.

Le contrôle retient une corde de plus grand \(i+j\),
lorsqu’il en existe une. Entre un bout et une position
de \(P\), on prend le segment direct et, lorsque les
deux segments sont disjoints, le trajet qui traverse
cette corde. Pour un sommet de \(Q\) qui termine un
retour de longueur \(q\) depuis \(M\), une attache à
une position est interdite si l’un de ces trajets
produit une longueur totale dans \([T,p-1]\) après
les \(q+1\) arêtes du retour et de l’attache.

On traite en même temps le degré vers la clique. Un
sommet de \(M\) est incompatible avec les deux bouts
et satisfait la restriction de retour avec \(q=0\).
Un sommet de \(L\) à une attache dans \(K_a\) est
incompatible avec au moins un bout. Il est incompatible
avec tout bout à attaches multiples. On retient le
maximum entre son budget avec cette attache unique
et son budget sans attache à la clique.
Les drapeaux indiquant les bouts multiples restent
les mêmes quand on compte la coupe de \(K_a\) vers \(P\).
À longueur 11, les ancres des deux bouts sont disjointes.

Indépendamment des retours, deux attaches d’un même
sommet à \(P\) ne peuvent être à distance dans
\([3,p+2-T]\). Les groupes de positions consécutivement
séparées d’au plus deux ont une largeur au plus deux.
En effet, le premier dépassement de largeur deux
créerait un écart de trois ou quatre, tous deux interdits.
Entre deux groupes, l’écart est au moins \(p+3-T\).
Deux groupes portent au plus six attaches. Trois
groupes portent au plus \(p-2(p+3-T)+3\le4\), et
quatre groupes sont impossibles. Un calcul d’intervalles
donne le plafond exact sur les positions autorisées.

## Le cœur de la coupe

Posons \(d=\lceil T/2\rceil\). Dans la coupe bipartie
\(M,L\), un chemin de \(2d\) arêtes entre multiples est
interdit. Chaque composante de son \(d\)-cœur est donc
un \(K_{d,t}\), avec les \(d\) sommets du côté \(M\).
En effet, le degré minimal permet de construire un
chemin de \(2d-2\) arêtes avec \(d\) sommets dans \(M\).
Une extrémité a un voisin supplémentaire du côté \(L\).
Ce voisin voit précisément les \(d\) multiples du
chemin, sinon le chemin interdit se prolonge. On
obtient un cycle de longueur \(2d\). Un multiple
extérieur arrivant directement sur ce cycle par le
côté \(L\) donne un chemin interdit. S’il arrive sur
le côté \(M\) par un sommet hors du cycle de \(L\),
les deux arêtes d’arrivée et \(2d-2\) arêtes du
cycle donnent encore le chemin interdit. La connexité
écarte ainsi tout autre multiple. Le degré minimal
complète alors la coupe de la composante.

Si le cœur a \(c\) composantes et \(l_c\) sommets du
côté \(L\), le retrait de degré au plus \(d-1\) donne
\[
e(M,L)\le(d-1)|Q|+l_c-(d-1)dc.
\]
Les multiples du cœur terminent tous les retours
pairs de 0 à \(2d-2\). Les autres sommets du cœur
terminent tous les retours impairs de 1 à \(2d-1\).
Ces deux faits alimentent le plafond des attaches.
Si \(T\) est impair, aucun multiple hors d’une
composante ne touche ses multiples dans \(M\), car
une arête supplémentaire donnerait un retour de
\(2d-1=T\) arêtes. Dans un groupe de \(t\) sommets
du côté \(L\), tout sommet hors du groupe a au plus
un voisin dans le groupe. Deux voisins complèteraient
un chemin de \(2d\) arêtes entre multiples. Pour
\(t\ge d+1\), un chemin interne de deux arêtes
produirait le même retour, donc les arêtes internes
forment un couplage. On conserve le plafond de ce
groupe et le plafond extrémal du reste de \(L\).

## Le second plafond lorsque le reste porte des chemins

On réutilise le [retrait de Brandt et le nettoyage de la coupe dense](C13-CLIQUE6-DERNIERE-COUPE.md#la-coupe-quand-le-côté-non-multiple-est-dense)
sur \(Q\). Le plafond de courte circonférence est
calculé sur ses blocs par Kopylov et Turán avec nombre
de clique au plus \(a\). Un arrêt biparti nettoyé
donne les chemins de longueur paire 2 à 10 au sein
d’un côté, et impaire 3 à 11 entre côtés.

Dans un même côté nettoyé, les attaches de deux sommets
distincts sur \(P\) sont à distance au plus quatre.
Sinon l’un des retours pairs produit une oreille
raccourcie de longueur entre \(T\) et \(p-1\).
Si tout le côté couvre un intervalle de largeur au
plus quatre, chaque sommet donne au plus trois
attaches sur \(P\). Sinon les deux positions extrêmes
appartiennent à un même sommet, et les autres sommets
ont leurs attaches dans un intervalle de largeur au
plus trois. Avec un côté nettoyé de taille \(g\), on
obtient \(3g+3\), puis \(3g+6\) sur les deux côtés
ensemble pour leur taille totale \(g\).

Les sommets nettoyés qui touchent \(K_a\) se concentrent
sur un seul côté. Des ancres sur côtés opposés
fermeraient \(C_{13}\) avec un chemin de 11 arêtes
si elles coïncident, et de 9 arêtes avec deux arêtes
internes à la clique si elles sont distinctes. Sur
un même côté, deux voisins de la clique ne peuvent
choisir des ancres distinctes, via le chemin de 10
arêtes. Le nombre total d’attaches à \(K_a\) depuis
les sommets nettoyés est donc au plus le maximum de
\(a-1\) et de la taille du grand côté biparti.

Le [contrôle](verifier-c13-petites-cliques-attaches-et-coeur.py)
combine les budgets des deux coupes, les retours et les
plafonds d’arêtes. Il exclut les ordres 38 à 41 pour
chacune des trois tailles de clique. Les variables
parcourues sont des longueurs, positions et effectifs.
