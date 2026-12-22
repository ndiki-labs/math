# Guide de preuve

Ce guide précise les hypothèses et les vérifications finies
du manuscrit. Les identifiants, fichiers et empreintes sont
consignés dans l’[index des certificats](../proof/certificates.json).

## Borne d’indépendance

À l’ordre 18, le sommet distingué du cas $7+10$ rejoint
le petit côté. Il a au plus un voisin bleu dans le $K_{10}$
et donne un noyau $8+10$. Les cas $8+9$ et $8+8$ se
traitent en laissant le sommet distingué à l’extérieur.
Les groupes $X,Y$ évitent le vert vers $A,B$, respectivement,
avec $|X|\ge11$ et $|X|+|Y|=21$. Le groupe $W\subseteq X$
réunit les sommets ayant au plus un voisin vert dans $B$.
Cinq connecteurs rouges dans $A$ montrent que $X$ est un
stable rouge. Une arête verte dans $X-W$ se ferme par un
chemin vert de longueur huit entre deux voisins distincts
dans $B$. Ainsi $X-W$ est une clique bleue et $W$ est
non vide.

Pour $x\in X,y\in Y$, un sommet $w\in W-\{x\}$ donne un
chemin rouge de longueur huit de $x$ à $w$ via $A$
puis une rallonge de longueur deux de $w$ à $y$ via $B$.
Cela interdit une arête rouge $xy$. Lorsque $|W|\ge2$,
deux sommets de $W$ reliés par un chemin rouge de longueur
six permettent une rallonge de deux arêtes à chaque extrémité.
Cela interdit le rouge dans $Y$. Lorsque $W=\{w\}$,
les tailles sont $|X|=11$ et $|Y|=10$. L’argument
des connecteurs dans $B$ rend $Y$ stable en rouge.
Pour fermer une arête rouge $wy$, ordonnons quatre autres
sommets de $Y$ entre $w$ et $y$. La première paire a au
moins trois représentants rouges et les quatre autres en ont
au moins quatre. Au moins l’une de ces dernières en a cinq
pour un ordre bien choisi. Hall donne cinq représentants
distincts. Les 21 sommets sont donc stables en rouge dans
les deux cas. [Premier certificat](../proof/evidence/stable-attachments-certificate.json)

Pour le stable de taille 17, notons $P$ le groupe extérieur
ayant au moins deux voisins verts dans le grand côté $B$
et $W$ le reste. Un sommet de $W$ a au plus deux voisins
non rouges dans $B$. Le sommet spécial garde ce plafond dans
le type $7+9$, car il fournit une seconde insertion dans
$K_9$. Il peut aussi fournir une quatrième insertion dans
$K_7$ quand les trois autres forment une forêt de chemins.

Pour les profils communs, les attaches et les ancrages donnent
une clique bleue $P$ de taille 7 à 10 et un stable rouge $W$
de taille 14 à 17. La coupe bleue de $P$ au petit côté est
une étoile ou est vide. Deux arêtes disjointes y joindraient
des chemins bleus sur cinq et six sommets. Au moins
$|P|-1$ sommets de $P$ ont donc six voisins rouges dans le
petit côté. Une arête rouge de ces sommets vers $W$ force
une clique bleue d’au moins 13 sommets. Sinon $W$ se prolonge
en un stable rouge de plus de 17 sommets.
[Ancrages](../proof/evidence/stable17-anchors-certificate.json)
· [Étoiles](../proof/evidence/stable17-stars-certificate.json)

Dans le cas spécial clairsemé, au plus deux sommets extérieurs
ont trois voisins bleus ou plus dans le petit côté. Le test des
chemins rouges donne $|P_2|\le10$ pour les sommets de $P$
de degré bleu au plus deux vers ce côté. Il y a donc au moins 12
sommets de $W$ du même type. Le critère des douze interdit le
rouge entre $P_2$ et $W$. Si $|P_2|\ge6$, les chemins
rouges imposent aussi que $P_2$ soit stable en rouge. Sinon
$|P_2|=5$ et $|W|=17$, et un seul sommet de $P_2$ suffit
pour dépasser 17. [Cas à peu de fortes attaches](../proof/evidence/stable17-sparse-certificate.json)

| Union des voisinages bleus dans le cas régulier | Vérification |
| --- | --- |
| Au plus quatre sommets | Connecteurs rouges hors de l’union et cas limite $|P|=13$. [Certificat](../proof/evidence/stable17-four-certificate.json) |
| Cinq | 52 classes maximales, dont 46 exclues par les arêtes extérieures, puis les détours rouges et bleus. [Certificat](../proof/evidence/stable17-five-certificate.json) |
| Six | Forêts de quatre arêtes à deux composantes et contraintes sur les arêtes rouges extérieures. [Certificat](../proof/evidence/stable17-six-certificate.json) |
| Sept | Insertion de $P_3\sqcup P_2\sqcup P_2$ et relais rouges choisis aux extrémités. [Certificat](../proof/evidence/stable17-seven-certificate.json) |

## Blocs denses et chemins prescrits

Les sommets extérieurs à un noyau se répartissent entre
$X,Y,Z$, selon qu’ils touchent le premier côté, le second,
ou aucun des deux. Un chemin de longueur neuf interdit de
toucher les deux côtés. Une arête dans $X$ ou $Y$ impose
une unique attache commune à ses extrémités. Un sommet non
isolé dans sa classe ne touche pas l’autre classe, et un
sommet de $Z$ ne touche pas les deux classes. Les chemins
extérieurs de longueur trois ou quatre se ferment en $C_{11}$
avec les chemins prescrits.

Si $Z=\varnothing$, notons $i,j$ les nombres d’isolés
de $X,Y$ et $p,q$ leurs nombres de non-isolés. Avec les
côtés de tailles $a,c$, l’indépendance donne
$i+\mathbf1_{p>0}\le16-c$ et $j+\mathbf1_{q>0}\le16-a$.
Les isolés et le noyau fournissent au plus $(a+j)(c+i)$
arêtes. On identifie les attaches uniques des composantes
non triviales pour borner leurs arêtes et attaches par
$\min\{f(p+1),5p\}$ et $\min\{f(q+1),5q\}$. Un
chemin extérieur sur dix sommets se fermerait via l’attache.
Le calcul donne au plus 273 arêtes.

Un côté de taille 16 force $Z=\varnothing$. Aux tailles
$15+15$, un sommet de $Z$ forcerait une clique extérieure
de taille 11. Aux tailles $15+14$, $Y\cup Z$ est une
clique et $\alpha(X\cup Z)\le2$. Le nombre d’isolés dans
$X$ donne un plafond de 273 ou un cycle interdit. Cela
épuise les noyaux d’ordre au moins 29.
[Certificat des noyaux et du budget par blocs](../proof/evidence/dense-block-certificate.json)

À l’ordre 32, les budgets du retrait de 32 à 29 sont 229,
218, 208 et 198. Le plafond non biparti de Brandt à 29
vaut 197. Dans une transition bipartie, les familles de
chemins disjoints en arêtes sont comparées au défaut.
À 30 et 31, un sommet de degré au plus six permet un retrait
supplémentaire. Sinon les chemins se construisent via des
sommets à qui il manque au plus trois arêtes. On obtient à
nouveau un noyau interdit. [Certificat de la réduction initiale](../proof/evidence/dense-block-certificate.json)

| Ordre du bloc | Seuil d’arêtes | Fermeture du dernier cas |
| ---: | ---: | --- |
| 33 | 238 | À 28 sommets et 186 arêtes, les chemins de longueur cinq permettent l’ajout final. [Certificat](../proof/evidence/block33-certificate.json) |
| 34 | 246 | À 27 sommets et 174 arêtes, on ajoute deux sommets. À 28, on ajoute un sommet ou on poursuit le retrait. [Certificat](../proof/evidence/block34-certificate.json) |
| 35 | 253 | Trois ajouts à un noyau de 26 sommets et 160 arêtes. [Certificat](../proof/evidence/block35-certificate.json) |
| 36 | 259 | Le comptage dans le bloc force cinq ajouts au noyau de 24 sommets et 137 arêtes. [Certificat](../proof/evidence/block36-certificate.json) |
| 37 | 264 | À 22 sommets et 114 arêtes, l’égalité force $K_{13,9}$, puis $K_{13,15}$ et un dernier ajout. [Certificat](../proof/evidence/block37-certificate.json) |
| 38 | 268 | Les réattachements traitent les petits ordres. Les trois derniers profils à 23 et les transitions plus grandes donnent un noyau de degré minimal huit. [Retrait](../proof/evidence/block38-peeling-certificate.json) · [Ordre 20](../proof/evidence/block38-transition20-certificate.json) · [Ordre 21](../proof/evidence/block38-transition21-certificate.json) · [Ordre 22](../proof/evidence/block38-transition22-certificate.json) · [Clôture](../proof/evidence/block38-closure-certificate.json) |
| 39 | 271 | Les quatre budgets de 17 à 15 laissent un reste court avec un $C_{10}$. Le contrôle des 744 profils d’attaches donne 174 états à réattacher et les exclut. [Réduction](../proof/evidence/block39-reduction-certificate.json) · [Réattachements](../proof/evidence/block39-lifts-certificate.json) · [Clôture](../proof/evidence/block39-cycle10-certificate.json) |

## Bicliques et réduction héréditaire

Fixons les côtés $A_0,C_0$ du $K_{5,5}$ de départ, puis
un noyau maximal de côtés $A,C$. Un sommet s’insère s’il a
au moins deux voisins du côté opposé et partage un voisin
avec chaque sommet de son nouveau côté. La maximalité impose
à tout sommet extérieur à attaches multiples une ligne de
la coupe qui manque l’ensemble de ses voisins. À l’ordre 41,
soit $D=ac-e(A,C)$. Les défauts $d_A,d_C$ sur
$A\times C_0$ et $A_0\times C$ vérifient $d_A+d_C\le D$.
Une ligne de $C_0$ laisse au plus $\min(a-5,d_A)$ attaches
vers $A$. Hors de $C_0$, elle en laisse au plus $D-d_A$.

Les sommets $A_*\subset A$ ayant au moins trois voisins dans
$C_0$ ont des voisinages qui s’intersectent. On peut
les ajouter au noyau initial. Posons $b=a-|A_*|$.
On appelle admissible un sommet extérieur qui voit au moins
deux sommets de $A_*$ et au moins un de $A_0$. Pour un
$h\in A_*$ fixé, au plus $c+b-5$ sommets admissibles
voient $h$. Sinon on pourrait tous les insérer et dépasser
le noyau maximal. La somme de ces bornes et du budget des
sommets non admissibles donne le plafond d’attaches vers
$A$. Le calcul symétrique vers $C$ et la borne sur le
complément ferment le test.
[Pivot](../proof/evidence/block40-41-pivot-certificate.json)
· [Rectangles et plafonds](../proof/evidence/block41-k55-certificate.json)

## Graphes minimaux sans triangle

À maille neuf, chaque double attache est portée par un arc
de longueur deux. Les tests des cycles imposent que les
porteurs des doubles attaches forment un stable. À maille
sept, on les range selon le sommet intermédiaire de l’arc.
Les arêtes restent entre classes consécutives. Les chemins
de longueur deux bornent le nombre de classes visibles
depuis le reste et donnent le budget de coupe.
[Maille neuf](../proof/evidence/minimal-odd-girth9-certificate.json)
· [Maille sept](../proof/evidence/minimal-odd-girth7-certificate.json)

À maille cinq, si deux pentagones sont disjoints, on choisit
une paire maximisant le nombre d’arêtes $b$ entre eux.
Un sommet à double attache peut remplacer le milieu de son
arc de longueur deux. La maximalité borne alors ses attaches
à l’autre pentagone. Le calcul examine 25 531 coupes
étiquetées sans triangle et 297 classes à symétrie près.
La coupe vers le reste est au moins
$\max\{10\delta-2(10+b), T(n)+1-(10+b)-T(n-10)\}$.
Pour un seul pentagone, les listes de degrés biparties,
les chemins et l’exclusion de $K_{5,5}$ bornent le reste
biparti. Dans le reste non biparti sans deuxième pentagone,
un plus court cycle impair impose un budget supplémentaire.
[Maille cinq](../proof/evidence/minimal-odd-girth5-certificate.json)

## Cliques dans le graphe minimal

Une clique d’ordre $q$ fournit toutes les longueurs de
chemins de 1 à $q-1$ entre deux extrémités distinctes.
On traite les oreilles de la plus longue à la plus courte.
Pour chaque oreille, on énumère les cordes et les attaches.
Selon la longueur, le degré minimal permet d’ajouter un ou
deux sommets. Les spectres de chemins bornent les masques
d’attaches au noyau et les paires de masques réalisables.
Si un masque a taille au plus $u$, le budget d’arêtes
incidentes au noyau $S$ est au plus
$e(S)+u(n-|S|)$. Les déficits de degré, les tests par
paires et les séparateurs des couches renforcent cette borne.

| Clique maximale | Ordre des cas |
| --- | --- |
| $K_7$ | Oreille de longueur quatre. Les 5 693 noyaux échouent au budget incident ou aux voisinages extérieurs disjoints. [Certificat](../proof/evidence/minimal-k7-certificate.json) |
| $K_6$ | Oreilles de longueur cinq ou quatre. Sans longueur cinq, l’extension forcée et les couches exigent trop de sommets. [Certificat](../proof/evidence/minimal-k6-certificate.json) |
| $K_5$ | Les oreilles courtes et les séparateurs forcent une longueur cinq ou six, puis les déficits de degré se contredisent. [Certificat](../proof/evidence/minimal-k5-certificate.json) |
| $K_4$ | Longueurs sept à quatre, puis utilisation de la coupe en leur absence. [Certificat](../proof/evidence/minimal-k4-certificate.json) |
| $K_3$ | Les séparateurs donnent la 5-connexité. On traite les longueurs huit à quatre et le cas sans ces oreilles. À l’ordre 41, le dernier noyau de longueur huit plafonne à 79 arêtes incidentes contre 83 nécessaires. [Certificat](../proof/evidence/minimal-triangle-certificate.json) |
