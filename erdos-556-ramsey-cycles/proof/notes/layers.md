# Réduction par couches de la coupe bipartie impaire

Soit $m\ge1499$. On considère un contre-exemple à $C_{2m+1}$ sur
$K_{8m+1}$. Bleu est la couleur la plus dense, de taille au moins
$E=(32m^2+4m)/3$, et les stables bleus ont taille au plus $4m-4$.
L’induit initial de la rampe est supposé biparti, d’ordre au moins
$4m+1$. On montre qu’un induit agrandi atteint un ordre déjà
exclu par le pontage, ou possède un ordre
strictement supérieur à $\alpha_*m$, où $\alpha_*=4+4\sqrt2/3$,
et au plus un sommet à attaches multiples à l’extérieur.

## Durée du transport

Les raccords sur le cycle donnent
toutes les longueurs de la bonne parité dans $[6,2m-1]$. Pour le
cas déséquilibré, l’arc à insérer a une longueur comprise entre deux
et $2m-3$, car les deux raccords utilisent au plus quatre arêtes.
Le même argument de rotation s’applique à chaque longueur. Le cas
presque équilibré relève du théorème de bipanconnexité employé dans
la preuve initiale.

À chaque couche, les sommets extérieurs à attaches multiples ne
touchent qu’un côté. On les ajoute tous au côté opposé selon le
[transport](transport.md). En tenant compte de zéro,
une ou deux extrémités ajoutées, la borne inférieure de la réserve
de longueurs augmente d’au plus deux. Après $j$ couches, on garde
donc les longueurs de la bonne parité dans $[6+2j,2m-1]$. En
particulier, les deux longueurs requises restent disponibles jusqu’à
$j=m-4$ inclus.

## Budget par couche

À un stade donné, notons $a,b$ les tailles des deux côtés, $t=a+b$,
$z=8m+1-t$ et $q$ le nombre de sommets à attaches multiples de la
prochaine couche. La coupe bleue compte au plus $z+(4m-5)q$ arêtes.
En effet, un témoin simple en envoie au plus une et un sommet
multiple ne touche qu’un côté, de taille au plus $4m-4$. On a ainsi

$$e_{\rm bleu}(K_{8m+1})\le ab+z+(4m-5)q+\operatorname{ex}(z,C_{2m+1}).$$

D’après [Füredi–Gunderson](https://arxiv.org/pdf/1310.6766#page=3),
sur $2m+1\le z\le4m$, le terme extrémal vaut
$\binom{2m}{2}+\binom{z-2m+1}{2}$. La formule à $z=4m$
s’accorde numériquement avec la valeur bipartie $4m^2$. En remplaçant
$ab$ par $t^2/4$ et $z$ par $8m+1-t$, le majorant, à $q$ fixé, est
convexe en $t$ dans la plage où cette formule s’applique. Il suffit
donc de comparer les valeurs aux deux extrémités.

* Pour $4m+1\le t\le147m/25$ et $q\le5$, les majorants aux
  extrémités sont $8m^2+26m-99/4$ et
  $(26627/2500)m^2+(213/10)m-23$. Tous deux sont inférieurs à $E$
  pour $m\ge1499$. À la seconde extrémité, l’écart vaut
  $119m^2/7500-599m/30+23>0$. Donc chaque couche ajoute au moins
  six sommets jusqu’au franchissement de $147m/25$.
* Pour $4m+1\le t\le\alpha_*m$ et $q=0$, les majorants aux
  extrémités sont $8m^2+6m+1/4$ et
  $(32/3)m^2+(6-10\sqrt2/3)m+2$. Le second est sous $E$ de
  $(10\sqrt2-14)m/3-2>0$. Ainsi, jusqu’au franchissement de
  $\alpha_*m$, chaque couche ajoute au moins un sommet.

Au plus $\lceil m/3\rceil$ étapes suffisent dans la première plage
et au plus $\lceil m/100\rceil$ étapes supplémentaires dans la
seconde, puisque $\alpha_*-147/25<1/100$. Une fois le deuxième
seuil franchi, si chaque nouvelle couche ajoute au moins deux
sommets pendant $\lceil3m/5\rceil$ étapes, l’ordre dépasserait $7m$.
On rencontrerait alors un ordre exclu par le pontage. La somme des
trois budgets est au plus $m-4$ pour $m\ge1499$. Ainsi, dans une
branche encore ouverte, on peut s’arrêter avec $q\le1$ et
$\alpha_*m<t\le7m-5$. Il reste au moins $m+5$ témoins simples.

## Borne pour le plus petit côté

Supposons $a=\min(a,b)\le23m/10$. Pour chaque $t>\alpha_*m$, on
majore $ab$ par $c(t-c)$ avec $c=23m/10<t/2$, et $q$ par un.
Si $t\le6m+1$, alors $2m\le z\le53m/25+1$. La formule précédente
(étendue à $z=2m$ par la valeur du complet) donne le majorant
$10{,}5172m^2+7{,}6m-3<E$ en prenant séparément les maxima du
produit et des termes en $z$. Si $t\ge6m+1$, alors $z\le2m$, et
$z+\operatorname{ex}(z,C_{2m+1})=z(z+1)/2$. Le majorant
$c(t-c)+z(z+1)/2+4m-5$ croît en $t$ sur cette plage, car sa
dérivée est $c-z-1/2>0$. Comme $t\le c+4m-4$, il est au plus
$10{,}645m^2+4{,}15m+10<E$. Les deux cas donnent une contradiction,
donc le plus petit côté a strictement plus que $2{,}30m$ sommets.
