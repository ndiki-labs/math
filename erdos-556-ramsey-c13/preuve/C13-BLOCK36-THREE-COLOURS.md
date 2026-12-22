# Couplage des trois couleurs au bloc bleu d’ordre 36

Supposons qu’un 3-coloriage de \(K_{49}\) évite \(C_{13}\) dans chaque
couleur. Dans cette branche, la couleur bleue est la plus dense et son plus
grand bloc \(B\) a ordre 36. La [réduction par blocs](C13-DENSE-BLOCK.md)
donne \(K_{17,19}\) ou \(K_{18,18}\) avec au plus une arête manquante. Il y
a au plus 69 arêtes bleues hors de \(B\), donc au plus \(324+69=393\)
arêtes bleues au total. Par maximalité du bleu, chacune des deux autres
couleurs a entre \(1176-2\cdot393=390\) et 393 arêtes et au moins une en
a 392 ou plus.

Nous montrons, sur les deux profils, que les plus grands blocs rouge
et vert sont non bipartis et ont chacun un ordre d’au moins 37.

## Intersection de deux blocs bipartis

Soit \(D\) un plus grand bloc rouge, d’ordre \(r\). Le plafond 378 pour
des blocs d’ordre au plus 35 exclut \(r\le35\). Si \(D\) est biparti,
\(\alpha_{\rm rouge}\le20\) force chaque côté à avoir au plus 20 sommets.
À \(r=40\), les deux côtés auraient exactement 20 sommets. Un sommet
extérieur a au plus une attache rouge dans \(D\), donc il agrandirait un
des côtés en un stable de taille 21. Ainsi \(36\le r\le39\).

On choisit \(s=r-13\) sommets de \(B\cap D\), possible puisque
\(|B\cap D|\ge36+r-49\). Les deux bipartitions les divisent en quatre
classes d’effectifs
\[
\begin{pmatrix}a&b\\ c&d\end{pmatrix},
\]
avec sommes de lignes au plus 19, sommes de colonnes au plus 20 et
\(23\le s\le26\). Toutes les paires d’une même classe sont vertes,
puisque la classe est contenue dans un côté bleu et dans un côté rouge.
Une classe de taille 13 donnerait un \(C_{13}\) vert. Les quatre classes
ont donc chacune au plus 12 sommets.

Les \(ad+bc\) paires de classes opposées traversent les deux coupes. Elles
sont toutes bleues à l’exception d’au plus une. Ainsi la coupe rouge de
\(D\) manque au moins \(ad+bc-1\) arêtes.

## Borne sur les deux produits

Permutons lignes et colonnes pour que \(d\) soit une plus grande entrée.
Alors \(6\le d\le12\). Si \(d\le10\), l’inégalité
\((d-b)(d-c)\ge0\) donne
\[
ad+bc\ge d(s-2d).
\]
La fonction \(d\mapsto d(s-2d)\) est concave. Sur \([6,10]\), ses
valeurs aux deux extrémités, \(6(s-12)\) et \(10(s-20)\), sont au moins
\(8(s-20)\).

Si \(d\ge11\), on a \(b\le20-d\), \(c\le19-d\) et
\((20-d)+(19-d)\ge s-d\). On peut donc transférer les \(a\) unités
vers \(b\) et \(c\) sous ces plafonds. Transférer une unité de \(a\)
vers \(b\) change le produit total de \(c-d\le0\), et vers \(c\) de
\(b-d\le0\). Les plafonds restent inférieurs à \(d\) lors du transfert.
Il suffit de borner le produit après transfert, où \(b+c=s-d\).
Ce produit est concave en \(b\) et son minimum est à un des plafonds.
Les deux valeurs sont \((20-d)(s-20)\) et \((19-d)(s-19)\). Elles
sont toutes deux au moins \(8(s-20)\), car \(d\le12\) et \(s\le26\).

Dans les deux cas, \(ad+bc\ge8(s-20)=8(r-33)\). On obtient les plafonds
suivants en ajoutant le budget des autres blocs rouges.

| Ordre \(r\) | Maximum de paires dans la coupe rouge | Défauts imposés | Autres blocs | Arêtes rouges au plus |
| ---: | ---: | ---: | ---: | ---: |
| 36 | 324 | 23 | 69 | 370 |
| 37 | 342 | 31 | 67 | 378 |
| 38 | 361 | 39 | 66 | 388 |
| 39 | 380 | 47 | 55 | 388 |

Tous les plafonds sont strictement inférieurs à 390. Cela exclut les
plus grands blocs rouges bipartis, et le même argument vaut en échangeant
rouge et vert. Le défaut possible du \(18+18\) est déjà compris dans
les deux colonnes de budget. L’argument couvre les deux profils extérieurs
bleus sans condition supplémentaire sur leur point d’attache.

## Ordres des blocs non bipartis

À l’ordre 36, un bloc non biparti sans \(C_{13}\) a au plus 307 arêtes
par les deux plafonds de [Kopylov](https://arxiv.org/pdf/1704.02866#page=2)
et de [Brandt](https://www.sciencedirect.com/science/article/pii/S0166218X97000322)
utilisés dans la réduction précédente. Les 69 arêtes du reste donnent
au plus 376, ce qui exclut aussi cette possibilité.

Si un plus grand bloc rouge ou vert atteint l’ordre 37, il a entre
323 et 325 arêtes. Il faut au moins 65 arêtes dans les autres blocs.
Le plafond de 59 en l’absence d’un bloc d’ordre 12 impose un tel bloc.
Il a au moins 64 arêtes, car le coût 11 du bloc ne laisse de place
qu’à un pont. Le bloc d’ordre 37 et le bloc presque complet d’ordre 12
forment donc le premier profil restant à coupler aux attaches.

Le [vérificateur](verifier-c13-bloc36.py) recalcule les plafonds d’entiers
à partir du budget antérieur. La preuve sur les quatre classes est
analytique. Aucun coloriage ni aucun tableau de quatre classes n’est
énuméré. La contradiction pour les blocs non bipartis d’ordre 37 à 49
reste ouverte, ainsi que l’exclusion du bloc bleu d’ordre 36.
