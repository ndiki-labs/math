# Réduction par blocs de la couleur dense de K₄₉

Soit \(G\) la couleur la plus dense d'un 3-coloriage de \(K_{49}\)
sans \(C_{13}\) monochromatique. Le partage des \(1176\) arêtes donne
\(e(G)\ge392\). La borne d'indépendance acquise donne \(\alpha(G)\le20\).
On compte les ponts comme blocs d'ordre deux.

## Budget par blocs

Écrivons \(f(s)=\operatorname{ex}(s,C_{13})\), avec \(f(0)=0\).
Le théorème 1 de [Füredi–Gunderson](https://arxiv.org/pdf/1310.6766#page=3)
donne \(\binom{s}{2}\) jusqu'à 12,
\(66+\binom{s-11}{2}\) de 13 à 21, puis \(\lfloor s^2/4\rfloor\).
Pour \(s\ge13\), posons
\[
h(s,\ell,a)=\binom{\ell-a}{2}+a(s-\ell+a),\qquad
K(s,\ell)=\max_{a\in\{2,\lfloor(\ell-1)/2\rfloor\}} h(s,\ell,a).
\]
Un bloc biparti d'ordre \(s\) a au plus \(\lfloor s^2/4\rfloor\) arêtes.
Un bloc de circonférence au plus 12 vérifie \(e\le K(s,13)\) par
[Kopylov, théorème 1.3 dans la présentation de Füredi et al.](https://arxiv.org/pdf/1704.02866#page=2).
Un bloc non biparti de circonférence au moins 13 vérifie
\(e\le D(s)=\lfloor(s-1)^2/4\rfloor+1\), puisque dépasser ce seuil
forcerait \(C_{13}\) par le théorème de [Brandt](https://www.sciencedirect.com/science/article/pii/S0166218X97000322).
On prend donc
\[
u(s)=\min\{f(s),\max(\lfloor s^2/4\rfloor,D(s),K(s,13))\}
\]
pour \(s\ge13\), et \(u(s)=f(s)\) aux ordres inférieurs.

La somme des coûts \(s-1\) des blocs d'une composante d'ordre \(x\)
est \(x-1\), d'après l'arbre blocs–sommets de coupure. Pour un graphe
d'ordre 49, la somme vaut au plus 48. Si \(F_M(t)\) est le plafond
sur un budget \(t\) avec des blocs d'ordre au plus \(M\), on a \(F_M(0)=0\) et
\[
F_M(t)=\max\left(F_M(t-1),\max_{1\le i\le\min(t,M-1)}
                    (u(i+1)+F_M(t-i))\right).
\]
Le premier terme autorise le coût inutilisé. Le second consomme le coût
d'un bloc. On trouve \(F_{35}(48)=378<392\), donc un plus grand bloc
\(B\) a un ordre \(b\in[36,49]\). En réservant son coût, on obtient
\(e(B)\ge392-F_{49}(49-b)\).

| \(b\) | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| \(e(B)\ge\) | 323 | 325 | 326 | 337 | 347 | 356 | 364 | 371 | 377 | 382 | 386 | 389 | 391 | 392 |
| Circonférence \(\ge\) | 22 | 22 | 21 | 22 | 22 | 21 | 20 | 20 | 20 | 20 | 20 | 20 | 20 | 18 |

La dernière ligne découle du fait que le minimum d'arêtes dépasse
\(K(b,\ell)\) à la longueur \(\ell\) affichée. Si \(B\) est non biparti
et si son plus court cycle impair a longueur \(g\ge15\), ce cycle est
sans corde. Trois voisins d'un même sommet extérieur y découperaient
trois arcs. Si un seul est impair, les deux autres occupent au moins
quatre arêtes. Si les trois sont impairs, le plus court compte au
plus \(\lfloor g/3\rfloor\) arêtes. Dans les deux cas, un arc impair
d'au plus \(g-4\) arêtes donne, avec les deux attaches correspondantes,
un cycle impair plus court. Ainsi chaque sommet extérieur a au plus
deux attaches et \(e(B)\le 2b-g+f(b-g)\le 2b-15+f(b-15)\). Ce plafond
est strictement sous \(392-F_{49}(49-b)\) aux 14 ordres. Puisque
\(C_{13}\) est absent, la maille impaire appartient à \(\{3,5,7,9,11\}\).

## Raccord à la borne d'indépendance

Chaque composante de \(G-V(B)\) touche au plus un sommet de \(B\).
Deux attaches distinctes et un chemin qui les relie hors du bloc
donneraient une oreille et agrandiraient le sous-graphe 2-connexe.
En particulier, tout sommet extérieur a au plus une attache dans \(B\).

Un bloc biparti a ses deux côtés d'ordre au plus 20. Cela exclut les
ordres 41 à 49. À l'ordre 40, la coupe doit être \(20+20\). Un sommet
extérieur agrandit le côté auquel il ne s'attache pas en un stable de
taille 21. Ainsi les blocs d'ordre 40 à 49 sont non bipartis.

À l'ordre 39, le seul profil biparti est \(19+20\). Chaque sommet
extérieur doit toucher le côté de taille 20 pour éviter un stable de
taille 21. Il évite donc le côté de taille 19. Toute paire extérieure
non adjacente agrandirait ce côté en un stable de taille 21. Les dix
sommets extérieurs forment ainsi une clique qui s'attache en un seul
sommet à \(B\), d'où un bloc \(K_{11}\) et 55 arêtes hors de \(B\).

À l'ordre 37, un bloc non biparti a au plus \(D(37)=325\) arêtes et donc
exactement 325. Les autres blocs doivent totaliser 67 arêtes pour 12
unités. Sans bloc d'ordre 12, le plafond est 59. Un bloc d'ordre 12
coûte 11 unités. Les 67 arêtes imposent de saturer ce bloc et l'unité
restante. Les deux autres blocs sont \(K_{12}\) et \(K_2\).

À l'ordre 36, \(323>D(36)=307\), donc \(B\) est biparti. Le produit des
tailles et \(\alpha\le20\) ne permettent que \(17+19\) (aucune arête
manquante) ou \(18+18\) (au plus une arête manquante). Hors de \(B\),
les 13 unités doivent financer au moins 68 arêtes. Sans bloc d'ordre
12, le plafond est 63. Il reste au plus deux unités après ce bloc.
Pour atteindre au moins 68 arêtes, les autres blocs d'ordre au moins
deux ont pour profil \(12,3\) ou \(12,2,2\). Dans le dernier profil,
il faut \(K_{12}\) et deux ponts. Dans le premier, le bloc d'ordre 3
est un triangle et le bloc d'ordre 12 manque au plus une arête.
Si \(B\) est \(K_{17,19}\) ou \(K_{18,18}\) privé d'une arête, les 69
arêtes nécessaires imposent les deux cliques complètes.

## Portée des hypothèses monochromes

Il existe un graphe de 49 sommets avec exactement 392 arêtes et
\(\alpha=20\) qui évite \(C_{13}\). Prendre \(K_{18,18}\) privé d'une arête
et greffer \(K_{12}\) et \(K_3\) au même sommet, sans autres
identifications. L'ordre est \(36+11+2=49\) et le budget est
\(323+66+3=392\). Chaque stable prend au plus 18 sommets du bloc biparti
et au plus un par clique greffée. Les 20 s'atteignent avec le côté
opposé au sommet de greffe et un sommet de chacune des deux cliques.
Tout cycle appartient à un bloc. Le premier est biparti et les deux
autres sont trop petits pour \(C_{13}\).

Ce témoin réfute l'implication fondée sur les seules deux bornes dans
une couleur. Pour fermer le profil \(b=36\) de \(R_3(C_{13})\), il reste
à exploiter le coloriage du complément dans les deux autres couleurs.
Les ordres \(37\) à \(49\) restent aussi à traiter.
Le vérificateur joint rejoue les récurrences et les comparaisons
entières. La construction du témoin et les arguments de graphe sont
donnés ci-dessus.
