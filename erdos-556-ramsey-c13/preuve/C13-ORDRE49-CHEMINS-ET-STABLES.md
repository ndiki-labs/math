# Coupler les chemins du reste et les stables à l’ordre 49

La couleur dense porterait au moins 392 arêtes dans un bloc couvrant
d’ordre 49 et de maille impaire cinq. On retire successivement des
plus courts cycles impairs jusqu’à obtenir un reste biparti, comme
à [l’ordre 48](C13-ORDRE48-SUITES.md). Chaque part du reste compte
au plus 20 sommets. Chaque témoin extérieur à un cycle retiré avait
au plus deux attaches vers ce cycle au moment de son retrait.
On reprend le budget des coupes, les fenêtres et les chemins pairs
de huit arêtes de l’ordre 48. Les lignes sont des effectifs
\((\text{longueurs retirées},a,b,D)\), où \(a,b\) sont les tailles
du reste et \(D\) le nombre d’arêtes manquantes.

## Chemins depuis les deux parts du reste

Écrivons \(a,b\) pour les tailles des parts dans un ordre choisi.
On appelle auxiliaires les sommets qui manquent au plus \(f\)
voisins dans la première et au plus \(g\) dans la seconde. On
suppose \(b-2f\ge6\) et \(a-2g\ge5\). Le nombre de sommets
auxiliaires est au moins \(h=a-\lfloor D/(f+1)\rfloor\) dans
la première part et au moins \(b-\lfloor D/(g+1)\rfloor\) dans
la seconde. On requiert six auxiliaires dans chaque part. Dans
la première, un sommet est bon si son degré est au moins \(f+3\).
Dans la seconde, le seuil est \(\max(a-h+2,g+2)\).

Deux bons sommets de même part admettent tous les chemins pairs
de quatre à dix arêtes. Pour un chemin de longueur \(2r\), on
place \(r-1\le4\) auxiliaires distincts entre les extrémités.
Les intervalles d’extrémité ont au moins deux voisins communs et
les autres en ont au moins cinq. On attribue les voisins distincts
aux deux premiers intervalles, puis aux autres.

Pour deux bons sommets \(x,y\) de parts opposées, \(y\) a au moins
deux voisins auxiliaires dans la première part. On en choisit un,
\(z\ne x\). Dans le graphe privé de \(y\), on relie \(x\) à \(z\)
par des chemins pairs de deux à dix arêtes. Les intersections aux
extrémités comptent au moins deux choix après exclusion de \(y\),
et les autres au moins cinq. Pour deux arêtes, il suffit d’un
voisin commun distinct de \(y\). L’arête \(zy\) donne toutes les
longueurs impaires de trois à onze.

## Un budget commun d’attaches et de défauts

On applique cette amélioration aux suites dont tous les cycles
retirés ont ordre au plus neuf. Deux bons sommets de la même part
ne peuvent avoir des ancres distinctes vers un cycle retiré. L’arc
impair entre ces ancres, les deux attaches et un chemin pair de
quatre à dix arêtes fermeraient un \(C_{13}\). Les bons sommets
qui s’attachent y utilisent donc une ancre commune s’ils sont au
moins deux. Avec un seul sommet attaché, il peut avoir deux ancres.
Deux bons sommets de parts opposées ne peuvent s’attacher au
même cycle, puisque l’arc pair, éventuellement vide, et un chemin
impair de trois à onze arêtes ferment le cycle interdit.

Pour chaque part, les bons sommets laissent donc au moins \(g_0-2\)
sommets libres dans chaque cycle retiré d’ordre \(g_0\). Sur l’union
de ces sommets libres, un graphe sans triangle à 3, 6 ou 9 sommets
a un stable de taille au moins 2, 3 ou 4. Le cas de taille 3 suit
de l’absence de triangle. À taille 6 un sommet de degré au moins
trois fournit un stable par son voisinage. Sinon les composantes
sont des chemins et des cycles de longueur au moins quatre pour
les cycles. Chaque composante admet un stable d’au moins deux
cinquièmes de son ordre, d’où un stable d’au moins trois sommets.
À taille 9, un degré au moins quatre suffit. Sinon le graphe a
un sommet de degré au plus deux par parité de la somme des degrés.
Après retrait de son voisinage fermé il reste six sommets et le
cas précédent s’applique. On ajoute ces petits stables au bon
côté pour exclure les profils qui dépassent la borne 20.

Enfin, si les deux nombres de mauvais sommets valent \(u,v\) et
leurs seuils de défauts \(d_a,d_b\), leurs défauts coûtent au moins
\(u d_a+v d_b-uv\). Les mauvais sommets envoient au plus
\(2(u+v)\) attaches vers chaque cycle. Si les tailles bonnes
valent \(L_a,L_b\), les bons y envoient au plus le maximum des
deux plafonds \(\min(2 L_i,\max(2,L_i))\), puisqu’un seul côté
peut s’attacher.

## Un auxiliaire moins déficitaire

Pour la part de taille \(a\) face à \(b\), on peut aussi prendre
cinq auxiliaires qui manquent au plus \(f\) voisins et seulement
demander \(b-2f\ge3\). Si \(b-2f=3\), on demande en plus que
trois auxiliaires manquent au plus \(f-1\) voisins. Au moins un
d’entre eux reste disponible après avoir écarté les deux
extrémités. On le place au milieu des trois auxiliaires du chemin
de huit arêtes. Les intervalles internes ont alors au moins
quatre voisins communs au lieu de trois. Pour deux extrémités
de degré au moins \(f+2\), les deux intervalles d’extrémité
gardent chacun deux choix. On obtient les chemins pairs de
quatre à huit arêtes en prenant le nombre d’auxiliaires nécessaire.

Si deux de ces extrémités sont doubles vers un cycle retiré de
taille au plus neuf, on choisit deux ancres distinctes et non
consécutives. En effet, au plus un sommet du cycle appartient
aux voisinages fermés des deux ancres du premier sommet. L’arc
impair choisi mesure entre trois et sept arêtes. Le chemin pair
associé et les deux attaches ferment un \(C_{13}\). On gagne
donc une attache par bon sommet sauf un, séparément dans chaque part.

Le [contrôle entier](verifier-c13-ordre49-chemins.py) part de 885
lignes permises par les plafonds repris de l’ordre 48. Le budget
commun en laisse 666, puis l’auxiliaire moins déficitaire en laisse
591. Les 294 exclusions se répartissent en 114 par indépendance
et 180 par arêtes, au plafond de 391 pour ces dernières. L’unique
ligne résiduelle de la suite à trois pentagones et un heptagone
est exclue. L’ordre 49 de maille cinq reste ouvert.
