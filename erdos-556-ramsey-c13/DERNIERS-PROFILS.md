# Les deux derniers profils à l'ordre 49

Dans le bloc d'ordre 49, la clique maximale est un triangle et la plus courte oreille longue a onze arêtes hors de la clique. Est marqué un sommet du reste qui voit au moins deux sommets du triangle. Les [exclusions précédentes](certificat-exact.json) ne laissent que les nombres de marques 0 et 1. Dans chaque cas il faut exclure 392 arêtes.

## Une marque

On reprend les deux parts \(A,B\) de la coupe bipartie du reste, de tailles \(a,b\le20\), et le budget \(D=ab-e_{\min}\) pour les arêtes manquantes. Dans \(A\), si \(a\ge6\), on peut choisir six auxiliaires ayant chacun au plus \(u_A=\lfloor D/(a-5)\rfloor\) défauts. En effet, il y a au plus \(\lfloor D/(u_A+1)\rfloor\le a-6\) sommets au-dessus de ce seuil.

Pour des extrémités conservées ayant au plus \(d_A\) défauts, deux extrémités dans \(A\) ont au moins \(b-\min(2d_A,D)\) voisins communs. Pour construire un chemin pair de longueur quatre à dix, une paire consécutive formée d'une extrémité et d'un auxiliaire perd au plus \(\min(d_A+u_A,D)\) voisins. Cinq choix de voisins communs suffisent pour choisir les sommets intermédiaires distinctement. Le critère impair réserve le bout dans \(B\), deux auxiliaires voisins de ce bout et six choix pour chaque voisin commun. La construction peut aussi partir de \(B\).

Deux sommets conservés ne peuvent toucher des ancres distinctes du triangle. Sur un même côté, le retour de dix arêtes, les deux attaches et l'arête du triangle donnent \(C_{13}\). Sur des côtés opposés, on utilise neuf arêtes et le détour de deux arêtes dans le triangle. Si la marque est conservée, son support empêche toute attache au triangle des autres sommets conservés. Sinon, toutes les attaches à la clique utilisent au plus une même ancre.

Le calcul des supports élimine chaque type sans partenaire compatible sur l'une des deux parts. Dans le surgraphe qui retient toutes les cordes possibles, un stable parmi les sommets que la part nettoyée ne touche jamais s'ajoute à cette part. Le filtre \(\alpha\le20\) et le budget couplé des attaches donnent 391 au plus. [Preuve source](preuve/C13-ORDRE49-ANCRE-COMMUNE.md) · [Calcul](preuve/verifier-c13-ordre49-ancre-commune.py)

## Aucune marque

Une corde est impossible si ses extrémités sont déjà liées par un chemin simple de douze arêtes dans le motif. Deux cordes sont incompatibles si l'ajout de l'une rend l'autre impossible par ce test. Chaque groupe de cordes incompatibles deux à deux fournit au plus une arête. Après chaque contact fixé, le calcul raffine les deux partitions gloutonnes en groupes d'incompatibilité et les couple au budget du reste.

Le retournement de l'oreille conserve les budgets et permet d'ordonner les débords. Le calcul traite le motif sans corde fixée et tous les débords admissibles pour la corde extrême fixée. Par exemple, avec les attaches \(\{0\}\) et \(\{1,2\}\) et la corde fixée entre les positions \(0\) et \(4\), les 32 autres cordes se répartissent en 16 groupes incompatibles. Le plafond \(17+18+357=392\) devient \(17+17+357=391\). Le plafond maximal du profil entier est aussi 391. [Preuve source](preuve/C13-ORDRE49-CORDES-PAR-GROUPES.md) · [Calcul](preuve/verifier-c13-ordre49-cordes-par-groupes.py)
