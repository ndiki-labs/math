# \(C_{13}\) · Retours courts couplés aux arêtes du reste

On reprend [les petites cliques et leur longue oreille](C13-PETITES-CLIQUES-ATTACHES-ET-COEUR.md).
Les ensembles \(Q,M,L\) et le seuil \(T=12-a\) ont le
même sens. Le nombre d’arêtes du reste, les extrémités de
retours et la capacité d’attache sont comptés ensemble.

## Extrémités de retours

Si \(e(M)=e\) et \(x\) sommets de \(M\) terminent un chemin
de \(q\) arêtes dans \(M\), les autres évitent \(P_{q+1}\).
On borne \(e\) par le plafond de Faudree–Schelp sur
\(|M|-x\), augmenté de \(x(|M|-x)+\binom x2\).
Pour \(q=1\), les \(e\) arêtes ont leurs deux extrémités
parmi les \(x\) sommets. Pour \(q=2,4\), on reprend aussi
les bornes de [retour intérieur ou alterné](C13-CLIQUE6-RETOURS-DANS-LE-RESTE.md)
qui dépendent de \(e(M,L)\). Chaque retour de \(q\) arêtes
déduit des positions possibles pour le sommet qui le termine.

Les composantes de \(M\) évitent en plus \(P_{T+1}\) et
ont nombre de clique au plus \(a\). Pour une composante
d’ordre \(j>T\), l’ajout d’un sommet universel forme un
graphe 2-connexe de circonférence au plus \(T+1\).
Kopylov appliqué à cet ordre \(j+1\), puis le retrait
des \(j\) arêtes ajoutées, donne un deuxième plafond
pour la composante. On le couple à Turán et au budget
de Faudree–Schelp pour la réunion des composantes.
[Kopylov](https://www.mathnet.ru/eng/dan40958)

Si \(L\) contient \(e_L\) arêtes, son \(d\)-cœur est non
vide dès que \(e_L>(d-1)|L|-\binom d2\). Si son ordre
est \(j\), on a \(e_L\le(d-1)(|L|-j)+F_a(j)\), où
\(F_a\) est le plafond du reste avec nombre de clique
au plus \(a\). Une coupe de plus de \(|M|(|L|-j_{\min})\)
arêtes impose une attache de \(M\) vers le cœur.
Depuis cette attache on fixe un préfixe de \(q-1\)
arêtes et l’on prolonge vers au moins \(d-q+2\) sommets
différents du cœur, pour \(q\in\{2,3,4\}\) et \(d\ge q-1\).
En outre, au moins \(\lceil e(M,L)/|M|\rceil\) sommets de
\(L\) terminent un retour d’une arête si \(M\ne\varnothing\).
Le contrôle prend le meilleur crédit propre à chaque
ensemble, puis conserve les crédits denses déjà acquis.

## Coupe presque complète quand \(T\) est impair

Écrivons \(T=2d-1\) et \(D=|M||L|-e(M,L)\). Au moins
\(|M|-D\) sommets de \(M\) sont complets vers \(L\).
Supposons qu’il y en ait au moins \(d+1\).
Si \(|L|\ge d-1\), une arête \(xy\) de \(M\) dont un
bout a un voisin dans \(L\) fournit un chemin interdit.
On prend cette arête et l’attache, puis on alterne à travers
\(d-1\) sommets de \(L\) et \(d-1\) sommets complets de \(M\),
en évitant \(x,y\). Le chemin a exactement \(2d-1\) arêtes
et ses deux bouts sont dans \(M\). Les arêtes de \(M\)
se concentrent donc sur ses sommets sans attache, au
nombre d’au plus \(\lfloor D/|L|\rfloor\).

Si \(|L|\ge d\), toute arête de \(L\) est également interdite.
On utilise ses deux bouts consécutivement et on alterne
ailleurs avec \(d\) sommets complets de \(M\). Le même
chemin de \(2d-1\) arêtes se referme par la clique.

Si \(T=2d\), \(d\) sommets de \(L\) et \(d+1\) sommets
complets de \(M\) donnent directement le chemin alterné
interdit. Avec \(d-1\) sommets de \(L\) et au moins \(d+2\)
sommets complets de \(M\), tout chemin de deux arêtes dans
\(M\) doit avoir ses deux bouts sans attache vers \(L\).
Sinon on prolonge le bout attaché en alternant \(d-1\)
sommets de chaque côté, hors des trois sommets initiaux.
On applique alors le plafond des chemins de deux arêtes
avec au plus \(\lfloor D/|L|\rfloor\) extrémités.

## Voisinages disjoints pour les fortes attaches

Sur une oreille de \(p=11\) ou \(12\) arêtes, chaque sommet
de \(Q\) à au moins cinq attaches sur l’oreille en a cinq
dans deux fenêtres, séparées par au moins \(p+3-T\) positions
entre les extrémités intérieures. Un chemin de deux
arêtes entre deux de ces sommets interdit une distance
de 9 entre leurs attaches, car cela ferme \(C_{13}\).
Il interdit aussi toutes les distances de 5 à \(p+4-T\),
car la substitution raccourcirait l’oreille. Pour
\(T=7,8,9\), deux fenêtres de cinq attaches satisfaisant
les conditions ont toujours une paire à une distance
interdite. Le contrôle vérifie uniquement ces intervalles.

Les voisinages dans \(Q\) des sommets à fortes attaches
sont donc disjoints. Si \(h\) sommets de \(L\) ont au
moins cinq attaches sur l’oreille, toutes les arêtes qui
les touchent sont au nombre d’au plus \(|Q|\). Ainsi
\(e(Q)\le F_a(|Q|-h)+|Q|\). Les autres sommets de \(L\)
contribuent chacun au plus cinq attaches vers l’oreille
et la clique réunies. Comme le crédit dépend de \(e(Q)\),
on l’applique dans le même budget que les autres retours.

## Ordres 42 et 43

Le [contrôle exact des budgets](verifier-c13-petites-cliques-retours-couples.py)
exclut les 25 profils encore ouverts pour \(K_3\), les
7 pour \(K_4\) et les 3 pour \(K_5\), tous au seuil de
364 arêtes. Les profils fixent une longueur d’oreille
et un effectif de sommets multiples. Les plafonds
examinent les tailles et les comptes de coupes, sans
énumérer les graphes qui les réalisent.

À l’ordre 43, les 29 profils du \(K_3\) et les 22 profils
du \(K_4\) sont exclus. Pour le \(K_5\), le contrôle
écarte sept profils. Les deux derniers comportent
une oreille de onze arêtes et 20 ou 21 sommets multiples
hors de la clique et de l’oreille.
