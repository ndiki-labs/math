# Audit des détours courts et des ordres couplés

Ce dossier complète les obligations de [r77](cuts.md).
La vérification combine les dérivations de graphe ci-dessous, les
contrôles indépendants sur les paramètres entiers et les interfaces Lean.
Les résultats de graphe sont des dérivations écrites. Les types et les
axiomes exacts des déclarations Lean figurent dans le reçu.

## Détours de trois arêtes

On conserve le chemin standard \(P\) et le détour
\(Q=(a_0,a_1,a_2,a_3)\) disjoints dans \(H_0\).
Le chemin \(P\) ne gagne ni une ni deux arêtes dans \(H_0\).
Un gain de cette taille dans \(Q\) sera cherché hors de \(P\).
Posons \(h=4d_0-n_0\), \(Z=V(H_0)\setminus(V(P)\cup V(Q))\).
Les deux peignes utilisés dans cette section sont les lemmes 4.3
et 4.6(c) de Brandt, Faudree et Goddard. Le peigne de deux chemins
disjoints est autorisé même quand le second est une nouvelle
permutation ou un chemin augmenté dans le complément de \(P\).
Les extrémités de \(P\) restent fixes. Si deux sommets du
complément partagent un voisin dans ce complément, leurs degrés
vers \(P\) totalisent au plus \(\lfloor(p+5)/2\rfloor\).
[Brandt–Faudree–Goddard](https://people.computing.clemson.edu/~goddard/papers/weakpanFinal.pdf#page=14)

Un voisin commun de deux positions consécutives s'insère.
Les seules paires d'attaches sont donc 02, 03, 13. Les paires 02
et 13 s'excluent par le retour \(0,z,2,1,z',3\), et un témoin
de 02 interdit la corde 13. Soient \(D\) le nombre de doubles
attaches, \(W_0\) les sommets sans attache, \(\mu\) les cordes
manquantes et \(\sigma=p+4-e(P,Q)\). Le degré des quatre
positions donne
\[
 D-|W_0|\ge h-11+2\mu+\sigma.
\]
Le rejeu des routes contrôle le cas de deux témoins \(z,z'\)
pour une même paire. Il suffit qu'un sommet de
\(Z\setminus\{z,z'\}\) voie deux sommets parmi
\(B=\{a_1,a_2,z,z'\}\). La table du détour à double attache
donne une marge respectivement \(h-9,h-9,h-10\) pour
02, 03 sans arête entre les témoins, 03 avec une arête.
Le dernier compte soustrait deux incidences et deux places.
Pour \(h\ge11\), la répétition est exclue dans les trois cas.

Sans répétition, \(D\le2\). Avec une corde manquante et
\(h=11\), il faut exactement les types 02 et 03 après
renversement, zéro place vide et \(\sigma=0\).
Avec \(\mu=0\), seul 03 est possible, puisque les deux
autres paires apparaissent consécutivement dans un ordre
hamiltonien de \(Q\) à bouts fixes. Dans ces deux cas, un
témoin de 03 évite les sommets attachés uniquement à 1 ou 2.
S'il rencontrait un sommet attaché uniquement à un bout,
ce dernier ne pourrait atteindre aucun autre sommet
simplement attaché. Les routes explicites le vérifient pour
chacune des quatre ancres. Il aurait au plus trois voisins
hors de \(P\), comme le témoin de 03 une fois ce cas éliminé.
Le domaine \(p\le2d_0-9\) impose au moins quatre voisins
hors de \(P\) à chacun. Pour \(h>11\), le cas où manque
une corde est exclu par le budget, et le cas complet est
encore plus contraint. Sans double attache, \(h>11\) est
impossible par le même budget. À \(h=11\), l'égalité rend
\(Q\) complet et remplit tous les décalages du peigne.
Le premier sommet de \(P\) voit tout \(Q\), puis son
successeur a tous ses voisins sur \(P\). Cela donne
\(p\ge d_0\). Les trois groupes d'ancres non vides
\(Z_1,Z_2,Z_0\cup Z_3\) exigent
\(|Z|\ge3(d_0-1)>4d_0-p-16\).
Cas sans double attache
· Cas avec double attache

À \(h=10\), le compte exclut les répétitions de 02 et
les couples non adjacents de 03. Les témoins de 03 forment donc
une clique d'au plus deux sommets. Si elle en a deux, ils
évitent les attaches simples et leurs degrés vers \(P\)
totalisent au plus \(2+\sigma\), en les ajoutant aux deux
bouts de \(Q\). Comme \(D\le3\) et qu'une occurrence de
02 impose une corde manquante, \(|W_0|+\sigma\le3\).
Leurs degrés totaux sont au plus 14. S'il y en a un seul,
le contrôle des attaches simples donne les bornes 7 pour un
voisin simplement attaché et 6 pour le témoin de 03. Le seuil
\(d_0\ge9\) suffit. Le dernier témoin éventuel de 02
interdit 13, force \(\sigma=|W_0|=0\), et a degré au
plus trois.

À \(h=9\), une paire répétée aurait au plus une incidence
vers chaque sommet de \(Z\) par ses témoins. Un chemin de
deux arêtes entre deux témoins suffirait pour allonger \(Q\).
Le degré moyen vers \(P\) est au plus \((p+5)/4\), donc une
classe de taille \(v\ge2\) impose
\[
 v(d_0-2-(p+5)/4)\le |Z|=4d_0-p-14 .
\]
Le coefficient est positif et quatre fois cette quantité
dépasse \(|Z|\) d'une unité. Ainsi \(v\le3\) et \(D\le6\).
Le budget donne \(\sigma+|W_0|\le8\). Un témoin de 02
évite tout autre sommet attaché dans \(Z\), d'où degré
au plus 11. Après élimination de 02 et de 13, on a
\(D\le3\) et \(\sigma+|W_0|\le5\). Un témoin de 03
évite les ancres intérieures. S'il touchait une ancre
simple de bout, celle-ci éviterait toutes les autres
ancres simples et aurait degré au plus
\(1+3+|W_0|+(1+\sigma)\le10\). Le témoin de 03
lui-même a alors degré au plus
\(2+1+|W_0|+(1+\sigma)\le9\).
Les deux calculs utilisent le peigne avec l'ancre supplémentaire
au bout de \(Q\) et le seuil \(d_0\ge13\).

Pour les deux valeurs de \(h\) sans double attache, le
budget exige au moins \(p+3\) incidences pour \(h=10\) et
\(p+2\) pour \(h=9\), quand \(Q\) est complet.
Deux positions multiples sont à distance au moins quatre.
Entre \(r\) telles positions, les \(3(r-1)\) positions
vides compensent les \(2r\) incidences supplémentaires
si aucun sommet n'a quatre attaches. Pour \(h=9,r=2\),
si l'écart est quatre, une quatrième position est vide
au-delà du couple puisque \(p\ge5\). Pour \(r=1\), une
position multiple impose trois vides. On trouve donc une
position complète. Le diamant éventuel à \(h=9\) a
\(\sigma=0\), et la saturation de l'extrémité du peigne
donne directement une position complète. Un voisin de cette
position sur \(P\) a au plus \(|W_0|\le2\) voisins hors
de \(P\), d'où \(p\ge d_0-2\).
Chacune des quatre positions de \(Q\) a au plus
\(1+\lceil(p-3)/2\rceil\le d_0-4\) voisins sur \(P\).
Les quatre classes sont donc non vides. Trois groupes
anticomplets demandent au moins \(3(d_0-3)\) sommets
dans \(Z\), qui en compte au plus \(3d_0-12\).
Excédent neuf
· Excédent dix

## Détours de quatre à six arêtes et budget des arrivées

Pour chaque témoin, on inscrit ses paires successives
d'attaches. Un témoin à \(r\ge1\) attaches produit
\(r-1\) paires. Un témoin sans attache ne produit aucune
paire. La somme majore \(e(Q,Z)-|Z|\). Pour deux paires
\((i,j),(a,b)\) avec \(i<a\le j<b\) et
\((a-i)+(b-j)\in\{2,3\}\), au moins un des deux écarts
vaut un. Les témoins sont distincts, car un témoin commun
verrait deux positions consécutives. L'arc inversé
\(a_i,z,a_j,a_{j-1},\dots,a_a,z',a_b\) se recolle en
chemin simple et gagne \(4-(a-i)-(b-j)\) arêtes. Une
paire active interdit aussi ses cordes décalées, chacune
de ces cordes étant imputable à au plus deux paires.
Les contrôles calculent donc une majoration sur les
seules positions et leurs poids.

Dans une paire à écart \(t\), posons \(U\) ses témoins,
\(W=Z\setminus U\), \(b=\lfloor t/2\rfloor\).
Le chemin interdit à \(t\) sommets dans \(U\) donne
\(2e(U)\le(t-2)|U|\). La coupe n'a aucun chemin alterné à
\(2b\) arêtes aux deux bouts dans \(U\). On en retire
successivement les sommets de degré au plus \(b-1\) dans
\(U\), ou \(b\) dans \(W\). En l'absence d'un sommet
retirable, la construction gloutonne donne le chemin.
En s'arrêtant à \(|U|=b\) ou \(|W|=b-1\) et en
complétant par le produit de la coupe résiduelle, on
obtient \(e(U,W)\le b|Z|-|U|-b(b-1)\).
On garde séparément les petits supports \(|U|<\max(2,b)\).
Pour l'écart quatre, un sommet de \(W\) avec un voisin
non isolé dans \(U\) ne peut avoir une seconde attache
que dans un \(K_2\) composante de \(U\). La partition
des isolés donne le budget commun
\(2e(U)+e(U,W)\le2|Z|-2\). Si la coupe entière vers
\(W\) a au plus une attache par sommet, les deux unités
viennent de \(|W|\ge2\). Cette dernière condition suit
du degré moyen vers \(Z\) strictement supérieur à trois,
du plafond de trois attaches vers \(Q\) et du
peigne vers \(P\). L'ajout d'un témoin à un bout de
\(Q\) borne sa contribution vers \(P\) par
\(1+\sigma\). Pour la paire des deux bouts, deux témoins
distincts se placent à des bouts différents et leur somme
vers \(P\) est au plus \(2+\sigma\).
Budget à écart quatre
· Peigne avec déficit
· [Erdős–Gallai, théorème 2.6](https://users.renyi.hu/~p_erdos/1959-10.pdf)

Le second terme du budget du bloc terminal emploie
\(t_0=d_0-\lceil(p+6)/4\rceil\). Deux sommets de
degré extérieur au plus \(t_0\) ne partagent aucun
voisin extérieur, par leur degré cumulé vers \(P\).
Le bloc terminal des autres sommets perd au plus un
voisin par sommet. Hors de son articulation, un chemin
sur au moins \(t_0\) sommets donne le premier plafond
par le peigne. Si une arrivée manque, le sous-graphe
privé de l'articulation est hamiltonien-connexe à l'ordre
au plus \(2t_0-3\), par fermeture. Un sommet de petit degré
avec deux voisins dans le bloc donne une arrivée par Fan,
en partant de celui de ses voisins qui diffère de l'autre
bout. Sinon les voisins supplémentaires des sommets du
bloc sont tous distincts. La borne de déficit force un ou
deux de ces voisins aux bouts d'un chemin hamiltonien,
ce qui donne le peigne renforcé. Menger s'applique après
retrait du troisième sommet du triangle et donne au moins
une arrivée de plus que le nombre de départs sans écart
admissible. Le gain reste d'une ou deux arêtes sauf lorsque
le détour initial suffit déjà. Dans ce dernier cas, l'écart
minimal imposé par le vérificateur maintient le nouveau
bicycle à longueur au plus \(2k+1\).
Bloc terminal

## Le budget simplifié aux excédents 16 et 17

Pour \(p\ge12\), \(d_0\ge14\) et \(h\ge16\), les
quatre premières positions choisies par le peigne de seuil
31 fournissent deux témoins d'une même paire 02, 03 ou 13,
ou un gain direct. On garde l'analyse d'extraction des
cordes du seuil 31. À \(q=4\) et \(q=5\), si le
surplus des quatre positions est au plus trois, les ordres
de la table réutilisent les cordes présentes ou donnent une
seconde paire. À \(q=6\), manquer toutes les routes de 02
coûte quatre incidences de corde. Manquer les routes de 03
et 13 ensemble en coûte cinq. Avec un déficit au plus deux,
on prend les cinq premières positions, dont le surplus
est au moins \(d_0+h-29>0\). Les trois nouvelles paires
vers la position 4 se traitent par les chemins de la table.
Extraction des deux témoins

Une fois les témoins choisis, la seconde étape s'allège.
Si \(B\) envoie strictement plus de \(|Z|\) incidences
vers \(Z\), il en envoie strictement plus de \(|Z|-2\)
vers \(Z\setminus\{z,z'\}\), car le retrait perd
au plus deux incidences. Pour 02 et 13, ce sont les deux
attaches au seul sommet de \(\{a_1,a_2\}\) concerné.
Pour 03, c'est l'éventuelle arête entre les témoins.
Une paire de \(B\) partage donc un nouveau voisin et
les routes du registre s'appliquent.

Pour \(q=3,4,5\), le surplus est déjà strict. Pour
\(q=6\), la paire 13 donne un surplus d'au moins un,
avec au plus 18 incidences vers \(Q\) et \(p+5\) vers \(P\).
Pour 03, le surplus est au moins zéro, et devient strict
s'il manque une incidence vers \(Q\) à \(a_1\) ou \(a_2\).
Sinon \(0,z,3,2,1,4,5,6\) convient. Pour 02, en notant
\(D_B=20-\sum_{b\in B}d_Q(b)\), le surplus est au moins
\(D_B-1\). Si \(D_B\le1\), la corde 13 est la seule
incidence manquante possible. Les cordes 14 et 15 sont
alors présentes, et \(0,z,2,3,4,1,5,6\) convient.
Les deux derniers chemins et la conservation de la marge
par retrait sont vérifiés en Lean.

## Raccord des ordres couplés

Pour \(291\le m\le700\), on part de la rampe à pas
variable. Les conditions des chemins prescrits survivent
à la suppression des extrémités, en particulier
\(4(\delta-3)>s\) et \(2(\delta-2)\ge b'+2\).
Avec \(K=\lfloor4\sqrt2\,m/3\rfloor\), le budget
de couches force l'ordre agrandi à atteindre
\(4m+K+1\). En deçà, le plafond à zéro sommet multiple
est sous le seuil de la couleur la plus dense, et sa
variation d'une marche à la suivante est au plus
\(4m-5\). Le pas minimum \(t+Q(t)\) est donc
monotone. Après ce seuil, on croît par au moins deux
jusqu'au premier arrêt à au plus un sommet multiple,
ou jusqu'au pontage aux grandes tailles. Le contrôle
reproduit ce calcul de croissance et vérifie
\(6+2j\le2m-4\) au nombre maximal \(j\) de couches.
Chemins et rotation
· Budget de couches

Le budget du petit côté à \(23m/10\) est valable
sur cette plage. Ses deux majorants
\(10{,}5172m^2+7{,}6m-3\) et
\(10{,}645m^2+4{,}15m+10\) sont strictement sous
le seuil dès 291. Une fois le noyau local exclu,
on peut utiliser \(3m+1\) comme borne supérieure
conservatrice des côtés. Le pontage orienté ou
le noyau direct de r77 donne \(p\ge2m\) pour
l'extérieur. Le nettoyage enlève au plus une ancre.
En effet, deux ancres bleues distinctes touchées par
le cœur auraient deux témoins distincts, chacun simple.
Les témoins se joignent dans le cœur par deux ou trois
arêtes car deux fois son degré minimal dépasse \(p+2\).
La longueur bleue de \(2m-3\) entre côtés ou
\(2m-4\) sur un même côté complète le cycle interdit.

Après ce nettoyage, posons \(N_*=8m-p\).
Pour des côtés réels \(a\le b\), on a
\(a+b\ge N_*\) et \(a\ge5m-p-1\). Si le premier
couple conservateur suffit, il est dominé par \((a,b)\).
Sinon \(i=\min(a,\lfloor N_*/2\rfloor)\) appartient
à la plage du contrôle et \((i,N_*-i)\) est dominé
coordonnée par coordonnée. La projection est vérifiée
dans Lean. Elle fournit des supports minimaux et
laisse \(N\ge N_*\) dans les estimations de codegré.
Le calcul n'interchange jamais une réserve retenue
pour un ordre avec le cœur d'un autre ordre.

Le cœur bleu de degré \(2g-2\) suit du plafond de
dégénérescence \(r|Z|-\binom{r+1}2\) pour
\(r=2g-3\). Avec un sommet multiple, on compte
ses arêtes vers les deux côtés et vers les autres
témoins séparément. Sans sommet multiple, le gain
maximal de \(r\) dans le plafond de dégénérescence
est couvert par la perte dans le reste du budget.
Le code contrôle les deux plafonds. Le recrutement
de r71 exclut \(m+5\) témoins au seuil bas. Il reste
donc \(2g-m-5\) pivots disponibles parmi les \(g\)
meilleurs après choix de la couleur majoritaire.
Les deux graphes de recrutement conservent pour
le même \(p\) leurs inégalités de stabilité et de
codegré, les réserves des deux grands blocs et la
borne avec retraits cumulés du petit bloc.
Recrutement r71

La stabilité \(a_0\) du graphe fort donne au plus
\(a_0\) chemins disjoints couvrant les témoins non
pivots. Dans une couverture minimale, deux bouts
de chemins distincts ne peuvent se rejoindre par
une arête forte, car les chemins fusionneraient.
Avec \(a_0+6\) pivots on crée un bloc de sept
consécutifs, et on réserve au plus \(2a_0+6\)
ancres initiales. Parmi les positions 2, 4, 6 de
ce bloc, au moins une échappe aux deux paires
consécutives interdites par la rotation. Les nouvelles
transitions demandent deux listes à deux choix et
une à trois choix. Avec tout l'autre côté disponible,
une liste qui y échoue possède dans le côté courant
au moins \(\lfloor\rho m\rfloor-r\) ou
\(\lfloor2\rho m\rfloor-r-1\) marques après
réservation de \(r\) ancres initiales. Le contrôle
compte les échecs en choisissant les sommets laissés
libres. C'est le compte hypergéométrique complémentaire
de celui qui choisit les ancres réservées. Ajouter des
sommets non marqués à taille libre fixe ne peut
qu'améliorer ce compte. Une réserve existe pour
chacun des deux côtés.
Rotation et demandes

On applique FLPS sur les sommets libres réellement
disponibles. Un chemin d'ordre \(q\) avec
\(D<q\le2D\) donne \(q-D\) paires de bouts
disjointes à écart \(D\). Chaque fenêtre échouée
impose donc un sommet distinct dans la classe
de défaut. Pour \(w\) témoins et \(w-1\)
singletons, le retrait local vaut
\(\max(0,w-1-u_{\rm autre})\). Le retour rouge
pondéré prend ses quatre ancres de \(B\) dans l'autre
côté, où elles appartiennent aussi à \(U\). Pour
\(w\ge6\), on alloue d'abord deux intervalles
terminaux, puis \(w-6\) intervalles ordinaires,
deux transitions vers \(B\) et deux transitions
internes à \(B\). Les capacités cumulées
\(g-6,g-4,g-2\) suffisent pour \(w\le g-2\).
Le cycle obtenu a \((2m+1-2w)+2w\) arêtes.
Les plans des retours sont consommés avec les
mêmes capacités aux deux étapes des fenêtres.
[FLPS, formule chemin–cycle](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=26)
· Allocation des quatre ancres

Enfin, si les deux amorces impaires existent, on
déduit les forêts des coupes bicolores entre les
classes compatibles. Quand chaque part a au moins
\(4h+1\) sommets, la couleur majoritaire dépasse
\(h\) fois l'ordre total en arêtes. Le retrait de
degré au plus \(h\) fournit un sous-graphe de
degré minimal \(h+1\), puis un chemin alterné de
\(2h\) arêtes. Il retire au plus \(h+1\) sommets
par part. En comptant jusqu'à huit sommets pour
les amorces, cela justifie le nombre de chemins
dans le contrôle. Une couleur possède au moins la
moitié arrondie des chemins extraits sur les deux
côtés. Les tronquer par pas pairs donne exactement
le nombre d'arêtes internes demandé. Le nombre
de composants et la réserve d'au moins \(m+1\)
ancres permettent les singletons puis Hall.

Si une amorce manque, les ancres compatibles
forment une clique opposée \(A\), et les sommets
avec deux attaches dans la couleur manquante vers
\(A\) forment une seconde clique opposée. Une
arête entre deux de ces derniers donnerait
l'amorce à trois arêtes avec deux bouts distincts
dans \(A\). Les autres sommets manquent chacun
au plus une attache opposée vers \(A\). On
alterne entre eux et \(A\) en gardant deux bouts
hors de \(A\), ou on prend le chemin dans la
seconde clique. Les bornes \(2|A|\ge d+13\)
et \(|S|,|T|\ge\lceil9m/5\rceil+d+11\)
fournissent les longueurs \(d+4,d+8\) et les deux
bouts du retour. Les ancres de réserve sont alors
toutes dans l'autre côté.
[Forêts et cas sans amorce](uniform-odd.md#fermer-les-forêts-et-les-cas-sans-amorce)

Pour \(701\le m\le1322\), les mêmes débits se
branchent sur les seuils fixes 701 et 798 et sur
leur plancher provenant des couches. Le calcul
vérifie les 622 indices. Pour \(1323\le m\le1498\),
le décompte porte sur cinq candidats à la rotation,
avec trois choix par nouvelle transition, et le
budget de couches analytique garde la marge voulue.
À partir de 1499, on utilise le raccord uniforme
qualifié en r70 et r71. La couverture assemble
les intervalles contigus de ces deux audits et de
tous les paquets antérieurs.
Raccord 1323
· Audit uniforme r70
