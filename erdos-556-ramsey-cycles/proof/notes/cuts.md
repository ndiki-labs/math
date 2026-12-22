# Simplicité des raccords, réserves et budgets de recouvrement

## Le dernier raccord de \(C_{56}\)

Noter \(Q=(a_0,\ldots,a_q)\) le détour simple et \(Z\) les
sommets hors de ses positions et du chemin standard \(P\).
Les ancres du raccord sont des positions de \(Q\) à distance
deux ou trois. Les témoins \(u,v\in Z\) sont distincts.
S'ils ont un voisin commun \(w\in Z\), l'absence de boucle donne
\(w\ne u,v\), même si \(w\) appartient au groupe de témoins.
Le retour \(a_i,u,w,v,a_j\) a donc quatre arêtes, avec trois
sommets réellement nouveaux par rapport à \(Q\). Il remplace
l'intérieur ouvert du segment \(a_i,\ldots,a_j\).
Les deux extrémités apparaissent une seule fois, dans les
parties conservées de \(Q\). Le gain est \(4-(j-i)\),
soit une ou deux arêtes.

Dans le cas d'égalité du compte des incidences de r76,
chaque témoin a un voisin distinct parmi les témoins.
Sur un écart de deux, le retour \(a_i,u,v,a_{i+2}\)
remplace directement l'unique position intérieure par
deux sommets hors de \(Q\), d'où un gain d'une arête.
Sur un écart de trois, les supports maximaux ont une
phase commune lorsque \(q\) est impair, et une paire de
parité opposée est impossible lorsque \(q\) est pair.
Dans le premier cas, les deux supports fondamentaux
posent le changement de phase au même indice. Comme
\(q\ge7\), l'un des deux morceaux de ce support a
deux positions à distance deux. Ces deux nouvelles ancres
sont distinctes et le même retour à trois arêtes convient.

Lean vérifie les deux opérations de remplacement dans
un chemin arbitraire et le gain exact. Les hypothèses
de disjonction correspondent précisément à l'appartenance
à \(Z\). Le rejeu conserve \(8103<8104\) et le diagnostic
qui retire le traitement de l'égalité redonne \(8106\).
Preuve des supports maximaux
· Raccord typé

## Raccourcissement initial aux excédents de 9 à 17

Soit \(Q\) un plus court détour non inférieur à trois
arêtes entre deux arrivées \(x,y\) dans \(R=H_0-V(P)\).
Supposons \(q\ge9\). Quatre voisins communs \(u_i\) de
\(x,y\) auraient des voisinages fermés, privés de
\(x,y\), deux à deux disjoints. Une intersection entre
deux centres donne un détour de trois arêtes. Une
intersection en un autre sommet donne quatre arêtes.
La somme des degrés des quatre centres vers \(P\)
est strictement inférieure à \(p+6\) par le lemme
4.6(c) de Brandt–Faudree–Goddard, car ils partagent
une arrivée dans \(R\). Les quatre voisinages fermés
privés des arrivées contiennent ensemble strictement
plus de \(4d_0-p-10=n_0-p+h-10\) sommets. La capacité
est \(n_0-p-3\). Cela écarte les quatre voisins communs
dès \(h\ge9\).

Pour \(q\ge10\), les quatre positions \(0,3,6,9\)
ne partagent aucune attache hors de \(Q\) en raison
du choix de \(Q\). Une attache commune raccourcirait
le détour en gardant au moins trois arêtes. Les
cordes possibles de \(Q\) se limitent aux écarts
\(q-1\) et \(q\), car toute autre corde raccourcit
le chemin en gardant au moins trois arêtes.
Les incidences de ces quatre positions vers \(Q\)
sont donc au plus dix. Le peigne en borne au plus
\(p+10\) vers \(P\). Le surplus hors des deux
chemins est au moins \(h+q-18>0\). Ainsi \(q\le9\).

Pour \(q=9\), les deux cordes d'écart huit, si
présentes, fournissent chacune un voisin commun
des bouts déjà sur \(Q\), aux positions \(1,8\).
Noter \(c\) leur nombre, \(b\le1\) la corde entre
les bouts, et \(u\) le nombre de voisins communs
hors de \(Q\). On a \(c+u\le3\).
Les incidences vers \(Q\) de \(0,3,6,9\)
valent au plus \(6+c+2b\). Seuls les bouts
de \(Q\) peuvent avoir un voisin commun
hors de \(Q\), d'où le plafond \(|Z|+u\)
pour les incidences restantes. Le compte
impose \(h\le5+c+2b+u\le10\). Ainsi \(q\le8\)
pour \(h\ge11\). La preuve conserve le partage
entre incidences internes et externes.
Contrôle historique
· [Lemmes 4.3 et 4.6(c)](https://people.computing.clemson.edu/~goddard/papers/weakpanFinal.pdf#page=14)

Sur les détours déjà courts, le peigne et la
disjonction des supports donnent le budget
\((q-3)d_0+h+1-q(q+1)\).
Deux paires d'un même écart \(t\ge2\) décalées
d'une position ne peuvent être simultanément
supportées. Leurs témoins sont distincts,
car un témoin commun toucherait deux positions
consécutives. On suit le premier témoin,
l'arc intérieur en sens inverse, puis le second
témoin. Les positions \(i<i+1<i+t<i+t+1\)
sont distinctes et les deux témoins sont hors
de \(Q\). Le gain est de deux arêtes.
Pour un support d'écart \(t\) avec au moins
deux témoins, on soustrait les degrés vers \(P\),
vers \(Q\) et dans le support. L'absence d'un
chemin à \(t\) sommets dans ce support donne
\(2e(U)\le (t-2)|U|\) par Erdős–Gallai. Une
coupe \(U,Z\setminus U\) de plus de
\(\lfloor t/2\rfloor|Z|\) arêtes donne un chemin
alterné de \(2\lfloor t/2\rfloor+2\) sommets.
Après retrait du bout hors de \(U\), ses deux
bouts peuvent s'attacher aux ancres distinctes.
La garde pondérée et ses interfaces justifient le
calcul d'écart de base. L'audit garde les branches
courtes spécialisées aux seuils bas et les variantes
restantes aux seuils 16 et 17.
Budget pondéré
· [Erdős–Gallai](https://users.renyi.hu/~p_erdos/1959-10.pdf)

## Les douze témoins du pontage de \(C_{25}\)

Après les choix de domaine de r57, on a \(h=12\)
témoins, \(m+r=19\) ancres dont douze d'une clique,
et au plus trois défauts bleus par témoin. Les
treize ancres retenues doivent avoir au moins cinq
témoins communs sur chaque intervalle. Deux
ancres à quatre défauts peuvent manquer huit
témoins distincts. Ce phénomène peut se répéter sur
une chaîne de cinq intervalles. Quatre témoins
manquent les positions \(0,2,4\), quatre manquent
\(1,3,5\), et quatre ne manquent aucune position.
Chaque ancre manque au plus quatre témoins, mais
la famille de cinq intervalles n'en voit que quatre.

Si au plus six colonnes en manquent au moins cinq,
il y a au moins treize ancres à au plus quatre
défauts. Le budget total de 36 implique aussi au
moins dix colonnes à au plus trois défauts.
On retient treize ancres incluant au moins dix
de ces colonnes. Parmi les treize ancres, au moins
six sont de la clique, donc deux peuvent servir
de bouts. L'ordre peut séparer les au plus trois
colonnes à quatre défauts par les colonnes légères,
même si les deux bouts sont parmi ces trois
colonnes. Chaque paire consécutive a désormais
au plus sept défauts au total et au moins cinq
témoins communs.

Si sept colonnes manquent au moins cinq témoins,
les douze autres n'ont au plus qu'un défaut en
tout. Une des sept premières manque au plus six
témoins. On la garde avec les douze autres.
Chaque intervalle a encore au moins cinq témoins
communs. La vérification de Hall pour six
intervalles utilise dans les deux cas la même
couverture. Les intervalles sont des chaînes
disjointes. Une couverture de trois ancres
pour six arêtes exige que toutes les longueurs
de chaînes soient paires. Sur chaque chaîne
de longueur \(2a\), les \(a\) arêtes
\((0,1),(2,3),\ldots,(2a-2,2a-1)\) demandent
une ancre chacune. Le sommet \(2a\) n'est pas
choisi, donc son voisin est forcé. En remontant
la chaîne, les positions impaires sont toutes
forcées. Les témoins qui manquent tous les six
intervalles ont ainsi une ancre commune en défaut.
Cette colonne manque au plus six témoins.
L'union contient donc au moins six témoins.
Avec sept intervalles ou plus, trois défauts
ne suffisent plus à manquer toute la famille.
Pour \(C_{27},C_{29}\), les réserves de treize
et quinze témoins ont directement au moins cinq
choix par intervalle. Le même argument des six
intervalles s'applique.
Réserves de r57

Sur \(C_{17}\) à \(C_{23}\), on reprend la
croissance et les échanges de l'arrêt à \(6m-1\)
ou \(6m\). Dans le pontage à un défaut bleu,
les défauts verts ne touchent que trois ancres
auxiliaires. Après les deux retraits, la paire
d'ancres la plus coûteuse laisse au moins deux
témoins communs. Pour une famille de \(k\ge3\)
intervalles qui échouerait, il faudrait au moins
\((h-k+1)(\lceil k/2\rceil-1)\) défauts verts.
Le budget de trois l'exclut, sauf pour \(h=k=m=7\)
ou \(8\). Aux bords, rendre consécutives les
auxiliaires définit au plus quatre intervalles
indisponibles en vert et deux en bleu. Cela suffit.
Le rejeu de \(C_{15}\) conserve aussi le départ
abaissé à 14 et les trois couches vers 41.
À l'ordre 41, tout extérieur touche le stable
de taille 21, donc évite le côté de taille 20.
Deux extérieurs non adjacents agrandiraient ce
dernier à 22, et les seize extérieurs ne forment
pas une clique dans une couleur sans \(C_{15}\).
Réserves à un défaut
· Départ de \(C_{15}\)

## Recouvrement des deux coupes impaires

Soit \(m\ge24\) dans la plage rejouée. À l'arrêt
de chaque transport, les deux stables d'une coupe
ont au moins \(2m+4\) sommets et il reste \(m+5\)
témoins simples. Si un côté atteignait \(3m+1\),
le noyau direct et le pontage à un défaut
donneraient la contradiction. Cette preuve ne
demande aucun nouvel échange de témoins.
Les deux côtés ont donc au plus \(3m\) sommets.
Un reste de taille \(p\) vérifie \(p\ge2m+1\).
Chaque côté de cette coupe contient au moins
\(5m+1-p\) sommets, en lui retirant au plus
\(3m\) sommets de l'autre côté. Il y a au plus
un témoin multiple, qui paie au plus \(3m\) attaches.
Les arêtes hors de la coupe valent donc au plus
\(p-1+3m+\operatorname{ex}(p,C_{2m+1})\).
Le noyau direct d'ordre \(3m+1\)
· [Bornes de Füredi–Gunderson](https://arxiv.org/abs/1310.6766)

Dans le tableau \(2\times2\) des intersections
pour les restes \(p,q\), toutes les lignes
et colonnes ont au moins \(\lambda=5m+1-p-q\)
sommets. Le total vaut au moins
\(8m+1-p-q\ge4\lambda\), puisque \(p+q\ge4m+2\).
Orienter la ligne la plus grande en premier et
ses cellules en ordre décroissant \(x\ge y\).
Le lemme Lean donne \(xw+yz\ge\lambda^2\).
Les paires des deux rectangles opposés sont distinctes.
Chacune manque dans au moins une couleur demandée.

En notant \(F(p)=\lfloor(8m+1-p)^2/4\rfloor+
p-1+3m+\operatorname{ex}(p,C_{2m+1})\), le
nombre de défauts de la première coupe est au plus
\(F(p)-e_1\), par soustraction des arêtes réelles
aux emplacements de coupe et à la borne sur
le reste. Une borne globale \(e_1\le B\) n'autorise
pas à remplacer ce plafond par \(B-e_1\).
Elle reste utilisable pour recruter une deuxième
couleur à partir du nombre d'arêtes total.
Le nouveau calcul emploie \(F(p)+F(q)-(e_1+e_2)\)
pour les défauts, avec les planchers de somme
et les ordres de restes des dérivations sources.

Pour deux couleurs les plus denses on a
\(e_1+e_2\ge\lceil(U+\lceil U/3\rceil)/2\rceil\)
avec \(U=\binom{8m+1}2\). En posant
\(r=p-2m-1\), \(s=q-2m-1\), la marge réelle,
avant arrondis favorables, est celle à \(r=s=0\)
augmentée de
\[
 (m-\tfrac12)(r+s)+\tfrac14(r^2+s^2)+2rs .
\]
La marge en \(r=s=0\) est au moins
\((m^2-22m-3)/3>0\) pour \(m\ge23\).
Cela donne la même conclusion sur d'autres plages
de paramètres, dès que les deux coupes satisfont
les gardes de taille et de recrutement. Les cas où
la seconde couleur est extraite localement ont
leur propre plancher de somme. Le calcul indépendant
les contrôle ainsi que les deux couleurs denses
pour \(24\le m\le290\), de \(C_{49}\) à \(C_{581}\).
Jusqu'à \(m=111\), il récupère dans les rampes terminales
les planchers pour l'extraction de la seconde coupe.
Pour \(112\le m\le187\), il conserve le plafond de
recrutement \(11m^2+3m+8\). Pour \(188\le m\le290\),
il emploie \(11m^2+7m\). Dans ces deux plages, il rejoue
la marche des couches depuis \(4m+1\) avec le plancher
de chaque couleur et contrôle le budget du petit côté.
Les hypothèses qui produisent le départ minimal et
les plafonds de recrutement restent celles des rampes
sources. La plus petite nouvelle marge de
recouvrement est de deux arêtes sur \(C_{51}\).
À partir de \(m=291\), la preuve source passe aux
ordres couplés et au recrutement de pivots. Ce raccord
reste une obligation distincte du recouvrement à deux coupes.
Recouvrement historique
· Ordres couplés
