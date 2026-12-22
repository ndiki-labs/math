# K₆ de C₁₃, blocs courts et budget de la plus courte oreille longue

Le [budget du bloc principal](C13-CLIQUE7-OREILLES-ET-COEUR-BIPARTI.md)
est \(e(B)\ge392-\binom{50-b}{2}\) pour \(38\le b\le49\).
Supposons que ce bloc 2-connexe sans \(C_{13}\) contienne une clique
\(K\) d'ordre six et que son nombre de clique soit six.
Posons \(R=B-K\) et \(r=|R|\). Chaque sommet de \(R\) a au plus
cinq ancres dans \(K\). Deux sommets extérieurs sont incompatibles
s'ils peuvent choisir des ancres distinctes. Les chemins dans \(R\)
de longueur 6 à 10 entre sommets incompatibles ferment un \(C_{13}\)
en utilisant les deux attaches et \(11-p\) arêtes de \(K\).

## Absence de chemin d'au moins six arêtes entre sommets incompatibles

Dans chaque bloc 2-connexe \(D\) de \(R\), deux liaisons disjointes
vers \(K\) donnent des terminaux \(x,y\in D\).
Tous leurs chemins dans \(D\) ont longueur au plus cinq.
Choisissons un plus long chemin \(Q\) de \(x\) à \(y\).
Un raccord extérieur entre deux positions \(i,j\) de \(Q\)
a longueur au plus \(|i-j|\). En particulier, un sommet hors de
\(Q\) n'a pas deux voisins consécutifs sur \(Q\).

Soit \(F\) une composante de \(D-Q\) d'ordre \(v\).
Chaque bloc 2-connexe de \(F\) a deux liaisons disjointes vers \(Q\)
dans \(D\). Puisqu'elles coûtent au moins deux arêtes, tous
les chemins entre leurs terminaux dans ce bloc ont longueur
au plus trois. Le [décompte à deux terminaux de K₈](C13-CLIQUE8-OREILLES-ET-ATTACHES-TRIPLES.md#absence-dune-oreille-longue)
donne \(e(F)\le5(v-1)/2\). Si un sommet de \(F\) voit trois
positions sur \(Q\), celles-ci sont espacées d'au moins deux.
Parmi les positions de 0 à 5, au plus une position n'est
à distance 1 ou 2 d'aucun de ces trois voisins distinct d'elle.
Toute autre attache de la composante doit arriver à cette
position exceptionnelle. En effet rejoindre les deux attaches
distinctes par \(F\) coûterait au moins trois arêtes. La coupe
de \(F\) vers \(Q\) est alors au plus \(v+2\).

Sinon marquons les \(q\) sommets de \(F\) ayant deux voisins sur
\(Q\). Deux marqués sont reliés dans \(F\) par des chemins de
longueur au plus trois, en prolongeant par deux attaches
distinctes sur \(Q\). Nous montrons \(e(F)+q\le5v/2\).
Si \(q=0\) le budget de blocs suffit. Sinon enracinons l'arbre
des blocs de \(F\) en un marqué \(w\). À part au plus un bloc
2-connexe contenant \(w\) et un autre marqué, chaque bloc
paie ses arêtes et ses nouveaux marqués avec \(5(|V|-1)/2\).
Pour un pont cela est immédiat. Pour un bloc 2-connexe ne
contenant pas \(w\), un marqué nouveau \(v'\) doit être à
distance au plus deux de son articulation d'entrée par
**tout** chemin dans le bloc, sous peine d'un chemin trop
long depuis \(w\). Le bloc est donc un \(K_{2,t}\) avec
éventuellement l'arête entre les deux terminaux. Si son ordre
est au moins quatre, seul l'autre terminal peut être un
nouveau marqué. Un triangle peut en ajouter deux. Dans les
deux cas le budget suffit. Deux blocs 2-connexes incident
à \(w\) ne peuvent chacun contenir un autre marqué, car deux
chemins de longueur au moins deux se joindraient en \(w\).

Dans le bloc exceptionnel, choisissons deux marqués pour
terminaux et reprenons les classes \(X,Y,Z\) du décompte de
\(K_8\) pour les voisins du premier seul, du second seul et
des deux. Les arêtes intérieures coûtent au plus
\(|X|+|Y|+|Z|/2\). Au plus deux sommets de \(Z\) sont marqués.
Dès que \(|Z|\ge3\), deux communs marqués se joindraient par
les deux terminaux et un troisième commun en quatre arêtes.
Tout marqué de \(X\cup Y\) doit appartenir à chaque arête
intérieure. Sinon cette arête permet de joindre ce marqué
au terminal opposé par l'autre terminal en quatre arêtes.
Il y a donc au plus deux marqués dans \(X\cup Y\), et s'il
y en a deux il reste au plus une arête intérieure.
Pour \(|X|+|Y|=1\), l'unique sommet de \(X\cup Y\) a au plus
une arête intérieure s'il est marqué, car il voit un
sommet commun. Ces bornes donnent, en notant \(q'\) le nombre
de marqués intérieurs,
\[
e(D_{\rm int})+q'\le 2+\tfrac32(|X|+|Y|)+\tfrac12|Z|.
\]
En ajoutant les deux marqués aux terminaux et leurs arêtes
incidentes, le coût du bloc exceptionnel est au plus \(5|V|/2\).
La somme, avec le marqué racine compté une seule fois, donne
\(e(F)+q\le5v/2\).

La coupe vers \(Q\) est au plus \(v+q\) lorsque personne ne
voit trois positions. Avec la branche à trois positions,
dans tous les cas la coupe et les arêtes internes coûtent
au plus \(7v/2\). La somme sur les composantes et
\(e(Q\text{ induit})\le \binom{|Q|}{2}\le 7(|Q|-1)/2\)
donnent \(e(D)\le7(|D|-1)/2\).
D'où \(e(B)\le15+5r+\lfloor7(r-1)/2\rfloor\), sous le plancher
aux douze ordres.

## Présence d'une longue oreille

Prenons le plus court chemin \(P\) de longueur \(p\ge6\) entre
extrémités incompatibles de \(R\). Alors \(p\ge11\).
Les seules cordes admissibles sont de la forme
\(L_aR_c\), où \(L_a=a\), \(R_c=p-c\), et \(a+c\le4\).
Sur ces quinze cordes, il en manque au moins quatre.
Les quatre chemins suivants sont interdits et les triples de
cordes qu'ils utilisent sont disjoints.
\[
\begin{aligned}
&L_0,R_1,L_1,L_2,L_3,L_4,R_0\\
&L_0,R_2,L_1,L_2,L_3,R_1,R_0\\
&L_0,R_3,L_1,L_2,R_2,R_1,R_0\\
&L_0,R_4,R_3,R_2,R_1,L_2,L_1,R_0 .
\end{aligned}
\]
Si \(j\) extrémités sont multiples, aucune position intérieure
n'est multiple. Avec \(j=2\), seuls les deux bouts sont attachés.
Avec \(j=1\), seules les cinq premières positions intérieures
depuis le bout multiple peuvent aussi être attachées.
Avec \(j=0\), les groupes intérieurs d'un côté sont attachés
à l'unique ancre du bout opposé. Ils se situent dans les cinq
premières ou cinq dernières positions intérieures. Si les deux
groupes existent, leur écart maximal est au plus cinq, car
elles sont incompatibles. Leur taille cumulée vaut au plus
\(17-p\le6\). Les plafonds de premières attaches sur \(P\)
sont donc respectivement 8, 7 et 2 pour \(j=0,1,2\).

Deux voisins d'un sommet hors de \(P\) ne peuvent être distants
de \(3,\ldots,p-4\). Pour quatre voisins ou plus, ils sont
donc répartis en deux groupes de largeur au plus deux,
séparés d'au moins \(p-3\). Cinq voisins imposent l'une
des formes \(\{0,1,2,p-1,p\}\) et \(\{0,1,p-2,p-1,p\}\).
Il y a au plus un tel sommet. Deux copies de la première forme,
ou une copie de chaque forme, donnent
\(0,z,1,2,z',p-1,p\). Deux copies de l'autre donnent le symétrique.

Un sommet attaché qui voit au moins quatre positions contribue
une arête de plus au budget que quatre voisins seul, et le
cinquième voisin éventuel contribue aussi une unité.
Il y a au plus huit sommets attachés qui voient quatre positions.
Les triplets de positions d'un côté d'une forme trois plus un
contiennent 1 et 2 à gauche, et la position à droite vaut
\(p\) ou \(p-1\). Trois sommets de ce type donnent
\(0,z,1,z',2,z'',c,\ldots,p\) dès que l'un voit 0. Si aucun
ne voit 0, tous voient \(1,2,3,p\) et donnent
\(0,1,z,2,z',3,z'',p\). Cela borne à deux le groupe gauche
et à deux le groupe droit. Pour les formes deux plus deux
ayant la paire commune \(p-1,p\), les paires gauches sont
\(\{0,1\},\{0,2\},\{1,2\}\). Parmi trois sommets de ces types,
il existe un choix \(z,z'\) où \(z\) a la paire \(a<b\)
et \(z'\) voit \(b\). On obtient le chemin
\(0,\ldots,a,z,b,z',p-1,z'',p\) de longueur au moins six.
En effet s'il y a une paire répétée on la prend, et sinon
les trois types sont présents. La famille symétrique ayant
la paire \(0,1\) se borne pareillement, et ces deux familles
couvrent toutes les formes deux plus deux.
Si 0 est multiple, un sommet attaché ne peut voir que
\(\{0,1,2,3,4,p-1,p\}\). Seuls le groupe de triplets gauche
et les paires communes \(p-1,p\) subsistent, soit au plus quatre
sommets attachés à quatre positions. Si les deux extrémités
sont multiples, seule la forme \(\{0,1,p-1,p\}\) subsiste,
à deux exemplaires au plus. Un multiple hors de \(P\)
ne peut lui-même voir que ces quatre positions.

## Budget des arêtes hors de P

Notons \(u\) le nombre de sommets hors de \(P\), \(h\) le
nombre de multiples parmi eux et \(l=u-h\).
Les \(h\) multiples ne contiennent pas de chemin de six
arêtes. Faudree–Schelp donne leur plafond exact
\(15\lfloor h/6\rfloor+\binom{h\bmod6}{2}\).
Sur les \(l\) autres sommets on prend le minimum entre la
borne sans \(C_{13}\) et celle de Turán sans \(K_7\).
La coupe ne contient pas de chemin de six arêtes entre
multiples, donc pas de chemin de sept arêtes. En épluchant
les degrés au plus deux sur les deux côtés, chaque composante
du cœur est \(K_{3,t}\), avec trois multiples et \(t\ge3\)
autres sommets, par la [preuve pour K₇](C13-CLIQUE7-OREILLES-ET-COEUR-BIPARTI.md#arêtes-du-reste-extérieur).
Si le cœur a \(h_c\) multiples et \(l_c\) autres sommets,
la coupe coûte au plus \(2u+l_c-2h_c\), donc au plus
\(2u+\max(0,l-6)\) avec le cas du cœur vide.
On reprend aussi la borne sur tout le reste, biparti ou
non, avec des multiples sans chemin de six arêtes, du
même contrôle de \(K_7\).

Avec ces plafonds, le [vérificateur](verifier-c13-clique6.py)
compare les couples d'effectifs et les longueurs de la plus
courte oreille aux budgets des douze ordres. Les ordres 38
à 42 sont exclus. Aux ordres 43 à 49, toute plus courte
oreille longue encore compatible avec ces inégalités a
longueur comprise entre onze et seize.

[Faudree–Schelp, formule exacte et démonstration de Ning et Yuan](https://doi.org/10.11650/TJM/8101)
