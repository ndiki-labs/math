# Exclure la maille 11 et poursuivre sur la maille 9

On reprend le [plus court cycle impair et les doubles attaches](IMPAIRS-BORDS-RESTE-COURT-ET-ATTACHES.md)
du plus grand bloc bleu \(B\). Si \(Z\) est un plus court cycle
bleu d’ordre 11, tout sommet extérieur à \(Z\) a au plus deux
attaches bleues et ceux qui en ont deux sont stables. Notons
\(L=B-Z\), \(w=|L|\) et \(c=e(Z,L)\). Puisque \(\alpha\le20\),
on a \(c\le w+20\). Pour les ordres 48 et 49, les budgets
\(e(B)\ge391\) et \(e(B)\ge392\) donnent tous deux \(e(L)\ge323\).

Si \(L\) n’était pas biparti, un plus court cycle impair de longueur
\(g\ge11\) aurait au plus deux attaches par sommet extérieur.
Mantel sur son complément donnerait
\(e(L)\le 2w-g+\lfloor(w-g)^2/4\rfloor\le247\).
Écrivons donc \(A,B'\) pour les deux côtés de \(L\), de tailles
respectives \(a,b'\le20\). Chaque côté a au moins 17 sommets
à l’ordre 48 et au moins 18 à l’ordre 49. Si \(D=ab'-e(L)\)
est le nombre de défauts de leur coupe, on a \(D\le19\) et
\(D\le38\), respectivement. La coupe vers \(Z\) doit alors
satisfaire \(c-D\ge38\) à l’ordre 48 et \(c-D\ge20\) à
l’ordre 49.

## Une paire d’attaches de côtés opposés

Disons qu’un sommet de \(L\) est de faible degré si son degré
dans \(L\) est au plus sept. Il y en a au plus trois. Quatre
imposeraient au moins \(4\cdot10-4=36\) défauts à l’ordre 48,
ou \(4\cdot11-4=40\) à l’ordre 49.

Deux sommets de degré au moins huit de côtés opposés se
relient par un chemin de trois arêtes dans \(L\). Leurs
ensembles de voisins, après exclusion des extrémités, ont
au moins sept sommets chacun. Il existe une arête entre
eux car \(7^2>38\).

Supposons que deux sommets attachés à \(Z\), de degré au moins
huit et de côtés opposés dans \(L\), soient adjacents. Leurs ancres
sont distinctes, faute de triangle. Le détour de trois arêtes
impose que l’arc impair entre les ancres soit de longueur un
ou trois. Pour la longueur un, le détour ferme \(C_{13}\) avec
l’arc pair de longueur dix. Pour la longueur trois, le chemin
de trois arêtes dans \(L\) donne un détour de cinq arêtes, qui
ferme \(C_{13}\) avec l’arc pair de longueur huit. Ainsi toutes
les paires entre ces deux familles de sommets attachés manquent
dans la coupe de \(L\).

## Budget des défauts

Notons \(r,s\) les nombres de sommets attachés de degré au
moins huit de chaque côté et \(h\le3\) le nombre total de
sommets de faible degré. Le minimum du nombre de défauts
incidents à un sommet de faible degré est 10 à l’ordre 48 et
11 à l’ordre 49. Le décompte peut doubler tout au plus
\(\lfloor h^2/4\rfloor\) paires entre ces sommets. Ces défauts
s’ajoutent aux \(rs\) défauts entre les témoins de degré élevé.
Comme \(c\le2(r+s+h)\), on obtient
\[
c-D\le 2(r+s)-rs
 -(\lambda-2)h+\lfloor h^2/4\rfloor,
\]
avec \(\lambda=10\) ou 11 selon l’ordre. Dans chaque côté,
il y a au plus 15 sommets sans attache à \(Z\), car ceux-ci
peuvent être réunis à un stable de cinq sommets de \(Z\).

- À l’ordre 48, si \(h=0\) alors \(r,s\ge2\) et
  \(2(r+s)-rs\le4\). Pour \(1\le h\le3\), le même terme
  est au plus 40 sur le carré \([0,20]^2\), d’où
  \(c-D\le32<38\).
- À l’ordre 49, si \(h\le1\), alors \(r,s\ge2\), donc
  \(c-D\le4\). Si \(h=2\), alors \(r,s\ge1\) et le terme
  est au plus 22 sur \([1,20]^2\), donc \(c-D\le5\).
  Enfin \(h=3\) donne \(c-D\le40-27+2=15<20\).

Cela exclut les ordres 48 et 49 à la maille 11. Avec les
réductions précédentes, les autres mailles restent à traiter.

## Exclure les ordres 44 à 47 à la maille 9

Prenons maintenant un plus court cycle impair \(Z\) de longueur
neuf et les ordres \(44\le |B|\le47\). Comme \(c\le2w\), le
budget des arêtes donne \(e(L)\ge298\). Si \(L\) était non biparti,
son plus court cycle impair de longueur \(g\ge9\) donnerait
\(e(L)\le2w-g+\lfloor(w-g)^2/4\rfloor\le277\), par les attaches
et Mantel. Les côtés de \(L\) ont taille au plus 20, et le
nombre de défauts \(D\) de leur coupe satisfait les budgets suivants.

| Ordre de \(B\) | 44 | 45 | 46 | 47 |
| --- | ---: | ---: | ---: | ---: |
| Plafond de \(D\) | 8 | 23 | 39 | 57 |
| Plancher de \(c-D\) | 62 | 49 | 35 | 19 |
| Seuil de degré des sommets gardés | 7 | 7 | 8 | 10 |

Pour deux sommets gardés de côtés opposés, le chemin de trois
arêtes existe car les deux ensembles de voisins privés de
l’autre extrémité ont un produit de tailles de plus de \(D\).
Un chemin de cinq arêtes existe également. On choisit pour
chaque extrémité un voisin de degré au moins dix, autre que
l’autre extrémité, puis on relie ces deux voisins par un chemin
de trois arêtes en évitant les extrémités initiales. Les
ensembles disponibles pour le milieu ont au moins huit sommets
chacun. Les plafonds sur le nombre total de sommets de degré au
plus neuf sont respectivement 4, 4, 6 et 8. En effet, le
premier nombre de sommets au-delà de chacun de ces plafonds
imposerait au moins \(5\cdot6-6=24\), \(24\),
\(7\cdot8-12=44\) ou \(9\cdot9-20=61\) défauts.
Le seuil de degré laisse donc assez de voisins pour ce choix.

Si deux sommets gardés et attachés à \(Z\) de côtés opposés
étaient adjacents, leurs ancres seraient distinctes et l’arc
pair entre elles aurait longueur six ou huit. Les chemins de
cinq ou trois arêtes dans \(L\) donnent alors des détours de
sept ou cinq arêtes et ferment \(C_{13}\). On retrouve
\(rs\) défauts entre les deux familles gardées et attachées.

Un côté de \(L\) qui a au moins une attache contient au plus
15 sommets sans attache. On peut réunir un témoin attaché
à tous les sommets sans attache de ce côté et à un stable de
quatre sommets de \(Z\) évitant ses deux attaches éventuelles.
Un tel stable existe en supprimant au plus deux sommets de
\(C_9\), car il reste un chemin ou une union de chemins d’ordre
total au moins sept. Si tout le côté est sans attache, sa
taille est au plus 16. Ce dernier cas n’est possible ni à
l’ordre 46, ni à l’ordre 47, où chaque côté a au moins 17
ou 18 sommets.

Pour les ordres 44 et 45, il y a au plus deux sommets de degré
inférieur au seuil. En effet, trois imposeraient au moins
\(3\cdot9-2=25\) défauts. Pour les ordres 46 et 47, les mêmes
comptes donnent respectivement \(h\le4\) et \(h\le8\).
Chaque sommet de degré inférieur au seuil impose au moins
\(\lambda=9,9,10,9\) défauts incidents selon l’ordre. On
réemploie la même inégalité sur \(c-D\).

- Aux ordres 44 et 45, \(2(r+s)-rs\le40\), ce qui suffit.
- À l’ordre 46, sans retrait, \(r,s\ge2\) donne un plafond
  de 4. Pour \(1\le h\le4\), le plafond est
  \(40-8h+\lfloor h^2/4\rfloor\le32<35\).
- À l’ordre 47, si \(h\le1\) alors \(r,s\ge2\).
  Si \(h=2\), alors \(r,s\ge1\) et le plafond est
  \(22-14+1=9\). Si \(h=3\) et les deux nombres sont non
  nuls, le plafond est \(22-21+2=3\). Si l’un est nul,
  son côté contient exactement 18 sommets et les trois
  sommets écartés y appartiennent. En effet, il a au
  moins trois sommets attachés. Le produit des tailles
  vaut donc 360 au lieu de 361, ce qui impose
  \(c-D\ge20\), tandis que \(c-D\le40-21=19\).
  Enfin, pour \(4\le h\le8\), le plafond
  \(40-7h+\lfloor h^2/4\rfloor\le16\) suffit.

## Ordre 48 à la maille 9

Le même budget donne \(w=39\), \(e(L)\ge304\),
\(D\le76\) et \(c-D\ge2\). Le graphe \(L\) est biparti, car
dans le cas contraire la borne par un plus court cycle impair
et Mantel donne \(e(L)\le294\). Ses côtés ont tailles 19 et 20.
Gardons les sommets de degré au moins dix. Deux sommets gardés
opposés se relient par un chemin de trois arêtes car
\(9^2>76\). Pour un chemin de cinq arêtes, on peut choisir pour
chacun un voisin distinct de l’autre extrémité et de degré
au moins onze. Neuf voisins candidats de degré au plus dix
sur un même côté imposeraient au moins \(9\cdot9=81\)
défauts distincts. Les ensembles intermédiaires, après
exclusion des extrémités et des voisins choisis, ont taille
au moins neuf. Cela fournit le chemin de cinq arêtes.

Il y a moins de onze sommets de degré inférieur à dix, car
on compterait au moins \(11\cdot10-30=80\) défauts.
Chacun des deux côtés a au moins respectivement quatre et cinq
témoins attachés. On applique l’inégalité sur \(c-D\) avec
\(\lambda=10\). Pour \(h\le2\), on a \(r,s\ge2\) et, si
\(h=0\), les nombres sont au moins quatre. Pour \(h=3\),
le plafond est \(22-24+2=0\). Pour \(6\le h\le10\), il est
au plus \(40-8h+\lfloor h^2/4\rfloor\le1\). Pour \(h=4,5\)
avec \(r,s>0\), le plafond avec terme initial 22 suffit.
Si \(h=5\) et la famille de témoins gardés attachés est vide du
côté de 19, au moins quatre sommets écartés sont de ce côté.
Chacun de ces quatre impose au moins onze défauts. Cela donne
\(c-D\le40-40-4+4=0\). Si elle est vide du côté de 20,
les cinq sommets écartés y appartiennent et
\(c-D\le38-40<2\).

Reste \(h=4\) et une famille vide sur le côté de 19. Les quatre
sommets écartés y sont tous attachés, et imposent au moins
44 défauts. Comme \(c\le48\) et \(c-D\ge2\), on a
\(44\le D\le46\), et au moins 19 sommets attachés dans le
côté de 20. Chacun des quatre sommets écartés a degré au moins
sept, car les trois autres imposent déjà 33 défauts et il
lui en reste au plus treize. Les quinze autres sommets du
côté de 19 ont degré au moins 18, et tout sommet du côté de
20 a degré au moins 13, car il manque au plus deux arêtes
hors des quatre sommets écartés. Cela suffit pour les chemins
de trois et cinq arêtes entre un des quatre sommets et un
témoin attaché du côté de 20. Pour trois arêtes, les ensembles
intermédiaires ont produit de tailles au moins \(6\cdot12>46\).
Pour cinq arêtes, on choisit les premiers voisins, dont celui
du témoin du côté de 20 parmi les quinze sommets de degré au
moins 18. Les deux ensembles intermédiaires ont au moins
onze et seize sommets. Le même raccord interdit donc les
arêtes entre les quatre sommets écartés et les au moins 19
témoins attachés du côté opposé. Cela imposerait au moins
76 défauts contre \(D\le46\).

Il reste, à la maille neuf, l’ordre 49.
