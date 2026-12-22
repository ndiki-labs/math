# \(C_{13}\) · Débiter les attaches du cœur de la coupe

On reprend les [profils d’ordres 48 et 49](C13-CLIQUE6-DERNIERS-ORDRES.md).
Soit \(P\) l’oreille minimale de longueur \(p=11\) ou 12,
\(M\) les multiples hors de \(P\), \(L\) les autres sommets
hors de \(P\) et du \(K_6\), et \(u=|M\cup L|\).

Si un sommet \(z\) termine dans \(M\cup L\) un chemin de
\(q\) arêtes vers \(M\), son attache à une position \(i\)
de \(P\) interdit \(i+1+q\in[6,p-1]\) et
\(p-i+1+q\in[6,p-1]\). En effet l’autre extrémité du
chemin a au moins deux ancres dans le \(K_6\) et est
incompatible avec chacun des bouts de \(P\).

- La longueur \(q=4\) interdit toutes les positions
  intérieures. La longueur \(q=5\) interdit les bouts.
  Les extrémités d’un chemin de cinq arêtes vers \(M\)
  terminent aussi des chemins de quatre arêtes, lorsque
  le chemin est entièrement dans \(M\).
- La longueur \(q=3\) interdit les positions
  \(2,\ldots,p-2\). Avec \(q=5\) elle interdit toutes
  les positions de \(P\).

Dans un \(K_{3,t}\) du 3-cœur de la coupe, chaque
multiple termine un chemin alterné de quatre arêtes
vers un autre multiple. Chaque sommet du côté \(L\)
termine des chemins alternés de trois et de cinq
arêtes vers \(M\), car \(t\ge3\). Pour \(c\)
composantes du cœur et \(l_c\) sommets actifs du côté
\(L\), le budget \(3u+9\) des attaches sur \(P\)
perd donc au moins \(3c+3l_c\) arêtes.

Les composantes marquées denses à six sommets ont
au plus trois arêtes manquantes. Chaque paire non
adjacente a une somme de degrés au moins six, car
elle ne peut perdre que quatre unités au total.
Ore donne un cycle couvrant. Tous leurs sommets
terminent des chemins internes de quatre et de
cinq arêtes. Ils coûtent donc chacun trois arêtes
dans le budget \(3u+9\). Ces composantes n’appartiennent
pas au cœur biparti de la coupe. En effet chaque
sommet de \(L\) qui les touche a un seul voisin
dans \(M\), par le [couplage des composantes marquées](C13-CLIQUE6-COMPOSANTES-MARQUEES.md).
On ajoute donc \(18\) au crédit par composante dense.
Dans la branche à cœur vide, un dépassement du plafond
sans chemin de quatre ou cinq arêtes donne aussi un
crédit de deux ou six par ses deux extrémités. On garde
le meilleur crédit avec celui des composantes denses.

Enfin, pour \(p=11\), les deux bouts ne peuvent
partager une ancre du \(K_6\). L’oreille et les deux
attaches à cette ancre fermeraient \(C_{13}\).
Quand les deux bouts sont multiples, leur budget
cumulé passe de dix à six attaches.

Le [contrôle des budgets couplés](verifier-c13-clique6-coeur-sans-attaches.py)
applique ces crédits aux profils restants. À l’ordre 48,
quatre profils sont exclus, avec un plafond de 388 face
au plancher 391. À l’ordre 49, cinq profils à oreille de
onze arêtes sont exclus, avec un plafond de 391 face au
plancher 392. Il reste 28 profils à l’ordre 48, et 83
profils à onze arêtes et 32 à douze arêtes à l’ordre 49.
