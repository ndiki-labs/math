# Exclure les deux pentagones à l’ordre 48

Le [nettoyage précédent](C13-ORDRE48-DEUX-PENTAGONES.md)
laisse 21 lignes de budget pour deux pentagones disjoints
\(P,Q\), suivis d’un reste biparti \(R\). Les parts de
\(R\) ont tailles \(18+20\) ou \(19+19\), et \(R\)
porte entre 228 et 246 arêtes. On note \(D_P(x)\)
et \(D_Q(x)\) les indicateurs des doubles attaches de
\(x\in R\). Un sommet a au plus deux attaches vers
chaque pentagone, par absence de triangle. Pour le
nombre total d’attaches, il suffit de borner
\[
2|R|+\sum_{x\in R}(D_P(x)+D_Q(x)).
\]

## Un chemin de 24 sommets

La table III de
[Gyárfás–Rousseau–Schelp](https://users.renyi.hu/~gyarfas/Cikkek/18_GyarfasRousseauSchelp_AnExtremalProblemForPathsInBipartiteGraphs.pdf#page=4)
avec \(c=11\) plafonne un biparti sans chemin de
24 sommets par \(11\max(|A|,|B|)\le220\) arêtes.
Comme \(e(R)\ge228\), on dispose d’un chemin
\(x_0,\ldots,x_{23}\).

Si deux sommets de ce chemin à distance huit ont
chacun deux attaches au même pentagone, on peut
choisir deux ancres à distance deux sur ce
pentagone. En effet, pour une paire de doubles
attaches, les positions à distance deux de l’une
de ses ancres occupent quatre sommets du
pentagone. Elles rencontrent l’autre paire.
Le sous-chemin de huit arêtes, les deux attaches
et l’arc de trois arêtes donnent un \(C_{13}\).

Si la coupe \(P\)–\(Q\) a au moins deux arêtes,
deux sommets à distance quatre ne peuvent être
doublement attachés à deux pentagones différents.
Depuis une extrémité d’une arête de la coupe,
les longueurs d’arcs vers les deux ancres
disponibles sont \(\{0,2,3\}\) si elle est une
ancre, \(\{1,4\}\) si elle est leur milieu, et
\(\{1,2,3,4\}\) sinon. Deux tels ensembles
permettent une somme six, sauf si les deux sont
\(\{1,4\}\). Il n’y a qu’une arête entre les
deux milieux. Avec une autre arête, les deux arcs,
la coupe, les deux attaches et le chemin de
quatre arêtes donnent \(C_{13}\).

## Les huit triplets

On partage les positions en huit triplets
\((i,i+4,i+8)\) pour \(i=0,1,2,3,12,13,14,15\).
Pour une coupe d’au moins deux arêtes, les deux
interdictions donnent
\[
D_P(x_i)+D_Q(x_{i+4})+D_P(x_{i+8})\le1,
\qquad
D_Q(x_i)+D_P(x_{i+4})+D_Q(x_{i+8})\le1.
\]
On perd donc au moins quatre attaches par triplet
sur le plafond de quatre par sommet. Le gain de
32 donne \(246+10+10+152-32=386<391\).

La ligne où la coupe a au plus une arête
a 232 arêtes dans \(R\). Les huit paires disjointes
\((x_i,x_{i+8})\), \(0\le i<8\), perdent chacune
au moins une attache vers chaque pentagone. Le
plafond est \(232+10+1+152-16=379<391\).

Le [contrôle entier](verifier-c13-ordre48-triplets.py)
ferme les 21 lignes par ce même chemin. Les
deux pentagones sont donc exclus à l’ordre 48.
Les onze autres suites impaires relevées à
cet ordre demeurent ouvertes.
