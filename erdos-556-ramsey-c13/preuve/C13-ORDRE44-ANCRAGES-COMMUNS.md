# \(C_{13}\) · Fermeture des petites cliques à l’ordre 44

On reprend les [19 derniers profils](C13-ORDRE44-INCIDENCES-ET-COLONNES.md)
à oreille de onze arêtes. Ils exigent au moins 377 arêtes dans
le bloc. On désigne par \(K_a\) la clique, par \(P\) l’oreille,
par \(M\) les sommets du reste à au moins deux voisins dans
la clique, et par \(T=12-a\) le seuil des longueurs
interdites.

## Deux plafonds sur les mêmes positions

Soit \(I\) l’ensemble des positions de \(P\) qui touchent
la clique. On compte une position avec le chemin direct
de l’oreille et, quand les segments sont disjoints, avec la
corde retenue de plus grand saut. Si deux positions de
\(I\) ont un chemin de longueur comprise entre \(T\) et
10 dans ce support, chacune a une seule attache dans la
clique, et ces attaches coïncident. Deux ancres distinctes
compléteraient ce chemin en \(C_{13}\) avec deux arêtes
d’attache et un chemin de longueur \(1\) à \(a-1\) dans
la clique. On en déduit un plafond \(B_I\) pour l’ensemble
des incidences de \(P\) vers la clique.

Pour un retour de longueur \(r\) dans le reste, commençant
à une marque, soit \(x\) son autre extrémité. Si \(x\) voit
une position \(i\) de l’oreille et qu’une position \(j\in I\)
est reliée à \(i\) dans le support par un chemin de longueur
\(d\), on obtient un chemin entre deux ancres distinctes de
la clique. La marque initiale choisit l’une de ses deux
ancres pour la distinguer de celle de \(j\). Dès que
\(T\le r+1+d\le10\), les deux arêtes vers la clique et
le chemin dans la clique ferment \(C_{13}\).
La longueur \(r=0\) s’applique à chaque marque.

Ainsi le même \(I\) fixe à la fois \(B_I\) et les plafonds
d’attaches \(A_I(r)\) sur l’oreille. Le calcul de \(A_I(r)\)
conserve aussi les écarts interdits dans le support
d’attaches d’un seul sommet. Si au moins \(n_r\) marques
terminent un retour de longueur \(r\), alors
\[
e(K_a,P)+e(M,P)\ \le\
B_I+|M|A_I(0)-n_r\bigl(A_I(0)-A_I(r)\bigr).
\]
On retient le meilleur crédit en \(r\) pour chaque \(I\),
puis le maximum sur \(I\). Les plafonds déjà acquis sur
les autres arêtes, l’incidence des sommets à une attache
et le cœur biparti restent applicables.

## Contrôle exact

Le [rejeu](verifier-c13-ordre44-ancrages-communs.py) parcourt
les positions de l’oreille, les effectifs et les budgets
entiers du reste. Pour chaque profil il écarte tout budget
d’au moins 377 arêtes, sans énumérer les graphes ni les
coloriages. Les sept profils du \(K_3\), les cinq du \(K_4\)
et les sept du \(K_5\) sont tous exclus. Pour ces trois
tailles de clique, il reste à traiter les ordres 45 à 49.
