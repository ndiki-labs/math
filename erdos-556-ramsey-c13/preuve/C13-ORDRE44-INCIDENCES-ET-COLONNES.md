# $C_{13}$ · Petites cliques à l’ordre 44

On reprend les [retours couplés](C13-PETITES-CLIQUES-RETOURS-COUPLES.md).
Soient $K_a$ une plus grande clique, $P$ une plus
courte longue oreille et $Q$ le reste. Les marques
$M\subset Q$ ont au moins deux attaches dans $K_a$
et $L=Q\setminus M$. Un chemin de $T=12-a$ arêtes
dans $Q$ entre deux marques est interdit. Le plancher
au bloc d’ordre 44 vaut $392-\binom 62=377$.

## Cinq attaches au total sur une oreille de onze arêtes

Pour une oreille de onze arêtes, un sommet de $L$
avec au moins cinq attaches vers $K_a\cup P$ en a
cinq dans $P$, ou quatre dans $P$ et une dans $K_a$.
On choisit jusqu’à deux ancres réellement présentes à
chaque extrémité de $P$. Elles sont distinctes d’une
extrémité à l’autre, sinon l’oreille ferme $C_{13}$.
On garde le chemin de l’oreille et une corde de saut maximal,
s’il y en a une.

Si deux sommets forts $x,y$ partagent un voisin dans
$Q$, deux attaches vers l’oreille à distance $9$
ferment le cycle interdit. Les distances de $5$ à
$15-T$ raccourcissent l’oreille en remplaçant le
segment entre ces attaches. Une attache de $x$ dans
la clique et une attache de $y$ dans l’oreille
ferment également le cycle s’il y a un chemin de
neuf arêtes entre elles dans $K_a\cup P$.
On compte ce dernier chemin en allant de l’ancre
de clique vers une ancre de bout, puis dans $P$
par le bout correspondant. Le préfixe dans la
clique a longueur zéro si les ancres coïncident
et peut avoir toute longueur de $1$ à $a-1$
si elles sont distinctes.

Le [contrôle des positions](verifier-c13-ordre44-incidences-et-colonnes.py)
vérifie que les deux supports ne peuvent respecter
toutes ces interdictions, sous les conditions
d’attache dues à la minimalité de l’oreille.
Les ensembles de voisins dans $Q$ des sommets
forts sont donc disjoints. Si $h$ sommets de $L$
sont forts, le budget est
$e(Q)\le F_a(|Q|-h)+|Q|$ et chaque autre sommet
de $L$ contribue au plus quatre attaches au noyau.
Pour une oreille de douze arêtes, on conserve le
critère précédent à cinq attaches dans l’oreille.

## Retours prolongés par les colonnes les moins déficitaires

Si la coupe $M,L$ manque $D$ arêtes, les $c$ colonnes
de plus faible défaut manquent ensemble au plus
$D_c=\lfloor cD/|L|\rfloor$ arêtes. Au moins
$|M|-D_c$ marques sont complètes vers ces colonnes.
Si $r=T-2c\ge1$ et $|M|-D_c\ge c+r+1$, tout
chemin de $r$ arêtes dans $M$ dont une extrémité
voit une de ces colonnes se prolonge de $2c$ arêtes,
avec $c$ nouvelles marques complètes. Cela donne
le retour interdit. Les extrémités de ces chemins
sont donc confinées à au plus $\lfloor D_c/c\rfloor$
marques, ce qui borne $e(M)$ par les mêmes plafonds
d’extrémités que dans les retours couplés. Quand $T=2c$,
$c+1$ marques complètes suffisent pour le retour alterné.

Pour $|L|=T-1$, une coupe ayant plus de
$\max(|L|,|M|)$ arêtes contient deux arêtes
disjointes. Si $L$ manque au plus $|L|-4$ arêtes,
toute paire non adjacente y a une somme de degrés
d’au moins $|L|+1$. La fermeture hamiltonienne
entre extrémités prescrites donne donc un chemin
couvrant $L$ entre les deux attaches de la coupe.
Avec ces attaches, le chemin a $T$ arêtes.
Ce cas plafonne $e(L)$ à
$\binom{|L|}{2}-|L|+3$.

## Portée

Le contrôle couple ces plafonds aux retours déjà acquis.
Il traite des effectifs, des budgets d’arêtes et des
positions sur une oreille, sans énumérer les graphes
ni les coloriages. Les profils qui survivent au contrôle
ont tous une oreille de onze arêtes.

Les 49 profils ouverts sous les plafonds précédents sont
ramenés à 19. Dans le tableau, $M$ désigne le nombre
de marques dans le reste.

| Plus grande clique | Profils ouverts avant | Profils encore ouverts, par nombre de marques |
| --- | ---: | --- |
| $K_3$ | 27 | 19 à 25 |
| $K_4$ | 12 | 17, 18, 21, 22, 23 |
| $K_5$ | 10 | 16 à 22 |
