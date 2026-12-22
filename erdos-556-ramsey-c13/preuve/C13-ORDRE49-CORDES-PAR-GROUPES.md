# C₁₃ · Les cordes du dernier profil à l’ordre 49

Le dernier profil est celui du triangle avec une oreille
de onze arêtes hors du triangle et zéro marque dans le
reste. Il faut exclure 392 arêtes dans le bloc. Le
[certificat précédent](certificat-c13-ordre49-ancre-commune.json)
donne déjà un plafond de 391 pour le profil à une marque.

## Groupes de cordes incompatibles

Fixons les extrémités de l’oreille, les attaches imposées
vers le triangle et, lorsqu’il existe une corde, une corde
fixée de débord maximal. Le reste des cordes est contenu
dans les positions permises par la minimalité de l’oreille
longue. On conserve le même motif à chaque étape de la
borne d’attaches du reste.

Une corde est interdite si ses extrémités sont reliées
par un chemin simple de douze arêtes sur le motif
courant. Pour deux cordes autorisées séparément, on
ajoute la première au motif, puis on cherche ce chemin
entre les extrémités de la seconde. Si on le trouve, les
deux cordes sont incompatibles. Cette recherche porte
sur des chemins d’un motif fixé.

Chaque groupe de cordes deux à deux incompatibles peut
fournir au plus une arête. Le vérificateur construit deux
partitions gloutonnes en tels groupes. La première grandit
les groupes par voisinage dans le graphe d’incompatibilité.
La seconde colore son complément par saturation. Toute
partition obtenue donne une borne valide, même si elle
utilise plus de groupes que nécessaire. On garde le
meilleur plafond, en ajoutant la corde déjà fixée.

On recalcule le plafond après chaque contact imposé.
Les descendants d’un état ne peuvent que perdre des
cordes possibles. On combine le plafond de cordes avec
le nombre maximal de contacts et le budget du reste de
l’état courant.

## Couverture du profil

Le retournement de l’oreille échange les débords de
la corde fixée et les deux familles d’attaches aux bouts.
Il préserve l’ordre, le nombre d’arêtes, le triangle
et le nombre de marques dans le reste. Le vérificateur
peut donc garder le plus petit débord en premier. Les
familles d’attaches aux bouts restent toutes traitées.
Le [rejeu](verifier-c13-ordre49-cordes-par-groupes.py)
couvre le cas sans corde et tous les débords possibles.

Par exemple, avec les attaches ({0}) et
({1,2}) aux bouts du triangle étiqueté
({0,1,2}) et la corde fixée entre les positions 0
et 4 de l’oreille, le plafond sans contact intérieur
était (17+18+357=392). Les 32 cordes supplémentaires
possibles admettent une partition en 16 groupes
incompatibles, ce qui ramène cette borne à (17+17+357=391).

Le [certificat](certificat-c13-ordre49-cordes-par-groupes.json)
donne au plus 391 arêtes pour le profil entier sans
marque. Avec le profil à une marque, les deux obligations
restantes à l’ordre 49 sont ainsi écartées.
