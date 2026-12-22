# Coupler les petites coupes aux fenêtres du reste à l’ordre 49

On reprend les [200 lignes de budget](C13-ORDRE49-COUPES-MIXTES.md).
Le bloc a maille impaire cinq, ne contient pas de \(C_{13}\)
et doit porter au moins 392 arêtes.

## Une coupe entre un pentagone et un cycle plus long

Soit \(P\) un pentagone retiré et \(Q\) un cycle retiré plus
long. Chaque sommet de \(Q\) a au plus deux attaches dans \(P\).
Sur un \(Q\) de longueur neuf, deux sommets voisins avec des
ancres à distance deux dans \(P\) permettent de remplacer leur
arête par cinq arêtes et de fermer un \(C_{13}\). En particulier,
deux voisins ne sont jamais tous deux doubles. Un sommet simple
voisin d’un double doit avoir son ancre au milieu des deux
ancres du double, par le
[critère d’oreille](C13-ORDRE46-COUPLAGE.md#les-coupes-à-sept-et-huit-arêtes).
Le plafond brut de 13 demanderait quatre doubles et cinq
simples. Les quatre doubles sont non consécutifs. Sur
l’unique intervalle à deux simples consécutifs, les deux
ancres sont égales par propagation le long des quatre autres
intervalles, autour des doubles. Cela créerait un triangle.
La coupe a donc au plus douze arêtes.

Sur un \(Q\) de longueur onze, une arête de \(P\) entre deux
ancres de sommets voisins de \(Q\) remplace leur arête par
trois et ferme un \(C_{13}\). Si l’un des deux est double,
toute ancre de l’autre est distincte de ses deux ancres et
adjacente à au moins l’une d’elles. Tout voisin d’un double
est par conséquent sans attache. La translation d’une
position sur \(Q\) donne au moins autant de sommets sans
attache que de doubles. Le plafond de cette coupe est onze.

## Crédit des coupes d’au plus une arête

Au budget récursif des coupes de pentagones, on déduit en
plus deux arêtes par paire dont la coupe a au plus une
arête. Dans la branche où toutes les coupes ont au plus
cinq arêtes, chaque coupe faible économise quatre arêtes.
Si on retire les extrémités d’une coupe de six ou sept,
les deux coupes vers un pentagone tiers ont un plafond
commun de dix. Chacune vaut au plus sept. Si une vaut
au plus un, la somme vaut au plus huit. Si les deux
sont faibles, la somme vaut au plus deux. Quand on retire
une coupe forte, on applique les mêmes comptes avec un
plafond commun de neuf et un plafond individuel de six.
Dans chaque branche, ce crédit s’ajoute aux économies
portant sur les attaches du reste, qui sont d’autres arêtes.

Soit \(F\) le graphe sur les pentagones dont les arêtes
indiquent des coupes d’au moins deux arêtes. On reprend
les [fenêtres disjointes](C13-ORDRE48-SUITES.md#supports-dattaches-sur-les-fenêtres)
et le défaut \(\Delta=\max_D(|D|-|N_F(D)|)\).
Pour un ensemble \(D\) qui le réalise, les quatre régions
définies par \(D\) et \(N_F(D)\) donnent le nombre de
coupes faibles déjà compté à l’ordre 48. On additionne
le crédit de deux arêtes par coupe faible et la meilleure
économie garantie parmi les familles de fenêtres, avant
de minimiser sur les tailles des quatre régions. Cela
évite d’additionner des plafonds qui utilisent deux fois
la même arête.

Le [contrôle entier](verifier-c13-49-coupes-et-fenetres.py)
écarte quinze profils à quatre pentagones et les trois
profils mixtes, au plafond de 391. Il reste 182 profils,
tous à suites de pentagones, dont 84 à deux, 91 à trois
et sept à quatre. Le contrôle utilise les tailles des
classes et les fenêtres du chemin garanti.
