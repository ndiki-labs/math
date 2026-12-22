# Fenêtres pondérées pour les coupes entre deux pentagones

Dans les 50 profils à deux pentagones, soient \(P,Q\) les cycles
retirés et \(c\) le nombre d’arêtes entre eux. Le reste biparti
a les parts \(19+20\). On reprend la [borne du chemin du
reste](C13-ORDRE48-SUITES.md) et les [fenêtres à quatre
positions](C13-ORDRE49-QUATRE-POSITIONS.md). On compte ici aussi
les attaches simples.

## Une attache simple et une double

Soient deux positions distantes de \(d\) sur le chemin. L’une a
une attache dans \(P\) et l’autre en a deux dans \(Q\). Dans \(P\)
on nomme \(p_0\) l’ancre, dans \(Q\) on nomme \(q_1,q_4\) la paire
d’ancres. Les cycles sont indexés dans leur ordre cyclique. Pour
une arête \(p_iq_j\), choisir deux arcs internes de somme
\(10-d\) produit un \(C_{13}\) avec les deux attaches et le chemin
du reste. À \(d=4\) ou \(6\), toute arête ne rencontrant pas
\(p_0\) ou \(q_0\) est ainsi interdite. Les deux sommets ont
chacun au plus deux attaches vers le pentagone opposé, donc
\(c\le4\). À \(d=7\), les arêtes éventuelles aboutissent toutes
en \(q_0\), donc \(c\le2\). Ces contraintes valent également en
échangeant \(P,Q\).

Quand la coupe dépasse ces plafonds, deux positions distantes
ne peuvent combiner une double avec même une seule attache vers
l’autre pentagone. Le total des attaches des deux positions est
alors au plus quatre. En effet, pour une position qui totalise
quatre attaches, la seconde n’en a aucune. Pour une position qui
en totalise trois, la seconde a au plus une attache, dans le
pentagone où la première n’est pas double.

Pour trois positions dont les deux intervalles ont cette propriété,
si les extrémités sont distantes de huit ou neuf, elles ne peuvent
être toutes deux doubles vers un même pentagone. Le total sur
les trois positions est au plus six. Si la position du milieu a
au moins deux attaches, sommer les deux plafonds de quatre suffit.
Si elle est vide, les extrémités ont au plus trois attaches vers
chaque pentagone. Si elle a une seule attache, aucune des extrémités
n’est double vers le pentagone opposé et leur somme vaut au plus cinq.

## Cinq positions

Pour \(c\ge5\), on prend les positions \(0,4,8,12,6\) dans cet
ordre. Leurs cinq écarts successifs, retour compris, valent
\(4,4,4,6,6\). La somme des cinq plafonds de quatre compte deux
fois chaque position. La fenêtre a donc au plus dix attaches.

Pour \(c=8\), même deux attaches simples vers des pentagones
différents sont impossibles aux distances quatre et six. Pour le
voir, on nomme leurs ancres \(p_0,q_0\). Aux deux distances, les
positions \(p_2,p_3\) ne peuvent atteindre que \(q_0\), et elles
sont adjacentes. Elles contribuent donc ensemble au plus une
arête. Les autres positions \(p_0,p_1,p_4\) en donnent au plus
six. Un lien de la fenêtre oblige donc ses deux positions non
vides à s’attacher à un même pentagone.

Si les cinq positions sont non vides, elles s’attachent toutes au
même pentagone. Les paires disjointes \((0,8)\) et \((4,12)\)
économisent alors une attache chacune, donc le total est au plus
huit. Si quatre positions sont non vides, elles sont encore
connexes dans le cycle et chacune envoie au plus deux attaches.
Avec trois positions non vides, au moins deux sont consécutives
dans le cycle et donnent au plus quatre attaches ensemble, et
la troisième en donne au plus quatre. Avec deux positions ou
moins, la borne huit est immédiate.

Le [contrôle entier](verifier-c13-49-coupes-intermediaires.py)
place des fenêtres à positions disjointes. Il en additionne les
crédits, puis prend le minimum avec le plafond antérieur pour
chaque couple \((D,c)\). Le calcul ne parcourt que les effectifs
de défauts et les fenêtres d’un chemin. Les profils dont une
autre taille de coupe reste ouverte sont conservés.
