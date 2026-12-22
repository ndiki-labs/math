# Exclure la maille cinq à l’ordre 46

Un bloc d’ordre 46 et de maille impaire cinq doit porter au
moins 386 arêtes. Le retrait d’un seul pentagone laisse un
cycle impair. On reprend la décomposition en plus courts
cycles impairs successifs suivis d’un reste biparti, ainsi
que les plafonds de coupe et la borne de stabilité 20 sur
chacune des deux parts terminales.
[Réduction des ordres précédents](C13-ORDRE45-COUPES.md)

## Les coupes à sept et huit arêtes

Pour une coupe entre deux pentagones \(P,Q\), appelons
utilisable une arête de \(P\) dont les extrémités peuvent
choisir des ancres à distance deux sur \(Q\). On la remplace
par une oreille de cinq arêtes via l’arc de trois arêtes de
\(Q\). Deux extrémités doublement attachées suffisent à
rendre l’arête utilisable. Pour un sommet simplement attaché
adjacent à un sommet doublement attaché, l’arête peut échouer
uniquement si l’ancre simple est le milieu des deux ancres
du sommet double. En effet, l’ancre simple est distincte des
deux autres par absence de triangle, et leur milieu est le
seul sommet restant qui leur soit adjacent à toutes deux.

Une coupe d’au moins sept arêtes rend au moins une arête
utilisable sur chaque pentagone. Sinon les sommets doubles
de \(P\) formeraient un stable et il y en aurait au plus deux.
Pour atteindre sept arêtes, il y en a exactement deux, aux
positions 0 et 2, et les trois autres sommets sont simples.
L’ancre de la position 1 est le milieu des deux paires
d’ancres. L’absence d’arêtes utilisables aux positions 2–3
et 4–0 impose cette même ancre aux positions 3 et 4.
L’arête 3–4 créerait un triangle.

Une coupe d’au moins huit arêtes rend au moins deux arêtes
utilisables. Avec au moins quatre sommets doubles, ils
induisent au moins trois arêtes du pentagone. Avec trois
doubles, les deux autres sommets sont simples. Si les trois
doubles sont consécutifs, ils donnent deux arêtes. Sinon ils
occupent les positions 0, 1 et 3, à symétrie près. En
l’absence d’autre arête utilisable que 0–1, les ancres des
deux sommets simples imposeraient le même milieu aux trois
sommets doubles. Les sommets 0 et 1 partageraient alors
leurs deux ancres malgré leur adjacence.

Une coupe d’au moins huit arêtes ne peut donc être incidente
à une autre coupe d’au moins sept arêtes au même pentagone.
On choisirait deux arêtes distinctes à remplacer, avec des
oreilles disjointes intérieurement, et le cycle mesurerait
\(5+4+4=13\). Si \(h\) coupes d’au moins huit arêtes
mobilisent \(2h\) parmi \(t\) pentagones, les coupes entre les
\(t-2h\) autres ont au plus sept arêtes, et toutes les autres
au plus six. Le budget est ainsi
\[
\max_{0\le h\le\lfloor t/2\rfloor}
\left(10h+7\binom{t-2h}{2}
+6\left(\binom t2-h-\binom{t-2h}{2}\right)\right).
\]

## Chemins entre les deux parts du reste

Dans un reste biparti de côtés \(a,b\), appelons gardés les
sommets manquant au plus \(x\) voisins d’un côté et au plus
\(y\) de l’autre. On choisit \(b-2x\ge4\) et \(a-2y\ge4\).
Si une part conserve au moins cinq sommets, toute paire
gardée admet les chemins pairs de longueurs 2, 4, 6 et 8.
Deux sommets gardés ne peuvent donc être tous deux doubles
vers un même cycle retiré de longueur au plus neuf.
[Chemins du seuil 45](C13-ORDRE45-COUPES.md#chemins-entre-les-sommets-les-moins-déficitaires)

Supposons que la première part garde au moins
\(\max(6,y+2)\) sommets et que \(b-2x\ge6\). Pour deux
extrémités gardées de parts opposées, il existe un autre
sommet gardé de la première part adjacent à la seconde
extrémité. On relie les deux sommets de la première part
par un chemin pair de 2 à 10 arêtes en choisissant des
voisins communs distincts et en évitant l’autre extrémité.
La dernière arête donne les longueurs impaires de 3 à 11.
Le même critère s’applique en échangeant les parts.

Dans ce cas les sommets gardés qui touchent un cycle retiré
de longueur au plus neuf appartiennent à une seule part.
Sinon l’arc pair entre leurs deux ancres demanderait
justement l’une des longueurs impaires de 3 à 11 pour
compléter le cycle interdit. Le contrôle borne le nombre
de sommets écartés à partir des défauts. Il conserve pour
chaque taille les meilleures bornes obtenues sur les
coupes, et les compare aux bornes à l’intérieur de chaque
part du seuil 45.

## Les sept derniers profils

Le [contrôle entier](verifier-c13-ordre46-couplage.py) laisse
sept profils à quatre pentagones. Le reste a des côtés
\(12+14\) avec 50 à 54 défauts, ou \(13+13\) avec 54 ou
55 défauts. Il a au moins 114 arêtes, soit plus de
\(4\cdot26\). En retirant itérativement les sommets de degré
au plus quatre, il reste un sous-graphe de degré minimal
cinq. Une extrémité d’un plus long chemin de ce biparti
a au moins cinq voisins sur le chemin, tous à des positions
impaires. Le chemin a donc au moins neuf arêtes.

Ses deux fenêtres successives de huit arêtes ont quatre
extrémités distinctes. Dans chaque paire, au plus une
extrémité peut être double vers un même pentagone.
On économise au moins deux attaches par pentagone par
rapport au plafond brut. Les sept profils passent à
382 arêtes ou moins. Le plafond des autres suites est
383, strictement sous 386. Il reste quinze couples,
douze de maille trois et trois de maille cinq aux
ordres 47 à 49.
