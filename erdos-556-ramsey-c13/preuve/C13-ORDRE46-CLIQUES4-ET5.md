# C₁₃ · Fermeture de K₄ et K₅ à l’ordre 46

Le [budget à cœur vide](C13-ORDRE46-COUPE-COEUR-VIDE.md)
laisse un profil \(K_4\) à 16 marques et trois profils
\(K_5\) à 15, 16 ou 24 marques. L’oreille a 11 arêtes dans
les quatre cas.

## Plafond des induits du reste

Dans un induit sans \(C_{13}\) d’ordre \(s\), si le nombre
d’arêtes dépasse \(\lfloor s^2/4\rfloor\), le graphe contient
un triangle par Mantel et passe aussi le seuil de Brandt.
Il est faiblement pancyclique et sa circonférence est donc au
plus 12. Pour chaque bloc, on borne alors ses arêtes par
le minimum du plafond de Turán et du plafond de Kopylov
à circonférence au plus 12. On somme sur les blocs en
chargeant chaque bloc sur \(|B|-1\) sommets. Le maximum
de ce budget et du plafond biparti donne une borne
pour tout induit du reste.
[Brandt, dans Brandt–Faudree–Goddard](https://people.computing.clemson.edu/~goddard/papers/weakpanFinal.pdf) · [Kopylov, énoncé dans Füredi–Kostochka–Luo–Verstraëte](https://arxiv.org/abs/1704.02866)

## Profil K₅ à 24 marques

Si le graphe des 24 marques compte au moins 65 arêtes,
le budget des composantes force sa connexité. Il n’a
aucun chemin de sept arêtes. En lui ajoutant un sommet
universel, on obtient un graphe 2-connexe sur 25 sommets
sans cycle d’ordre au moins neuf, avec au moins 89 arêtes.
Le seuil de stabilité de Füredi–Kostochka–Luo–Verstraëte
vaut 72. Le modèle \(H_{25,9,2}\) compte seulement 57
arêtes. Le graphe est donc un sous-graphe de
\(H_{25,9,4}=K_4\vee\overline K_{21}\).
Le sommet universel appartient à la clique. Après retrait,
les marques forment un sous-graphe de
\(K_3\vee\overline K_{21}\), à au plus un défaut.
[Füredi–Kostochka–Luo–Verstraëte, théorème 2.2](https://arxiv.org/abs/1704.02866)

Un sommet non marqué ne peut voir deux marques du stable
de 21 sommets. De la seconde marque, on peut toujours
partir par un chemin de cinq arêtes dans le joint, avec
les trois sommets de la clique et deux marques supplémentaires
du stable, tout en évitant la première marque. Les deux
arêtes du sommet non marqué prolongeraient ce chemin
à sept arêtes entre deux marques. Le plafond de la coupe
est donc de quatre attaches par sommet non marqué dans
ce cas.

Le [contrôle](verifier-c13-ordre46-cliques4-et5.py) applique
ces deux bornes à tous les motifs des quatre profils.
Les deux branches \(K_4\) et \(K_5\) à l’ordre 46 sont
fermées. Il reste à cet ordre les 39 profils du triangle.
