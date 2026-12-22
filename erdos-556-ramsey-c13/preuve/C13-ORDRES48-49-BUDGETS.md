# C₁₃ · Budgets des petites cliques aux ordres 48 et 49

Les blocs ont au moins 391 arêtes à l’ordre 48 et 392 à
l’ordre 49. On reprend les [petites cliques avec oreille longue](C13-PETITES-CLIQUES-OREILLES-LONGUES.md),
après les exclusions sans triangle et celles des grandes cliques.
Le [calcul du triangle](verifier-c13-ordre47-retours-et-colonnes.py)
et le [calcul des cliques de taille quatre et cinq](verifier-c13-petites-cliques-contacts-et-cordes.py)
s’appliquent avec l’ordre et le plancher correspondants.

## Reste biparti à chemins prescrits

Pour une coupe du reste de taille \(s\) et de plancher \(E\),
on exclut la circonférence courte quand \(E\) dépasse le plafond
de Woodall raffiné par blocs, Turán et Kopylov. Au seuil strict de
Brandt, le reste est alors biparti puisqu’un reste non biparti
aurait tous les cycles entre sa maille et sa circonférence, dont
\(C_{13}\). En dessous de ce seuil, on sépare deux cas. À
degré minimal au moins \(d=\lceil(s+2)/3\rceil\), toute séparation
avec zéro ou un sommet commun aurait deux côtés d’ordre au moins
\(d+1\). La somme des deux plafonds héréditaires les exclut aux
marches retenues. Le graphe est donc 2-connexe. La pancyclicité faible
de Brandt–Faudree–Goddard et la circonférence au moins \(2d\)
par Dirac rendent encore le reste biparti. Si le degré minimal
est inférieur à \(d\), on retire un sommet en perdant au plus
\(d-1\) arêtes et on recommence. Le contrôle conserve toutes
les marches où le côté biparti peut être obtenu.
[Retrait et chemins prescrits](C13-CLIQUE6-RESTE-ET-CHEMINS-PRESCRITS.md)
· [Brandt–Faudree–Goddard](https://people.computing.clemson.edu/~goddard/papers/weakpanFinal.pdf)

Dans un biparti de côtés \(a,b\), le nombre de défauts
est au plus \(D=ab-E\). Pour \(k\ge6\), conservons les
sommets à au plus \(\lfloor(k-2)/2\rfloor\) défauts,
si chaque côté en contient au moins \(k\). Deux extrémités
conservées appartiennent alors à une coupe équilibrée de taille
\(k+k\) dont le degré minimal est au moins \(k/2+1\). On
dispose des chemins pairs de 2 à 10 arêtes sur une même part
et impairs de 3 à 11 entre les parts. Le calcul additionne
les contraintes sur les paires d’extrémités. Pour des parts
nettoyées de tailles \(u,v\) et de sommes d’attaches \(A,B\),
cette addition donne \(vA+uB\) majoré par la somme des plafonds
de paires. Il tient compte séparément des marques sur les
deux parts et des sommets retirés.
[Du–Faudree–Lehel–Yoshimoto](https://doi.org/10.1016/j.disc.2017.08.024)

## Cas à l’égalité et voisins de degré un

Soit \(W_t\) l’ensemble des sommets du reste à au moins \(t\)
attaches vers le motif. La somme des tailles des \(W_t\) est le
nombre total d’attaches. Pour un niveau bas \(s\) dont le plafond
est tout le reste, s’il manque au moins trois sommets dans
\(W_s\), la somme perd directement trois unités. Sinon on retire
les \(j\le2\) sommets hors de \(W_s\). On déduit au plus
\(j(n-j)+\binom j2\) arêtes. Dans le reste ainsi obtenu, les
sommets ont tous au moins \(s\) attaches.

Si, pour un niveau plus élevé \(t\), les plafonds sur les paires
aux bouts d’un chemin de deux arêtes sont tous strictement
inférieurs à \(t+s\) pour les classes présentes, chaque voisin
d’un sommet de \(W_t\) a degré un dans le reste nettoyé. Les
arêtes internes à \(W_t\) forment un couplage, et les voisins
externes sont des feuilles disjointes. Pour \(w=|W_t|\) et
\(\ell\) feuilles externes, le reste nettoyé d’ordre \(n'\)
a donc au plus
\[
F(n'-w-\ell)+\ell+\lfloor w/2\rfloor
\]
arêtes, où \(F\) est le plafond héréditaire. Cela borne \(w\)
pour chaque nombre d’arêtes du reste et s’ajoute aux autres
plafonds par niveau. Le calcul vérifie les deux derniers
profils de \(K_4\) à l’ordre 48 avec cette contrainte.

## Profils restant à exclure

| Ordre | Clique maximale | Profils écartés | Profils ouverts |
| --- | --- | ---: | ---: |
| 48 | 3 | 87 | 65 |
| 48 | 4 | 134 | 0 |
| 48 | 5 | 119 | 0 |
| 49 | 3 | 57 | 127 |
| 49 | 4 | 131 | 35 |
| 49 | 5 | 142 | 9 |

Les plafonds des profils écartés sont de 390 arêtes à l’ordre 48
et de 391 à l’ordre 49. À 48, seules les petites cliques de
taille trois restent ouvertes. À 49, les trois tailles restent
à traiter. Le [vérificateur](verifier-c13-ordres48-49-budgets.py)
rejoue chaque taille avec l’ordre indiqué. Le
[certificat](certificat-c13-ordres48-49-budgets.json) donne les
profils écartés et ouverts, par longueur d’oreille et nombre de marques.
