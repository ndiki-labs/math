# \(C_{13}\) · Excédent de quatre attaches sur l’oreille

On reprend les [29 profils de l’ordre 49](C13-CLIQUE6-RETOURS-DANS-LE-RESTE.md).
Pour un sommet extérieur à l’oreille de onze arêtes,
ses voisins sur celle-ci sont soit au plus trois,
soit dans l’une des treize dispositions déjà contraintes
par les écarts entre attaches. La même liste vaut pour
une oreille de douze arêtes en remplaçant les indices
de droite par leur distance au bout.

## Deux sommets à quatre attaches ou plus

Notons \(L_i=i\) et \(R_i=p-i\) les positions sur l’oreille.
Le test à deux sommets utilise uniquement \(P\) et leurs
attaches. Il suit trois segments disjoints de \(P\)
dans l’ordre, en les raccordant par ces deux sommets.
Les segments peuvent être parcourus dans les deux sens
ou réduits à un sommet. Une chaîne de longueur entre
six et \(p-1\) entre les bouts de \(P\) est interdite.

Le [vérificateur](verifier-c13-clique6-excedent-attaches.py)
applique ce gabarit aux paires de dispositions.
Les seules paires qui passent sont ci-dessous, où
\(A=\{L_0,L_1,L_2,R_0\}\),
\(B=\{L_0,R_2,R_1,R_0\}\) et
\(C=\{L_0,L_1,R_1,R_0\}\).

| Première disposition | Seconde disposition |
| --- | --- |
| \(A\) | \(A\) |
| \(A\) | \(B\) |
| \(B\) | \(B\) |
| \(C\) | \(C\) |
| \(\{L_0,L_1,L_2,R_1\}\) | \(\{L_0,R_3,R_2,R_1\}\) |
| \(\{L_1,L_2,L_3,R_0\}\) | \(\{L_1,R_2,R_1,R_0\}\) |

La présence d’un sommet à cinq attaches exclut donc
tout autre sommet à quatre attaches ou plus. Avec au
moins trois tels sommets, les deux paires isolées sont
impossibles. La famille restante est soit uniquement
\(C\), soit formée de \(A\) et \(B\).
Trois sommets \(x,y,z\) du type \(C\) donnent
\(L_0,x,R_1,y,L_1,z,R_0\). Trois du type \(A\) donnent
\(L_0,x,L_1,y,L_2,z,R_0\), et le type \(B\) se traite
par réflexion. Ces chaînes ont six arêtes.
Il reste au plus deux sommets de chaque type \(A,B\).
Ainsi, pour \(u\) sommets extérieurs hors du \(K_6\),
la coupe de ces sommets vers \(P\) a au plus
\(3u+4\) arêtes. Le gain de cinq s’ajoute au crédit
de chaque retour qui limite individuellement un sommet
à moins de trois attaches.

## Préserver le nombre de composantes denses

On utilise les mêmes budgets par nombres d’arêtes que
dans le [contrôle précédent](C13-CLIQUE6-RETOURS-DANS-LE-RESTE.md),
en gardant le nombre \(r\) de composantes marquées
denses d’ordre six qui intervient dans
[la coupe du cœur](C13-CLIQUE6-COMPOSANTES-MARQUEES.md).
Le plafond vaut \(2(u-6r)+l_c-6c\) dans un cœur à
\(c>0\) composantes, et \(2(u-6r)-4\) quand le cœur
est vide et \(u-6r\ge4\). Chaque composante dense impose
également au moins douze arêtes marquées.
Ses \(6r\) sommets ont des retours de quatre et cinq
arêtes, donc aucune attache à l’oreille. Sans corde,
leur crédit est de trois chacun, tandis qu’un autre
bout de retour de quatre arêtes coûte au moins une.
Ceci s’additionne au crédit des retours terminés dans
le côté non marqué. On garde le minimum des crédits
pour tout budget total donné.

Les comparaisons excluent 19 des 29 profils. Ils ont
au plus 391 arêtes contre 392 exigées. Il reste dix profils,
avec six à dix multiples dans le reste de l’oreille.
