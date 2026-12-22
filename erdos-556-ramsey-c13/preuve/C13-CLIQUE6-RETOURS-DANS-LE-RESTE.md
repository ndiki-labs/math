# \(C_{13}\) · Retours de deux à quatre arêtes dans le reste de l’oreille

On reprend les [profils à chemins prescrits](C13-CLIQUE6-RESTE-ET-CHEMINS-PRESCRITS.md).
Soient \(P\) l’oreille de longueur \(p=11\) ou 12, \(M\) les
multiples vers le \(K_6\) hors de \(P\), et \(L\) les autres
sommets du reste. Écrivons \(h=|M|\), \(l=|L|\). Les
trois budgets restants sont \(e(M),e(L),e(M,L)\).

## Les positions accessibles sur l’oreille

Un sommet du reste termine un retour de longueur \(j\) s’il
est au bout d’un chemin de longueur \(j\) qui part d’un
multiple et reste hors de \(P\) et du \(K_6\). Si le sommet
voit la position \(i\) de \(P\) et si cette position est reliée
à un bout de \(P\) par un chemin de longueur \(b\) dans
l’oreille, alors \(b+1+j\) ne peut appartenir à \([6,p-1]\).
Les deux ancres dans le \(K_6\) compléteraient une oreille
interdite, les bouts de \(P\) étant incompatibles avec les
multiples externes.

Sans corde, on teste \(b=i,p-i\). Avec une corde \((a,p-c)\),
on ajoute le trajet allant du bout choisi à une extrémité
de la corde, traversant celle-ci puis suivant \(P\) vers
\(i\), dès que les deux segments ne s’intersectent pas.
Pour chaque \(t=a+c\), la comparaison se fait sur \(0\le a\le t\)
et donne les plafonds ci-dessous pour \(j=1,2,3,4\).
Les positions restantes sont considérées même si une autre
corde les interdirait.

| Corde de plus grand \(a+c\) | \(j=1\) | \(j=2\) | \(j=3\) | \(j=4\) |
| --- | ---: | ---: | ---: | ---: |
| Aucune | 6 | 6 | 4 | 2 |
| \(t=0\) | 6 | 4 | 2 | 0 |
| \(t=1\) | 5 | 4 | 1 | 0 |
| \(t=2\) | 6 | 2 | 0 | 0 |
| \(t=3\) | 3 | 1 | 0 | 0 |
| \(t=4\) | 2 | 0 | 0 | 0 |

Pour \(t=4\), le même test avec \(j=0\) donne au plus deux
attaches sur \(P\) par multiple, même sans retour positif.
Les pertes se calculent chacune à partir du budget de trois
attaches par sommet de \(Q=M\cup L\) et de l’excédent global
de neuf déjà acquis. Le vérificateur applique ces plafonds
uniquement lorsqu’ils sont inférieurs à trois.

## Retours terminés dans \(M\)

Écrivons \(a=e(M)\) et \(c=e(M,L)\).
Si \(x\) sommets de \(M\) terminent un retour de longueur
deux, alors \(c\le l\max(1,x)\), car un sommet de \(L\)
qui touche un multiple sans retour ne touche aucun autre
multiple. Dans \(H[M]\), tout sommet qui ne peut commencer
un chemin de longueur deux dans \(H[M]\) est isolé, dans
un \(K_2\) ou le centre d’une étoile. On peut appliquer
le même constat aux sommets sans retour dans \(Q\).
Les étoiles centrées en ces sommets, avec \(y\) feuilles
au total, coûtent \(y\) et leurs feuilles appartiennent
aux \(x\) sommets à retour. Le reste sur ces \(x-y\)
sommets coûte au plus \(\binom{x-y}{2}\), et les
\(K_2\) coûtent au plus \(\lfloor(h-x)/2\rfloor\).
Le maximum de \(y+\binom{x-y}{2}\) sur \([0,x]\) est
\(\max(x,\binom{x}{2})\).

Notons maintenant \(x\) le nombre de multiples terminant
un retour de quatre arêtes. Alors \(x\ne1\), car un
tel retour qui se termine dans \(M\) a ses deux bouts
dans \(M\). Une fois ces \(x\) sommets retirés,
les autres multiples n’ont aucun chemin de quatre
arêtes, donc la borne exacte de Faudree–Schelp s’applique.
Dans leur coupe vers \(L\), deux sommets de \(L\)
n’ont au plus que deux voisins communs restants.
Trois voisins \(u,v,w\) formeraient en effet le retour
\(u-l_1-v-l_2-w\). Pour \(h-x\) sommets restants,
la coupe a au moins \(\max(0,c-xl)\) arêtes. La somme
des binomiaux de leurs degrés vers \(L\) est minimale
pour les degrés les plus égaux et ne peut excéder
\(2\binom l2\). Cela minore \(x\) à partir de \(a,c\).

## Retours terminés dans \(L\)

Pour \(d\ge2\), soit \(D\) le \(d\)-cœur de \(H[L]\).
La suppression des autres sommets coûte au plus
\((d-1)(l-|D|)\). En combinant ce retrait avec
la borne extrémale sur \(H[D]\), on minore \(|D|\)
à partir de \(e(L)\). Si le cœur serait vide, le
plafond est \((d-1)l-\binom d2\).
Lorsque \(c>h(l-|D|)\), un multiple touche un sommet
\(z\) de \(D\). Les voisins dans \(D\) de \(z\)
donnent au moins \(d\) bouts de retours de longueur
deux. En partant de \(z\) puis d’un de ses voisins,
on obtient au moins \(d-1\) bouts de longueur trois.
Pour \(d\ge3\), un préfixe de deux arêtes dans \(D\)
donne au moins \(d-2\) bouts de longueur quatre.
On garde le meilleur crédit à partir de ces trois
planchers, puisque les ensembles peuvent se recouvrir.
On peut ensuite additionner les crédits dans \(M\)
et \(L\).

## Deux côtés du reste dense

Le [contrôle précédent](C13-CLIQUE6-RESTE-ET-CHEMINS-PRESCRITS.md)
obtient parfois un induit biparti dans le reste. Pour
chaque répartition de ses deux côtés, on choisit un
ordre équilibré \(2k\), \(k\ge6\). On retire les sommets
ayant plus de \(\lfloor(k-2)/2\rfloor\) défauts.
S’il reste au moins \(k\) sommets de chaque côté,
tout couple conservé se place dans un biparti
d’ordre \(2k\) et de degré minimal au moins \(k/2+1\).
Le même répertoire de longueurs prescrites s’applique.

Si un multiple \(z\) est conservé, aucun autre sommet
conservé ne voit le \(K_6\). Le côté opposé se traite
comme précédemment. Sur le même côté, un chemin de
dix arêtes dans la coupe, deux attaches à des ancres
distinctes et l’arête entre ces ancres fermeraient
\(C_{13}\). Les deux ancres de \(z\) permettent aussi
de choisir, pour chaque bout de \(P\), une ancre de
\(z\) différente d’une ancre de ce bout. La même
interdiction par chemins prescrits vaut donc autour
des deux bouts, et aucun sommet conservé distinct
de \(z\) ne touche \(P\).
Si seuls des sommets à attache simple sont conservés,
ce dernier gain s’applique également lorsque les deux
bouts de l’oreille portent des attaches multiples.
On retient le minimum entre les cas possibles, puis
le meilleur choix de \(k\) dans chaque répartition.

## Comparaison

Le [contrôle entier](verifier-c13-clique6-retours-reste.py)
combine ces contraintes avec les plafonds antérieurs sur
le reste et avec leur couplage aux chemins prescrits.
Il parcourt les budgets d’arêtes et les effectifs.
À l’ordre 48, les 16 profils restants sont exclus.
À l’ordre 49, les oreilles de douze arêtes sont toutes
exclues, et 29 profils à oreille de onze arêtes restent.
