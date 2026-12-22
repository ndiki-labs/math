# C₁₃ · Hauts supports du triangle à l’ordre 49

On reprend les 19 profils d’oreille de onze arêtes. Le bloc
doit porter au moins 392 arêtes. Les deux parts du reste
biparti nettoyé admettent les chemins pairs de longueurs
2 à 10 sur une part et les chemins impairs de longueurs
3 à 11 entre les parts.
[Réduction précédente](C13-ORDRE49-MARQUE-FIXEE.md)

## Deux sommets à trois attaches

Supposons que le plafond de paire sur deux supports
simples soit au plus six, sur une part donnée ou entre
les deux parts. Si les deux supports ont chacun au moins
trois attaches, ils ont donc exactement trois attaches.
Le contrôle des supports sur le motif fixe vérifie si une
telle paire peut éviter les chemins complémentaires.
Lorsqu’il n’en existe aucune, il ne peut y avoir deux
sommets simples à trois attaches ou plus sur une même
part, ou un tel sommet dans chacune des deux parts, selon
la parité du contrôle.

Si les plafonds de paire valent tous au plus six, un
rectangle de deux sommets simples par part ne peut dépasser
dix attaches qu’avec trois supports de taille trois et le
quatrième de taille deux ou trois. En effet, un support de
taille quatre ou plus oblige les trois autres à ne pas
dépasser six moins sa taille. Le contrôle des quatre
supports teste les deux derniers cas. Lorsqu’il les exclut,
on additionne la borne de dix sur les rectangles et on
obtient au plus $3\max(x,y)+2\min(x,y)$ sur $x,y\ge 2$
sommets simples. Ce calcul utilise aussi le plafond de
trois attaches en moyenne sur une même part.

## Compter les attaches du sommet de plus haut niveau

Soient $t_x,t_y$ les nombres d’attaches des sommets
simples les mieux attachés sur les deux parts. Si un
sommet d’une part porte $t_x$ attaches, tout autre
sommet de cette part en porte au plus $c_{\mathrm{pair}}-t_x$,
où $c_{\mathrm{pair}}$ est le plafond pair. Quand la paire de
supports à trois attaches est impossible sur cette part,
tout autre sommet en porte au plus deux dès $t_x\ge 3$.
On applique ces mêmes restrictions à l’autre part.
Les deux sommets choisis doivent aussi respecter le
plafond impair.

On traite ensuite la présence de marques dans la coupe
nettoyée. Les deux plafonds de retour peuvent exclure la
présence de plusieurs marques. S’il en reste exactement
une et qu’elle porte $d$ attaches, le nombre d’attaches
de chaque sommet simple est borné par le plafond de
paire mixte moins $d$, avec le plafond pair du côté de
la marque et le plafond impair du côté opposé.
On maximise sur la valeur de $d$ au lieu de compter
ses attaches et celles des autres sommets indépendamment.

Chaque inégalité s’applique aux supports d’attaches sur
un motif fixé. Le [vérificateur](verifier-c13-ordre49-triangle-supports.py)
rejoue les budgets avec ces nouvelles bornes. Il teste
aussi jusqu’à cinq contacts entre le triangle et l’oreille
dans les branches où le premier plafond ne tranche pas.

## Résultat

Le [certificat](certificat-c13-ordre49-triangle-hauts-supports.json)
écarte les seize profils à trois jusqu’à dix-huit marques, avec
au plus 391 arêtes. Il conserve les trois profils à zéro, une ou
deux marques, chacun à oreille de onze arêtes.
