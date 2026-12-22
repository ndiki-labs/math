# C₁₃ · Cordes fixées du triangle à l’ordre 45

On reprend les 29 profils du [rejeu du triangle](C13-K3-ORDRE45-COEUR-ET-ANCRES.md).
On travaille avec une plus courte longue oreille \(P\) de longueur
\(p\in\{11,12,13\}\) et des extrémités qui s’attachent à deux ancres
distinctes du triangle. Tout chemin sur les sommets de \(P\) qui
relie ses extrémités et mesure de neuf à \(p-1\) arêtes
contredirait sa minimalité.

On fixe une corde de saut maximal lorsqu’il y en a une.
Pour une corde candidate seule ou avec la corde fixée,
on teste les trajets constitués de segments disjoints de \(P\)
et des cordes parcourues dans les orientations possibles.
Un trajet interdit entre les extrémités supprime la candidate.
Un trajet de douze arêtes entre les bouts de l’autre corde
supprime aussi la coexistence car il se ferme en \(C_{13}\).
Le même test rend certaines paires de cordes restantes
incompatibles. Chaque paire disjointe retirée du compte
économise au moins une corde.

Le [vérificateur](verifier-c13-k3-ordre45-cordes-fixees.py)
rejoue les budgets des 29 profils avec ce plafond.
Il traite les positions de la corde et des ancres, les effectifs
et les budgets d’arêtes. Six profils donnent au plus 381
arêtes pour un plancher de 382.

| Longueur de l’oreille | Marques écartées | Effectifs encore ouverts |
| --- | --- | --- |
| 11 | 15 | 0–14 et 20–25 |
| 12 | 0–3 | Aucun |
| 13 | 2 | 0–1 |

Il reste 23 profils du triangle à cet ordre.
