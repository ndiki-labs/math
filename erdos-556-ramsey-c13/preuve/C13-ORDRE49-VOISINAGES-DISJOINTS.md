# Voisinages disjoints pour les coupes de neuf et dix arêtes

Après les [coupes extrêmes](C13-ORDRE49-COUPES-EXTREMES.md),
22 couples \((D,c)\) restent ouverts sur 13 profils. Le
reste biparti a des parts \(A,B\) de tailles 19 et 20.
Il manque \(D\) arêtes entre ces deux parts. Les pentagones
\(P,Q\) portent \(10+c\) arêtes au total.

Pour \(c=9\) ou \(10\), les
[chemins du noyau](C13-ORDRE49-DEUX-PENTAGONES-ANCRES.md#au-moins-neuf-arêtes-entre-les-pentagones)
relient toute paire d’ancres distinctes par neuf arêtes.
Deux sommets distincts d’une même part ayant chacun au
moins deux attaches peuvent choisir des ancres distinctes.
Un voisin commun dans l’autre part fournirait un chemin
extérieur de deux arêtes. Avec les deux attaches et les
neuf arêtes internes, il ferme un \(C_{13}\).
Dans chaque part, les voisinages des sommets à plusieurs
attaches sont donc deux à deux disjoints.

Si \(u\) sommets de \(A\) ont plusieurs attaches, leurs
lignes donnent au plus 20 arêtes vers \(B\) et coûtent au
moins \(20(u-1)\) défauts. De même, \(v\) tels sommets de
\(B\) coûtent au moins \(19(v-1)\) défauts. On applique
séparément ces coûts, puis on borne les attaches à
\(39+3(u+v)\), car chaque témoin a au plus quatre attaches
au total. Le [contrôle des 22 couples](verifier-c13-49-voisinages-disjoints.py)
donne un plafond maximal de 361 sur les 14 couples de
coupe forte, bien en dessous des 392 arêtes nécessaires.

Il reste huit couples, tous de coupe un, avec
\(D\in\{108,109,110,122,123,124,125,135\}\).
Dans ces profils, les quatre attaches maximales à un
sommet se répartissent en deux par pentagone. Couvrir le
plancher de 392 requiert au moins \(D-77\) incidences
« sommet, pentagone » portant deux attaches. Une seule
arête entre les pentagones ne fournit pas partout le chemin
interne de neuf arêtes utilisé ci-dessus. Ce dernier
raccord demeure ouvert, ainsi que les autres familles de
l’ordre 49.
