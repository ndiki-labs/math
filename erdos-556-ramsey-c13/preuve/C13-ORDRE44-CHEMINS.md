# Exclure la maille cinq à l’ordre 44

On reprend le [dossier des pentagones](C13-PENTAGONES-ORDRE44.md).
À l’ordre 44, le bloc de maille impaire cinq devrait avoir au
moins 377 arêtes. Après retrait successif de plus courts cycles
impairs, il reste trois à six pentagones retirés et un graphe
biparti \(L\), de côtés \(A,B\).

## Deux doubles attaches suffisent

Vers un pentagone fixé, les deux ancres d’un sommet doublement
attaché sont non consécutives. Pour deux sommets doublement
attachés, on peut choisir une ancre de chacun à distance deux
sur le pentagone. En effet, l’intersection des deux voisinages
fermés des ancres du premier sommet a taille un. Elle ne peut
contenir les deux ancres du second. L’arc complémentaire entre
les ancres choisies a longueur trois. Un chemin de huit arêtes
entre les deux sommets dans \(L\) ferme donc \(C_{13}\) avec
l’arc et les deux attaches.

Pour un côté de taille \(a\) face à une part de taille \(b\),
gardons les sommets qui manquent au plus \(\lfloor(b-4)/2\rfloor\)
voisins. Deux sommets gardés partagent au moins quatre voisins
dans l’autre part. S’il y a au moins cinq sommets gardés, tous
les couples gardés se relient en huit arêtes. On choisit cinq
sommets, incluant les deux extrémités, puis quatre voisins communs
distincts, un par paire successive. Au plus un sommet gardé
peut donc avoir deux attaches à chaque pentagone. On applique
ce compte aux deux côtés.

Si \(p,q\) sont les nombres de sommets écartés, les défauts
incidents à ces ensembles peuvent se recouper sur au plus
\(pq\) paires. Le [contrôle entier](verifier-c13-ordre44-chemins.py)
couple ce crédit au budget des coupes entre les pentagones.
Les plafonds pour trois et quatre pentagones sont 346 et 347.

## Les deux derniers restes

**Cinq pentagones.** Le seul profil au budget a des côtés
\(9+10\), avec 20 défauts, tous incidents aux cinq sommets
écartés du côté de taille neuf. Chacun manque exactement quatre
voisins. Les quatre autres sommets du côté voient toute la part
opposée. Toute paire parmi les quatre se relie en huit arêtes,
en utilisant les deux autres et un cinquième sommet à six
voisins. Chaque paire successive partage au moins six voisins.
Cela économise trois attaches par pentagone par rapport au
plafond de 377, soit un nouveau plafond de 362 dans ce profil.

**Six pentagones.** Les seuls profils au budget ont des côtés
\(7+7\) et au plus huit défauts. Sur une part, les cinq sommets
qui manquent le moins de voisins en manquent chacun au plus
deux, et l’un en manque au plus un. Ordonnons ces cinq sommets
avec ce dernier en bout. Les quatre ensembles de voisins
communs des paires successives ont au moins trois éléments
chacun et le premier en a au moins quatre. On choisit d’abord
un voisin de chacun des trois autres ensembles, puis le
dernier voisin dans le premier. Le chemin de huit arêtes ainsi
obtenu économise une attache par pentagone. Le plafond passe
de 379 à 373.

Les quatre plafonds sont strictement inférieurs à 377.
Le couple \((44,5)\) est donc exclu. Il reste les douze
couples de maille trois et les cinq ordres 45 à 49 de maille cinq.
