# Audit de la preuve de \(R_3(C_{13})=49\)

Lire d'abord la [preuve d'assemblage](PREUVE.md). Les pièces dans le dossier *preuve* conservent les octets des notes et des contrôles historiques. Leurs annonces de sous-buts ouverts décrivent le stade auquel elles ont été écrites. Les tableaux ci-dessous indiquent les fermetures qui complètent ces étapes.

## Dépendances

| Étape | Entrée | Conclusion |
| --- | --- | --- |
| Témoin | Quatre classes de 12 sommets | Un 3-coloriage de \(K_{48}\) évite \(C_{13}\) |
| Stabilité | Contre-exemple sur \(K_{49}\) | \(\alpha\le20\) dans chaque couleur |
| Blocs | Stabilité et 392 arêtes dans une couleur | Un plus grand bloc d'ordre 36 à 49 avec les planchers calculés |
| Petits ordres et bipartition | Bloc dense et couleurs complémentaires | Bloc non biparti d'ordre 38 à 49 |
| Mailles | Bloc non biparti et \(C_{13}\) absent | Maille impaire 3 |
| Cliques | Maille 3 et budget du bloc | Toutes les tailles de clique de 3 à 12 sont exclues |
| Conclusion | Témoin sur \(K_{48}\) et absence de contre-exemple sur \(K_{49}\) | \(R_3(C_{13})=49\) |

Les flèches suivent l'ordre du tableau. La borne inférieure est indépendante des six exclusions de la borne supérieure.

## Mailles impaires

| Maille | Fermeture |
| --- | --- |
| 13 et au-delà | [Absence et plafond des attaches](preuve/C13-DENSE-BLOCK.md) |
| 11 | [Budget initial](preuve/IMPAIRS-BLOC2-GAINS-STRUCTURELS.md#mailles-impaires-dans-le-bloc-de-c_13), [ordres 46–47](preuve/IMPAIRS-BORDS-RESTE-COURT-ET-ATTACHES.md#deux-attaches-au-plus-court-cycle-impair-de-c_13), [ordres 48–49](preuve/C13-MAILLE11-BLOC-COUVRANT.md) |
| 9 | [Budget initial](preuve/IMPAIRS-BLOC2-GAINS-STRUCTURELS.md#mailles-impaires-dans-le-bloc-de-c_13), [ordres 44–48](preuve/C13-MAILLE11-BLOC-COUVRANT.md#exclure-les-ordres-44-à-47-à-la-maille-9), [ordre 49](preuve/C13-MAILLE9-ORDRE49.md) |
| 7 et 5 jusqu'à 40 | [Coupes après retrait d'un cycle](preuve/C13-MAILLES7-5-COUPES.md) |
| 5 à 41–42 | [Retours bipartis](preuve/C13-PENTAGONES-41-42-ET-CLIQUES.md) |
| 5 à 43–45 | [Ordre 43](preuve/C13-ORDRE43-ET-ANCRES-K9.md), [ordre 44](preuve/C13-ORDRE44-CHEMINS.md), [ordre 45](preuve/C13-ORDRE45-COUPES.md) |
| 5 à 46–48 | [Ordre 46](preuve/C13-ORDRE46-COUPLAGE.md), [ordre 47](preuve/C13-ORDRE47-COUPLAGE.md), [ordre 48](preuve/C13-ORDRE48-CHEMINS-PRESCRITS.md) |
| 5 à 49 | [Deux pentagones](preuve/C13-ORDRE49-COUPES-ET-FENETRES.md), [quatre pentagones](preuve/C13-ORDRE49-QUATRE-PENTAGONES.md), [trois pentagones et fermeture](preuve/C13-ORDRE49-TROIS-PENTAGONES-FENETRES.md) |

## Cliques

Les [plafonds des grandes cliques](preuve/C13-PENTAGONES-41-42-ET-CLIQUES.md#exclure-une-clique-bleue-de-taille-12) commencent à 12. Les raccords ferment successivement [11](preuve/C13-CLIQUE11-ET-PENTAGONE.md), [10](preuve/C13-CLIQUE10-ET-CYCLES-DISJOINTS.md), [9](preuve/C13-CLIQUE9-COUPE-ET-OREILLES.md), [8](preuve/C13-CLIQUE8-OREILLES-ET-ATTACHES-TRIPLES.md), [7](preuve/C13-CLIQUE7-OREILLES-ET-COEUR-BIPARTI.md) et [6](preuve/C13-CLIQUE6-DERNIERE-COUPE.md). La [réduction par oreilles longues](preuve/C13-PETITES-CLIQUES-OREILLES-LONGUES.md) sert aux trois tailles suivantes.

| Ordre | Fermeture pour \(\omega\in\{3,4,5\}\) |
| --- | --- |
| 38–41 | [Plafonds des attaches et du cœur](preuve/C13-PETITES-CLIQUES-ATTACHES-ET-COEUR.md) |
| 42 | [Retours couplés](preuve/C13-PETITES-CLIQUES-RETOURS-COUPLES.md) |
| 43 | [Triangle et \(K_4\)](preuve/C13-PETITES-CLIQUES-RETOURS-COUPLES.md), [\(K_5\)](preuve/C13-K5-ORDRE43-COLONNES.md) |
| 44 | [Ancrages communs](preuve/C13-ORDRE44-ANCRAGES-COMMUNS.md) |
| 45 | [Triangle](preuve/C13-K3-ORDRE45-MARQUES-ET-TURAN.md), [\(K_4\)](preuve/C13-K4-ORDRE45-TROIS-COMPOSANTES.md), [\(K_5\)](preuve/C13-K5-ORDRE45-COEUR-VIDE.md) |
| 46 | [Triangle](preuve/C13-ORDRE46-INCIDENCES-PAR-NIVEAUX.md), [\(K_4\) et \(K_5\)](preuve/C13-ORDRE46-CLIQUES4-ET5.md) |
| 47 | [Triangle](preuve/C13-ORDRE47-RETOURS-ET-COLONNES.md), [\(K_4\) et \(K_5\)](preuve/C13-ORDRE47-PETITES-CLIQUES-CONTACTS-ET-CORDES.md) |
| 48 | [Plafonds des budgets](preuve/C13-ORDRES48-49-BUDGETS.md), [derniers triangles](preuve/C13-ORDRE48-TRIANGLE-ORDRE49-K5-RETOURS.md) |
| 49 | [Registre des 171 profils](certificat-exact.json), [derniers plafonds](DERNIERS-PROFILS.md) |

À l'ordre 47, on suit le certificat qui compte les arêtes du chemin dans le reste extérieur à la clique. À l'ordre 49, chaque étape du registre soustrait des profils effectivement présents et contrôle que les profils transmis sont exactement les profils conservés.

## Théorèmes utilisés dans la réduction

| Résultat | Hypothèses contrôlées dans le dossier |
| --- | --- |
| Nikiforov–Schelp | Bicoloriage complet sur un stable de la troisième couleur, absence des cycles impairs de la longueur prescrite. Les paramètres utilisés sur 22 et 21 sommets sont respectivement \(4/13\) et \(5/13\). Les deux paramètres sont au plus \(6/13\). Voir les applications exactes dans les notes de stabilité et de pontage. |
| Füredi–Gunderson | Graphe simple sans \(C_{13}\). La branche parabolique commence à 22 sommets. |
| Kopylov et stabilité de Füredi–Kostochka–Luo–Verstraëte | Bloc 2-connexe et circonférence strictement inférieure à la longueur testée. Les exceptions à 18 et 19 sommets se traitent par les modèles \(H_{s,13,2}\) et \(H_{s,13,6}\). |
| Brandt | Graphe non biparti. Le plafond s'applique lorsque le graphe a un cycle de longueur au moins 13 et qu'une densité au-dessus du seuil forcerait les longueurs intermédiaires. Le cas d'égalité d'ordre 37 a son propre raccord. |
| Fan | Utilisé sur un bloc 2-connexe avec deux terminaux distincts, après ajout des chemins vers les ancres de la clique. Les ponts sont comptés directement. |


## Portée de la sélection

Les tableaux ci-dessus reproduisent le routage scientifique du gel. Ils ne constituent pas une validation nouvelle de tous les lemmes. Cette préparation exclut les reçus et traces d’assemblage privés. Le rejeu ne certifie que les calculs indiqués dans le README anglais. Les autres implications de graphe demandent une relecture distincte.

## Revue ciblée s2

Les réductions initiales font l’objet d’une [revue bornée EN](review/INITIAL-REDUCTIONS.md) et [FR](fr/REDUCTIONS-INITIALES.md). Les paramètres, budgets, témoins de cordes et marges de chemins prescrits ont été contrôlés indépendamment. La carte de couverture ci-dessus reste celle du gel ; la revue s2 ne clôt pas toutes les implications C13.
