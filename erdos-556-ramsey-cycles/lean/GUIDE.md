# Erdős nº 556 · Vérification à partir des sources

Christian Hissibini · NDIKI Labs · Lean 4.34.1 · Erdős nº 556

Pour \(n\ge4\), \(R_3(C_n)\le 4n-3\). Pour \(n\ge5\) impair, \(R_3(C_n)=4n-3\).
La version anglaise (`README.en.md`) décrit la même procédure.

## Refaire la preuve

Vérifier l’empreinte SHA-256 de l’archive reçue auprès de son dépositaire. Décompresser dans un dossier vide. Utiliser un environnement de confiance avec Python 3.11 ou supérieur et Lean 4.34.1 déjà installé. Le programme utilise un verrou POSIX. Choisir un volume local compatible avec les noms de fichiers de Lean, avec de la place pour les objets et les journaux. Aucun paquet Python supplémentaire, objet de preuve, dépôt de travail ou téléchargement par le programme n’est requis. Si Elan est utilisé, installer au préalable la version indiquée dans `lean-toolchain`.

Depuis ce dossier, lancer la commande suivante avec un dossier de sortie neuf, extérieur au dossier des sources.

```sh
python3 -B replay.py --jobs 4 --memory-mib 81920 --build-dir ../verification-556
```

Pour désigner directement le compilateur, ajouter `--lean` suivi du chemin absolu de l’exécutable. Le programme vérifie la version et la révision de Lean et impose un chemin d’import propre. Il lit le graphe avec Lean, reconstruit les modules, vérifie les énoncés, contrôle les axiomes, rejoue les deux modules de conclusion sur les imports reconstruits, puis examine les dépendances des quatre preuves. Il vérifie de nouveau les fichiers avant de conclure.

Exiger une sortie de code zéro et la ligne `SOURCE_PASSED`. Le fichier `run-…/result.json` désigné à la fin du calcul donne les quatre déclarations et les contrôles. Les journaux du même dossier et ceux de `logs/` permettent de retrouver une erreur. Un ancien reçu, un nombre de modules ou la réussite de la lecture des imports ne suffisent pas.

## Étendue du contrôle

| Déclaration | Conclusion |
| --- | --- |
| `Erdos556External.MasterScopeR180.master` | Toute coloration symétrique à trois couleurs sur \(4n-3\) sommets contient un cycle monochromatique simple de longueur exactement \(n\), dès \(n=4\). |
| `Erdos556External.MasterScopeR180.annexA` | Le même résultat pour les arêtes non orientées représentées par des paires dans l’ordre croissant. |
| `Erdos556External.MasterScopeR180.least_order` | Le plus petit ordre existe et vaut au plus \(4n-3\). |
| `Erdos556External.OddEquality.odd_exact` | Pour chaque impair \(n\ge5\), la propriété vaut à \(4n-3\) et échoue à tout ordre inférieur. |

Lire les types dépliés (`Verify556.lean`), les définitions (`src/Erdos556/Statement.lean`), le maître (`src/MasterScopeR180.lean`), la borne inférieure (`src/OddLower556.lean`) et le corollaire (`src/OddExact556.lean`). Les vérifications de type comprennent les impairs 5, 7, 9, 11, 13, 31, 33 et 583. Les preuves de C9 et C11 font partie des sources. Seuls `propext`, `Classical.choice` et `Quot.sound` sont attendus pour chacune des quatre déclarations.

Pour demander en plus au noyau de reconstruire les dépendances des **quatre** déclarations dans un même environnement vide, exécuter la commande ci-dessous après la première. On peut aussi choisir `--full` dès le départ, sans `--resume`.

```sh
python3 -B replay.py --jobs 4 --memory-mib 81920 --build-dir ../verification-556 --resume --full
```

Exiger `SOURCE_AND_FRESH_KERNEL_PASSED`. La dernière étape peut prendre de nombreuses heures sur un cœur. Elle comprend le corollaire impair. Les contrôles historiques séparés du maître et du corollaire ont un périmètre différent.

## Reprise et ressources

- Le nombre de tâches est un maximum. Les modules en attente d’un import restent en file. Chaque processus Lean reçoit `--trust=0 -j1`. Le plafond mémoire borne la somme des limites demandées aux compilations. Prévoir aussi de la mémoire pour le système, les fichiers mappés et les autres travaux. Des modules de C11 demandent une limite allant jusqu’à 65 536 Mio. Réduire le nombre de tâches si nécessaire. La pression mémoire ralentit les nouveaux départs.
- Pour poursuivre sa propre exécution, ajouter `--resume` avec le même dossier. Chaque reprise vérifie l’identité du paquet et du compilateur, les dépendances, les produits et les journaux. Les fichiers déjà contrôlés sont comptés séparément. Utiliser un nouveau dossier pour une reproduction indépendante, un résultat incomplet sans reçu, un dossier endommagé ou des fichiers fournis par un tiers.
- `python3 -B replay.py --integrity-only` compare les fichiers au manifeste. `python3 -B replay.py --check-imports --build-dir ../imports-556` demande en plus à Lean de lire les en-têtes. Ces deux diagnostics s’arrêtent avant la preuve.
- Le programme exécute des sources Lean, notamment des tactiques. Examiner le paquet et son origine avant de le lancer. L’empreinte du manifeste interne permet de reconnaître le contenu. Comparer aussi l’empreinte externe de l’archive.

Les dépendances (`reference/README.md`) sont livrées sous forme de sources. Les licences des dépendances figurent dans `licenses/`. Les commentaires de travail de certaines sources décrivent des étapes antérieures. Les quatre conclusions à vérifier figurent dans `Verify556.lean`.
