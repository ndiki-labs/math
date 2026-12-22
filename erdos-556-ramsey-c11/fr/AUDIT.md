# Audit de la preuve de $R_3(C_{11})=41$

**Christian Hissibini · NDIKI Labs**<br>
*Manuscrit de travail pour relecture · 1er décembre 2026*

## Dépendances mathématiques

| Déduction | Hypothèses et vérifications |
| --- | --- |
| Borne inférieure | Coloriage en quatre blocs de dix. [Construction](MANUSCRIT.pdf) |
| $\alpha(G_c)\le16$ | Borne bicolore de Bondy et Erdős, théorème 2 de Nikiforov et Schelp aux ordres 18 et 17, puis les huit vérifications d’attaches. [Guide](GUIDE.md#borne-dindépendance) |
| Plus grand bloc d’ordre 40 ou 41 | Borne de Füredi et Gunderson, Kopylov et budget par blocs. Les certificats des ordres 33 à 39 traitent les transitions et les restes courts. [Guide](GUIDE.md#blocs-denses-et-chemins-prescrits) |
| Absence de $K_{5,5}$ induit | Exclusion globale des grands noyaux, deux lemmes à l’ordre 40, pivot et couplage final des rectangles à l’ordre 41. [Lemmes](LEMMAS.md) · [Certificat de l’ordre 41](../proof/evidence/block41-k55-certificate.json) |
| Nombre de clique au plus sept | Exclusion de $K_9$ au pivot et calcul sur les familles d’oreilles de $K_8$. [Certificat](../proof/evidence/block40-41-k8-certificate.json) |
| Réduction héréditaire | Cas de base à 20, sommes de degrés bipartis, séparateurs et théorème 1.7 de Brandt, Faudree et Goddard. [Certificat](../proof/evidence/block40-41-pivot-certificate.json) |
| Exclusion du graphe minimal | Théorème 1.8 aux ordres 29 et 32 sans triangle. Vérifications des mailles aux autres ordres et des cliques aux douze ordres restants. [Mailles](GUIDE.md#graphes-minimaux-sans-triangle) · [Cliques](GUIDE.md#cliques-dans-le-graphe-minimal) |

## Ordres 29 et 32

La réduction héréditaire traite les deux cas avec pentagone.
Si le graphe minimal $H$ est sans triangle, il est non
biparti, distinct de $C_5$ par son ordre, et
$\delta(H)\ge T(n)-T(n-1)+1$. La borne d’indépendance
est $\alpha(H)\le16$.

| $n$ | $T(n-1)$ | $T(n)$ | Minorant de $\delta(H)$ | Minorant de $\min\{2(n-\alpha(H)),n\}$ |
| ---: | ---: | ---: | ---: | ---: |
| 29 | 163 | 172 | 10 | 26 |
| 32 | 191 | 201 | 11 | 32 |

Les deux minorants de degré sont strictement supérieurs
à $n/3$. Le théorème 1.8 garantit toutes les longueurs de
cycle de 4 à la circonférence, donc la longueur 11. Les deux
lignes du pivot portent la mention
`triangle_free_excluded_by_brandt: true`.
Le certificat des pentagones traite les dix autres ordres,
30 et 33 à 41. Les cas avec triangle aux ordres 29 et 32
figurent dans les vérifications sur les cliques.
[Théorème 1.8 de Brandt, Faudree et Goddard](https://people.computing.clemson.edu/~goddard/papers/weakpanFinal.pdf#page=5)
· [Table du pivot](../proof/evidence/block40-41-pivot-certificate.json)
· [Certificat des pentagones](../proof/evidence/minimal-odd-girth5-certificate.json)

## Théorèmes externes aux étapes principales

| Résultat | Hypothèses et application |
| --- | --- |
| Bondy et Erdős, cycles impairs en deux couleurs | La borne exacte $R(C_{11},C_{11})=21$ s’applique à un stable rouge de taille 21, dont toutes les arêtes sont bleues ou vertes. [Article](https://www.renyi.hu/~p_erdos/1973-22.pdf) |
| Nikiforov et Schelp, théorème 2 | À longueur 11, prendre $\beta=4/11$ ou $5/11$. Les coloriages bicolores aux ordres 18 et 17 évitent le $C_{11}$ dans les deux couleurs et $0<\beta\le\lfloor11/2\rfloor/11$. [Version intégrale](https://arxiv.org/pdf/math/0602627) |
| Füredi et Gunderson, théorème 1 | La fonction extrémale s’applique aux graphes sans $C_{11}$ comme sous-graphe, avec $k=5$ dans $C_{2k+1}$. La valeur est $\lfloor n^2/4\rfloor$ à partir de l’ordre 18 et suit les cas finis distincts aux ordres inférieurs. [Texte original](https://arxiv.org/pdf/1310.6766) |
| Erdős–Gallai et Kopylov | Plus de $5(n-1)$ arêtes garantissent un cycle de longueur au moins onze. Kopylov s’applique à chaque bloc 2-connexe d’ordre au moins onze dont la circonférence est au plus dix. [Erdős–Gallai](https://doi.org/10.1007/BF02024498) · [Kopylov](https://www.mathnet.ru/eng/dan40958) |
| Füredi, Kostochka, Luo et Verstraëte, théorème 2.2 | Pour les blocs courts de la réduction à l’ordre 39, prendre $k=11$ et $t=5$. À l’ordre $s\ge11$, le théorème donne le plafond $\max(4s-7,3s+4)$ ou l’inclusion dans $H_{s,11,2}$ ou $H_{s,11,5}$. La réduction utilise ce résultat pour $s\ge14$. [Théorème 2.2](https://arxiv.org/pdf/1704.02866v1#page=3) |
| Dirac | Le reste court à 16 sommets de la réduction à l’ordre 39 est étudié dans le cas d’un bloc unique. Un degré minimal d’au moins six impliquerait une circonférence d’au moins $\min(16,12)=12$ par 2-connexité. [Article](https://doi.org/10.1112/plms/s3-2.1.69) |
| Brandt | Un graphe non biparti de plus de $\lfloor(n-1)^2/4\rfloor+1$ arêtes contient toutes les longueurs de trois à sa circonférence. Pour le bloc d’ordre 31, 228 dépasse le seuil de 226. La circonférence est contrôlée séparément. [Article](https://doi.org/10.1016/S0166-218X(97)00032-2) |
| Brandt, Faudree et Goddard, théorèmes 1.7 et 1.8 | Le théorème 1.7 s’applique à un graphe non biparti de degré minimal au moins $(n+2)/3$ et la circonférence est déjà au moins onze. Pour le théorème 1.8 aux ordres 29 et 32, le graphe est non biparti, sans triangle et distinct de $C_5$, avec $\delta>n/3$. [Article](https://doi.org/10.1002/%28SICI%291097-0118%28199803%2927%3A3%3C141%3A%3AAID-JGT3%3E3.0.CO%3B2-O) |

## Dépendances du pivot à l’ordre 40

Les deux lemmes donnent les plafonds bipartis D(m) − 1 et excluent
le K₆,₆. Le module de support utilise les budgets des noyaux denses de
l’ordre 38. Le vérificateur du pivot recalcule ces budgets. Celui de
maille impaire cinq réemploie les fonctions de chemins et les listes
de degrés. [Deux lemmes](LEMMAS.md) · [Support](../proof/evidence/block40_support.py)

## Portée des vérifications

Les 33 sorties de référence de la preuve principale ont été reproduites
octet par octet. Le dossier contient les sources de vérification et
leurs empreintes SHA-256. La relecture porte aussi sur les réductions
écrites, la couverture des cas et les hypothèses des théorèmes cités.
[Index](../proof/certificates.json) · [Instructions](README.md)

## Audit Lean 4

Lean 4.34.1 établit `RamseyC11.ramseyNumber41`, de type
`RamseyC11.IsRamseyNumber 41`. La définition quantifie sur les
coloriages symétriques à trois couleurs. Le témoin contient onze
sommets distincts et le successeur modulo onze ferme le cycle.
La minimalité exclut la propriété de Ramsey à chaque ordre inférieur.
[Énoncé](../lean-consolidated/RamseyC11/LowerBound/Part01.lean#L235) · [Théorème](../lean-consolidated/RamseyC11.lean#L256)

Les modules `TriangleSevenEar.lean` et `TriangleEightEar.lean`
certifient les deux dernières exclusions utilisées dans
`TriangleExclusion.lean`. Le théorème utilise les trois axiomes
standards `propext`, `Classical.choice` et `Quot.sound`.
La trace native enregistre 34 rejeux positifs dans le noyau, dont le
verdict final reçu par Episteme-R. La relecture mathématique
indépendante reste à mener. Erdős nº 556 reste ouvert dans le cas général.
