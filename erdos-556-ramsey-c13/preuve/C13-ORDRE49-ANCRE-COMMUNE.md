# C₁₃ · Ancre commune et sommets auxiliaires à l’ordre 49

On reprend le bloc d’ordre 49, avec au moins 392 arêtes,
une clique maximale de trois sommets et une plus courte
oreille longue de onze arêtes hors du triangle. Il reste deux
profils selon que zéro ou un sommet du reste voit au moins
deux sommets du triangle.
[Profils initiaux](certificat-c13-ordre49-triangle-cordes-jointes.json)

## Chemins prescrits dans la coupe bipartie

Soient $A,B$ les deux parts d’un induit biparti obtenu par
le retrait précédent, de tailles $a,b$. Il manque au plus
$D=ab-e_{\min}$ arêtes. La borne d’indépendance donne
$a,b\le 20$. Dans $A$, on peut choisir au moins six
auxiliaires à au plus $u_A=\lfloor D/(a-5)\rfloor$ défauts
quand $a\ge 6$. En effet, le nombre de sommets à plus de
$u_A$ défauts est au plus $\lfloor D/(u_A+1)\rfloor$.
Le calcul symétrique fournit $u_B$ et les auxiliaires de $B$.

On conserve des extrémités de $A$ à au plus $d_A$ défauts,
avec $d_A\ge u_A$, et leurs homologues de $B$.
Deux extrémités conservées dans $A$ ont au moins
$b-\min(2d_A,D)$ voisins communs. Ce nombre suffit pour les
chemins de deux arêtes dès qu’il est positif. Pour une
longueur paire de quatre à dix, on fixe deux extrémités et
jusqu’à quatre auxiliaires distincts dans $A$, puis on
cherche un voisin commun distinct pour chaque paire
consécutive. Chaque paire perd au plus
$\min(d_A+u_A,D)$ arêtes, donc cinq voisins communs
suffisent. Le même argument s’applique dans $B$.

Pour un chemin impair de trois à onze arêtes, on peut
commencer dans $A$ si le bout dans $B$ voit au moins deux
auxiliaires de $A$ et si les paires consécutives ont au moins
six voisins communs dans $B$. On choisit un auxiliaire
voisin du bout comme dernier sommet de $A$, distinct du
départ, puis on construit le chemin en réservant le bout
de $B$. L’orientation inverse suffit également.

## Une ancre partagée

Deux sommets distincts des parts nettoyées ne peuvent
toucher deux ancres distinctes du triangle. Sur une même
part, un chemin de dix arêtes se ferme par leurs deux
attaches et l’arête entre les ancres. Entre les deux parts,
un chemin de neuf arêtes se ferme en passant par le
troisième sommet du triangle. Dans les deux cas, on
obtiendrait un $C_{13}$.

Si la marque n’est pas conservée, toutes les attaches au
triangle dans les parts nettoyées utilisent au plus une
même ancre. On fixe cette ancre parmi les trois et on
couple les plafonds d’attache sur les mêmes supports. Si
la marque est conservée, on fixe son support. Les autres
sommets conservés n’ont aucune attache vers le triangle
et leurs supports respectent les retours prescrits par
rapport à celui de la marque.

## Indépendance et budget

Un support doit admettre un partenaire sur sa part et
un partenaire sur l’autre, puisque les parts nettoyées
ont chacune au moins six sommets. On écarte les types
sans partenaire jusqu’à stabilisation. L’union des
supports restants sur une part contient tous les sommets
du motif que cette part peut voir.

Pour calculer un stable garanti parmi les sommets non
couverts, on complète le motif avec chaque corde ou
contact individuel encore possible. Le graphe obtenu
contient toutes les arêtes du motif réel. Un stable dans
ce surgraphe est donc stable dans le bloc et s’ajoute à
la part nettoyée. On écarte les cas où cet ensemble
dépasse 20 sommets. On additionne ensuite les plafonds
de paires sur chaque part et entre les parts, puis on
réintègre les sommets hors de la coupe.

Le [vérificateur](verifier-c13-ordre49-ancre-commune.py)
travaille sur les tailles de parts, les défauts et les
supports du motif fixé.
[Indépendance acquise](C13-NOYAU-9-11.md)

## Résultat

Le [certificat](certificat-c13-ordre49-ancre-commune.json)
ramène le profil à une marque à 391 arêtes. Le profil à
zéro marque reste l’objectif de clôture.
