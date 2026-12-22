# C₁₃ · Fixer le support de la marque à l’ordre 49

Le bloc d’ordre 49 doit porter au moins 392 arêtes. On reprend
les [plafonds de retours et de coupes nettoyées](C13-ORDRE48-TRIANGLE-ORDRE49-K5-RETOURS.md)
pour les 35 profils de clique maximale quatre et les 127 profils
du triangle encore présents dans le
[certificat de départ](certificat-c13-ordres48-49-budgets.json).

## Quatre supports quand la clique a quatre sommets

Le plafond de onze attaches pour deux sommets simples sur
chaque part d’une coupe nettoyée se vérifie avec les mêmes
longueurs de retours qu’à l’ordre 48. Pour atteindre douze
attaches, les six inégalités de paires, plafonnées à six,
forceraient les quatre supports à avoir taille trois. On
garde toutes les possibilités de support simple sur le
motif. En particulier, avec une clique maximale quatre,
un support de taille trois peut lui-même contenir un
triangle. La vérification couple les deux supports d’une
part aux deux de l’autre.

## Une marque dans la coupe nettoyée

Pour le profil à une marque et une oreille de onze arêtes,
on fixe le support de la marque. Si elle reste hors des
parts nettoyées, on applique le plafond des sommets simples
aux deux parts et on ajoute ses attaches séparément.

Si la marque est conservée, on distingue les sommets simples
sur sa part et ceux sur l’autre. Leurs supports évitent ceux
qui fermeraient un cycle de treize arêtes avec le support
fixé. Les longueurs utilisables sont 2, 4, 6, 8 et 10 dans
la première classe, et 3, 5, 7, 9 et 11 entre les parts.
On calcule les plafonds simples dans chaque classe, ceux
des paires d’une même classe et celui des paires entre les
classes, en conservant le même support de la marque pour
ces cinq valeurs.

Soient $x,y$ les effectifs simples des deux classes et
$X,Y$ les plafonds obtenus par les contraintes internes.
Le plafond $c$ sur une paire croisée donne
$y e_x+x e_y\le xy c$, où $e_x,e_y$ sont les
nombres d’attaches des deux classes. Pour $x\ge y>0$, on
obtient $e_x+e_y\le yc+\lfloor (x-y)X/x\rfloor$.
La formule symétrique s’applique si $y>x>0$. On ajoute
les attaches de la marque et celles des autres sommets
hors de la coupe. Le maximum sur les deux orientations et
les supports possibles de la marque donne le plafond
d’incidence pour cette coupe.

Le [vérificateur](verifier-c13-ordre49-marque-fixee.py)
ne construit que des supports sur le motif fixé et des
budgets entiers. Il réutilise le vérificateur des retours
pour les profils du triangle.

## Résultat

Le [certificat](certificat-c13-ordre49-marque-fixee.json)
ferme les 35 profils de clique maximale quatre avec un
plafond de 391 arêtes. Les retours du calcul du triangle
écartent 108 des 127 profils, au même plafond. Il reste
les 19 profils d’oreille de onze arêtes avec zéro à
dix-huit marques.
