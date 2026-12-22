# C₁₃ · Deux cordes supplémentaires et petites marques à l’ordre 49

On reprend les trois profils d’oreille de onze arêtes, à
zéro, une ou deux marques dans le reste.
[Réduction précédente](C13-ORDRE49-TRIANGLE-HAUTS-SUPPORTS.md)

Lorsque l’oreille porte une corde fixée, on sépare les
cas sans corde supplémentaire, avec exactement une
corde supplémentaire et avec au moins deux. Dans le
dernier cas, on fixe deux de ces cordes. L’oreille et
les contacts déjà imposés vers le triangle donnent alors
un motif plus grand sur les mêmes sommets.

On abandonne les dispositions dont les cordes fixées
suffisent à former un (C_{13}) ou une oreille interdite
de neuf ou dix arêtes. Une corde encore possible doit
rester compatible avec les trois cordes fixées prises
ensemble. Le nombre de ces possibilités, augmenté de
trois, donne un plafond de cordes. On le combine avec les
plafonds de retours et d’attaches calculés sur le même
motif. Dans les cas à zéro ou une corde supplémentaire,
on utilise directement le nombre correspondant.

Le [vérificateur](verifier-c13-ordre49-cordes-jointes.py)
applique ces contraintes aux positions des cordes sur
l’oreille fixée. Il affine le nombre de contacts fixés
jusqu’à huit lorsque les bornes précédentes ne suffisent pas.

## Résultat

Le [certificat](certificat-c13-ordre49-triangle-cordes-jointes.json)
écarte le profil à deux marques avec au plus 391 arêtes. Il
conserve les deux profils à zéro et une marque.
