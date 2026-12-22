# Proof guide

This guide gives the hypotheses and the reading order for the
finite checks used in the manuscript. The check identifiers and
relative paths are indexed in [certificates.json](certificates.json).
The [replay instructions](README.md) describe the files in this supplement.

## Independence bound

In the 18-vertex stability reduction, if the blue clique sizes
are $7+10$, the distinguished vertex must join the clique of
size seven. Joining the other would give a blue $K_{11}$.
It has at most one blue neighbour on the other side by insertion
in $K_{10}$. The resulting core has sizes $8+10$.
The $8+9$ and $8+8$ cores can be used with the distinguished
vertex outside. These are all instances of the closure for two
cliques with sizes between eight and ten and a green complete
cut, or a cut missing a star whose centre retains at least two
green neighbours.

To see the connector closure, write $X,Y$ for the groups
avoiding green to $A,B$, oriented so that $|X|\ge11$ and
$|X|+|Y|=21$. Let $W\subseteq X$ consist of vertices with
at most one green neighbour in $B$. Five red connectors
through $A$ show that $X$ is red independent. A green edge
within $X-W$ is closed by a green path of length eight
between two distinct neighbours in $B$. Thus $X-W$ is a
blue clique and $W\ne\varnothing$. For $x\in X,y\in Y$
choose $w\in W-\{x\}$ when available. A red path of length
eight from $x$ to $w$ through $A$ and a two-edge red path
from $w$ to $y$ through $B$ forbid a red edge $xy$.
If $|W|\ge2$, two different vertices of $W$ extend a
six-edge red path through $A$ by two edges at each end,
forbidding any red edge within $Y$. If $W=\{w\}$, then
$|X|=11$, $|Y|=10$. The same-side connector argument forbids
red edges within $Y$. A possible red edge $wy$ is closed by
five connectors through $B$, using four other vertices of
$Y$. The first pair has at least three representatives, the
other four have at least four, and one of those four has at
least five by a suitable ordering. Hall's condition follows.
In either branch the 21 exterior vertices are red independent.
[Initial insertion and Hall checks](evidence/stable-attachments-certificate.json)

For a red independent set of order 17, keep the distinction
between the regular $7+10$ core and the $7+9$ core with a
special vertex. Write $P$ for exterior vertices with at least
two green neighbours in the larger side $B$, and $W$ for
the others. In both cases a vertex of $W$ has at most two
non-red neighbours in $B$. In the special case the distinguished
vertex supplies a second insertion into $K_9$, so an exterior
vertex has at most one blue neighbour there. It also supplies
one of the four insertions into $K_7$ whenever the other
three selected edges form a linear forest.

In the common-support cases the attachment and anchor checks
give a blue clique $P$ with $7\le |P|\le10$ and a red
independent $W$ with $14\le |W|\le17$. The blue cut from
$P$ to $A$ is a star or empty because two disjoint edges
would join blue paths on five and six vertices. At least
$|P|-1$ vertices of $P$ therefore have six red neighbours
in $A$. A red edge from one of them to $W$ forces the
remaining vertices of $W$ into a blue clique of order at
least 13. In its absence the red independent set extends
past order 17. [Anchor profiles](evidence/stable17-anchors-certificate.json)
· [Common-support closure](evidence/stable17-stars-certificate.json)

In the sparse special case at most two exterior vertices
have three or more blue neighbours in $A$. The red connector
test gives $|P_2|\le10$, where $P_2$ has blue degree at
most two into $A$. It follows that $|W_2|\ge12$.
The twelve-vertex test forbids red edges from $P_2$ to $W$.
If $|P_2|\ge6$, the red path check makes $P_2$ red independent.
If $|P_2|\le5$, the bounds force $|P_2|=5$ and $|W|=17$,
so one vertex of $P_2$ suffices. The regular sparse branch
continues through the four support-union cases. A support is
a blue neighbourhood in $K_7$. Distinct exterior vertices
must supply the edges of a proposed insertion forest.
[Sparse cases](evidence/stable17-sparse-certificate.json)

| Support union in the regular core | Exact check |
| --- | --- |
| At most four | Red connectors outside the union, then paths on the exterior vertices and the boundary case at $|P|=13$. [Certificate](evidence/stable17-four-certificate.json) |
| Five | The 52 maximal classes of supports with no four insertions. Exterior edges exclude 46 classes, and the remaining six are tested by red and blue detours. [Certificate](evidence/stable17-five-certificate.json) |
| Six | Four-edge forests with two components and the outer red relations. [Certificate](evidence/stable17-six-certificate.json) |
| Seven | The additional $P_3\sqcup P_2\sqcup P_2$ insertion and red relays chosen separately at each endpoint. [Certificate](evidence/stable17-seven-certificate.json) |

## Dense blocks and prescribed paths

For an induced bipartite core with the prescribed paths, partition
the exterior into $X,Y,Z$ according to its attachments to
the first side, the second side, or neither. Single-side attachment
follows from the length-nine path. Endpoints of an edge within
$X$ must share a unique attachment. The same holds in $Y$.
Non-isolated vertices of one class have no edge to the other,
and a vertex of $Z$ cannot reach both by one edge to each.
In each case an exterior path of length three or four and an
appropriate core path close a $C_{11}$.

When $Z$ is empty, let $i,j$ count isolated vertices in
$X,Y$, and $p,q$ count non-isolated ones. Independence gives
$i+\mathbf1_{p>0}\le16-c$ and $j+\mathbf1_{q>0}\le16-a$,
where $a,c$ are the core part sizes. The isolated vertices
and the core contribute at most $(a+j)(c+i)$ edges. Each
nontrivial component shares one attachment. Identifying these
attachments on each side bounds its contribution by
$\min\{f(p+1),5p\}$ and $\min\{f(q+1),5q\}$.
The latter bounds use the fact that a ten-vertex exterior
path closes through the common attachment. The integer checks
give at most 273 edges. A side of size 16 forces $Z$ empty.
At sizes $15+15$, $Z\ne\varnothing$ would force an exterior
$K_{11}$. At $15+14$, $Y\cup Z$ is a clique and
$\alpha(X\cup Z)\le2$. Splitting according to the isolated
vertices of $X$ gives cap 273 or a forbidden cycle. These
are precisely the configurations for a core of order at least
29. [Global core and block-budget tables](evidence/dense-block-certificate.json)

For block order 32 the deletion budgets at orders 32, 31, 30,
and 29 are 229, 218, 208, and 198. Use Theorem 1.7 once a
cycle of length at least 11 is guaranteed by the edge count.
Brandt's nonbipartite threshold at 29 is 197. In a first
bipartite transition, the even and odd path families in the
complete bipartite graph are compared to the missing edges.
For the deficit cases at 30 or 31, delete a vertex of degree
at most six if one exists. Otherwise the endpoints can be
linked through vertices missing at most three edges to the
opposite side. The resulting core of order at least 29 is
excluded. [Order-32 certificate, in the dense-block output](evidence/dense-block-certificate.json)

| Block order | Edge floor | Last transition or exceptional case |
| ---: | ---: | --- |
| 33 | 238 | At order 28 and 186 edges, paths of length five provide the last insertion. [Certificate](evidence/block33-certificate.json) |
| 34 | 246 | At order 27 with 174 edges, insert two vertices together. Order 28 allows an insertion or a further deletion. [Certificate](evidence/block34-certificate.json) |
| 35 | 253 | Insert three vertices into a 26-vertex core at 160 edges. [Certificate](evidence/block35-certificate.json) |
| 36 | 259 | In the block, the cut to a 24-vertex core at 137 edges forces five multiple attachments. [Certificate](evidence/block36-certificate.json) |
| 37 | 264 | At order 22 and 114 edges the borderline budget forces $K_{13,9}$ to extend first to $K_{13,15}$, and then to order 29. [Certificate](evidence/block37-certificate.json) |
| 38 | 268 | Short-circumference block bounds and reattachment checks handle orders 20 to 22. At order 23 the three exceptional profiles and the larger transitions use a core of minimum degree eight. [Peeling](evidence/block38-peeling-certificate.json) · [Order 20](evidence/block38-transition20-certificate.json) · [Order 21](evidence/block38-transition21-certificate.json) · [Order 22](evidence/block38-transition22-certificate.json) · [Closure](evidence/block38-closure-certificate.json) |
| 39 | 271 | The four budgets for the orders 17, 16 and 15 leave a 2-connected remainder with a $C_{10}$ and empty 6-core in a short-circumference saturation. The marked cycle and 744 attachment profiles give 174 states to reattach. All four budgets are excluded. [Reduction](evidence/block39-reduction-certificate.json) · [Two lifts](evidence/block39-lifts-certificate.json) · [Final check](evidence/block39-cycle10-certificate.json) |

The order-39 short-circumference analysis uses the stated finite
Kopylov stability cases, including the small-order families. The
order-39 reattachment and cycle checks use these families.
[Kopylov stability and graph families](https://arxiv.org/pdf/1704.02866)

## Bicliques and the hereditary reduction

For the $K_{5,5}$ test, fix the seed sides $A_0,C_0$.
Enlarge it to a core on $A,C$ with all short alternating
paths and minimum degree two. A new vertex can join when it has
two neighbours on the opposite side and shares a neighbour
with every vertex of its own new side. This supplies length two
and all longer lengths by one attachment and an old path.
Maximality forces, for each exterior multiple-attachment
vertex, a row of the cut that misses its entire neighbourhood.
At order 41 let $D=ac-e(A,C)$ and let $d_A,d_C$ be
the deficits on $A\times C_0$ and $A_0\times C$.
They are disjoint and $d_A+d_C\le D$. A row in $C_0$
misses at most $\min(a-5,d_A)$ available positions for an
attachment to $A$. A row outside $C_0$ can miss at most
$D-d_A$ such positions.

Let $A_*$ be the vertices of $A$ with at least three
neighbours in $C_0$, and $b=a-|A_*|$. Every two of their
neighbourhoods intersect. Starting from the seed, insert
$A_*-A_0$. An exterior vertex is eligible for a further
insertion when it has two neighbours in $A_*$ and at least
one in $A_0$. For a fixed $h\in A_*$, at most $c+b-5$
of these eligible vertices can be adjacent to $h$. A greater
number could all be added on the side $C_0$, contradicting
maximality. Summing over $h$, and using the row constraint
for vertices outside the eligible set, bounds the total
attachment count. The symmetric calculation on $C$ and the
remainder cap complete the rectangle test. [Pivot](evidence/block40-41-pivot-certificate.json)
· [Coupled rectangle output](evidence/block41-k55-certificate.json)

For the hereditary reduction, the bipartite constraints and
separator arithmetic are in §5 of the manuscript. The clique
cap is inherited from the block by the $K_8$ check.
[Large cliques and ear families](evidence/block40-41-k8-certificate.json)

## Triangle-free minimal graphs

At odd girth nine, two distinct double attachments on the
shortest odd cycle both lie at distance two along a suitable
arc. Testing the corresponding shared-neighbour, shorter
odd-cycle and length-eleven closures forbids an edge between any
two double-attachment vertices. At odd girth seven, group
double attachments by the intermediate vertex of their
length-two arc. The remaining edges join consecutive groups,
and a path of length two constrains the groups visible to its
middle vertex. The resulting internal and cut budgets for the
double-attachment set give the edge caps in the certificate.
[Odd girth at least nine](evidence/minimal-odd-girth9-certificate.json)
· [Odd girth seven](evidence/minimal-odd-girth7-certificate.json)

At odd girth five first choose, when possible, two disjoint
pentagons maximizing the number of edges between them. A
vertex that sees two vertices of a pentagon can replace the
intermediate vertex of their length-two arc. Maximality then
bounds its attachments to the other pentagon. The checker
enumerates 25,531 labelled triangle-free cuts and 297 classes
up to the dihedral actions. It tests simple paths in the
two-pentagon subgraph, and uses the cut lower bound

$$
\max\{10\delta-2(10+b),\ T(n)+1-(10+b)-T(n-10)\},
$$

where $b$ counts the cross-edges. With one pentagon left
to select, it classifies the remainder as bipartite or
nonbipartite. Bipartite degree lists, the forbidden $K_{5,5}$
and path assignments bound the former. In the latter there is
no second pentagon and the remaining shortest odd cycle gives
a further attachment bound. [Pentagon certificate](evidence/minimal-odd-girth5-certificate.json)

## Cliques in the minimal graph

For each maximum clique $Q$, the forbidden ears follow
from paths within $Q$ of every length $1,\ldots,|Q|-1$.
When an ear is fixed, enumerate the chord sets and attachments
to $Q$, with the cases for larger ears already excluded.
Extend the initial small graph as prescribed by minimum degree
when the certificate includes one or two more outside vertices.
A mask specifies the neighbours of an outside vertex in the
fixed subgraph. The path spectrum bounds which masks and
which edges between their holders remain possible.

For a fixed subgraph $S$, a mask size cap $u$ first gives
the upper bound $e(S)+u(n-|S|)$ for edges incident to $S$.
To sharpen it, require missing internal degrees to be made up
outside, and use the admissible pair tests or distance layers.
The latter are separators and are sized using the same edge
budget as in the hereditary step. The five checkers use
different cases of these deductions, in the order below.

| Maximum clique | Case sequence |
| --- | --- |
| $K_7$ | A length-four ear, then edge incidence or disjoint exterior neighbourhoods on 5,693 ten-vertex graphs. [Certificate](evidence/minimal-k7-certificate.json) |
| $K_6$ | A length-five or length-four ear. With the longer ear absent, the forced extension and distance layers use more vertices than remain. [Certificate](evidence/minimal-k6-certificate.json) |
| $K_5$ | First force length five or six using the shorter-ear and separator cases. Then couple the external degree deficits of the selected subgraph. [Certificate](evidence/minimal-k5-certificate.json) |
| $K_4$ | Test ear lengths seven down to four, then use the cut when all of them are absent. [Certificate](evidence/minimal-k4-certificate.json) |
| $K_3$ | The separator calculation gives 5-connectivity. Test lengths eight down to four and the case without them. The last length-eight configuration at order 41 has incidence at most 79 against a required 83. [Certificate](evidence/minimal-triangle-certificate.json) |
