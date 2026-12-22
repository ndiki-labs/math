# Two dense-block lemmas

Both lemmas concern a largest block $B$ of order 40 in a simple graph on 41 vertices with no $C_{11}$, independence number at most 16 and at least 274 edges. In this situation $B$ is a nonbipartite 2-connected graph with $e(B)\ge273$. Write $f(r)=\operatorname{ex}(r,C_{11})$, with $f(0)=0$. All paths in this dossier are simple and their lengths count edges. See Section 3 of the manuscript.

Call an induced bipartite subgraph a **core with the prescribed paths** if every pair of distinct vertices on the same side admits paths of lengths 6 and 8, and every opposite-side pair admits paths of lengths 7 and 9. The global block reduction excludes such a core on 29 or more vertices. The argument starts from single-side attachment, which follows from the path of length 9. It uses the edge budget of the whole graph, the independence bound, and the obstruction to edges between exterior vertices attaching to distinct vertices on the same side. The finite bounds for this exclusion are in the dense-block certificate. [Global core exclusion](PROOF-GUIDE.md#dense-blocks-and-prescribed-paths)

Two facts about such cores will be used repeatedly.

1. If a side has 16 vertices, every exterior vertex of $B$ must meet that side by independence and can meet only that side by the path of length 9. An exterior edge can occur only when each endpoint has one attachment and the attachments coincide. Otherwise a path of length 8 and the exterior edge form a $C_{11}$. Every nontrivial exterior component would then meet the core at a single vertex, contrary to 2-connectivity. The exterior is therefore independent, which makes $B$ bipartite. Thus each side has at most 15 vertices.
2. An exterior vertex with at least two neighbours in a core can be inserted on the side opposite its neighbourhood. Two vertices inserted on the same side are nonadjacent. Choose distinct neighbours of the two and use a path of length 8 to see this. To build paths with one or two new endpoints, take one or two attachment edges and a prescribed path in the old core. Two attachments in the same old side can be chosen distinct. When two new opposite-side endpoints require a path of length 3, their attachment sets must have a cross-edge. A complete old core, or one missing at most three edges, guarantees such an edge between two sets of size at least two.

## Lemma 1. Bipartite remainder bounds at block order 40

For $16\le m\le32$, every induced bipartite subgraph of $B$ on $m$ vertices has at most $D(m)-1$ edges, where

| $m$ | 16–22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $D(m)$ | $7m-48$ | 113 | 121 | 129 | 138 | 147 | 156 | 166 | 176 | 186 | 197 |

**Proof.** Suppose a bipartite remainder has at least $D(m)$ edges. Successively delete a vertex of degree at most 7. The inequalities $D(j)-7\ge D(j-1)$ preserve the bound. At order 16 the edge floor is 64, which forces $K_{8,8}$. The process therefore stops with a bipartite graph $Q$ of minimum degree at least 8 at some order $j$ between 16 and 32.

In a side of size $a$ opposite a side of size $c$, put $q=\max\{c-5,\lceil(c+5)/2\rceil\}$. With at most four vertices of degree at least $q$ in that side, the graph would have at most $4c+(a-4)(q-1)$ edges. The 45 feasible part-size profiles obtained from $a+c=j$, $8\le a,c\le16$ and $ac\ge D(j)$ satisfy $D(j)>4c+(a-4)(q-1)$, in both orientations. Hence each side has at least five vertices above its degree threshold. Two same-side endpoints can be linked using one to three of these vertices as intermediate vertices on their side. The sets of possible common neighbours for the end pairs have size at least three, and the middle pairs have at least five. Taking distinct common neighbours gives paths of lengths 4, 6 and 8. For opposite-side endpoints $x,y$, choose a neighbour $z\ne x$ of $y$, reserve $y$, and build the even path from $x$ to $z$. The two end pairs still have at least two choices and the middle pairs at least four. Adding $zy$ gives lengths 5, 7 and 9. [Degree-eight profiles](evidence/block38-closure-certificate.json)

When $j\le22$, each part has size at most 14. Minimum degree 8 then gives a common neighbour for every same-side pair, and at least two choices when one neighbour is to be reserved. This yields lengths 2 and 3 of the appropriate parity. At orders 23 and 24 a path of length 3 between any opposite-side pair follows because its absence would require a missing rectangle of size at least $7\cdot7$ between the two sets of neighbours, after deleting the endpoints. The degree-eight profiles at those two orders have defect $ac-D(j)<49$.

For a core at order $j$ with larger side $a$, failure to find $t-j$ exterior vertices with at least two attachments gives the upper bound

$$
e(B)\le e(Q)+(40-j)+(t-j-1)(a-1)+f(40-j).
$$

The first term counts the core, the next two terms bound the
cut, and the final term bounds the induced exterior. The
checker uses the following target orders. In the table, “6–9”
means the four prescribed lengths with the corresponding parities.

| Starting core | Forced target | Paths available after the insertion |
| --- | --- | --- |
| Order 16, 17 or 18 and defect at most 3 | 22, 23 or 24, respectively | 3–9 |
| Other cores of order at most 22 | 25 | 4–9 |
| Order 23 or 24 | 28 | 5–9 |
| Order 25 to 28 | 29 | 6–9 |

Insertion preserves the indicated lengths by the endpoint construction above. The low-defect case needs the path of length 3 for a second insertion. When the starting core is $K_{8,8}$, use seven available multiple attachments to reach 23 directly. If there are exactly six, insert those six to reach order 22. Each remaining vertex meets the seed at most once and can meet only one part of the enlarged core. If at most five remaining vertices have multiple attachments there, the new cut and exterior budget would give

$$
e(B)\le ac+18+5(a-8)+f(18)<273
$$

for every part-size profile of this order with largest side $a$.
Thus the next insertion reaches 28. The 23 and 24 targets of
the low-defect case also reach 28, where the remaining step
reaches 29. The first core fact excludes any intervening side
of size 16. All routes produce the forbidden core of order at
least 29. This proves the bound $D(m)-1$. The checker
enumerates the initial and intermediate integer profiles.
[Block-40 calculations](evidence/block40_support.py)
· [Exact pivot output](evidence/block40-41-pivot-certificate.json)

## Lemma 2. Exclusion of an induced $K_{6,6}$ at block order 40

**Claim.** The block $B$ contains no induced $K_{6,6}$.

**Proof.** Let $Q_0$ be an induced $K_{6,6}$ with parts of size six. It supplies even paths of lengths 2, 4, 6 and 8 within a side and odd paths of lengths 3, 5, 7 and 9 between sides. Each exterior vertex meets at most one side. Let $k$ be the number of exterior vertices with at least two attachments to $Q_0$. The first insertion of such vertices keeps lengths 3–9, using completeness of the seed for the length-three paths between new opposite-side endpoints.

For $k\le5$, the 28-vertex complement has at least $273-36-28-5k\ge184$ edges. This is above both the short-circumference bound $5(28-1)$ and Brandt's threshold $\lfloor(28-1)^2/4\rfloor+1$. A nonbipartite complement would have a cycle of length at least 11 by Erdős–Gallai and hence a $C_{11}$ by Brandt. A bipartite complement contradicts Lemma 1. If $k\ge17$, the first insertion produces a core of order at least 29 directly.

It remains to consider $6\le k\le16$. Put $k=x+y$, where $x,y$ are the added part sizes, $j=12+k$ and $r=40-j$. The enlarged core $Q'$ has $6+x$ and $6+y$ vertices in its parts. A side of size 16 is excluded as above. Each vertex outside $Q'$ has at most one attachment to $Q_0$ and all its attachments lie on one side of $Q'$. If the second insertion cannot reach 29, at most $28-j$ of these vertices have at least two attachments to $Q'$. As a result, the complement has at least

$$
273-\min\{(6+x)(6+y),D(j)-1\}-r-(28-j)\max\{x,y\}
$$

edges. Here $D(j)-1$ comes from Lemma 1. In each row this lower
bound exceeds $f(r)$, or it exceeds both $5(r-1)$ and Brandt's
threshold and is at least $D(r)$ at an order where $D$ is
defined. These give an extremal contradiction or the same
nonbipartite/bipartite contradiction as for $k\le5$. The
function `complete_six_core` performs the finite comparisons.
Hence a second insertion reaches 29. Lengths 3–9 in the first
core yield the prescribed lengths 6–9 after the second insertion,
contradicting the global core exclusion.
[Exact two-layer calculation](evidence/block40_support.py)
· [Pivot certificate](evidence/block40-41-pivot-certificate.json)
