# The uniform even-cycle bound from $k=116$

For every integer $k\ge116$, $R_3(C_{2k})\le8k-3$. The four-cycle count forces a triangle in the minimal graph. The triangular bicycle has a single vertex outside its standard path, and 26 disjoint linkages suffice for the three-segment construction.

## Why the tested two-segment argument stops short

Two segments would require extension up to $p/2-2$. After using the triangle to improve the degree loss, the first count from the threshold at 134 gives the lower bound
$$
4b-1+p-3q-\frac{4(p+q+1)}{q-2}.
$$
At $k=116,b=20,p=229,q=112$ this equals $-2224/55$. It falls short of the margin strictly greater than 30 needed to guarantee the six common neighbours. This calculation leaves the possibility of a different two-segment proof, or of a seven-edge shortcut, open.

## The hereditary bound forces a triangle

Put $N=8k-3$, $s_0=4k-2$, $C=\lfloor(k-2)/6\rfloor$, $b=C+1$ and $r=k-6C-2$. Then $C\ge19$, $b\ge20$, $0\le r\le5$, and $6b-4\le k\le6b+1$. The recurrence of threshold 134 gives
$$
\binom N2-3T(N)=2kr+3(C-19)+54>0.
$$
Let $H$ be a minimal induced graph in the largest colour of a counterexample that exceeds the cap $F$. With $s=|H|>s_0$ and $D=\lceil s/4\rceil$, we have $\alpha(H)\le3k-2$ and $\delta(H)\ge D+b$. The bipartite comparison still works with 19, since it gives $T(s)-V(s)\ge(k-1)(k/2-2)>0$. For a separator of size $j\le1$, the gluing bound uses $s_1\ge k+21$, $T(s_0+1)=4k^2-5k+C+3\le k(s_0+1)$, and $(k+C)(s_1-j)-ks_1>0$ when the larger side exceeds the base order. This gives 2-connectivity.

Suppose $H$ is triangle-free. Apply the [four-cycle count](four-cycle-count.md) at its order $s$, before substituting Ramsey density. Put $c=k-2$ and
$$
\tau=\tfrac12(4c/3+\tfrac12)^2,\qquad
\lambda=c^2+c/3,\qquad J=\tfrac32c(c+\tfrac12)^2,\qquad
A_c=2\lambda+\tau+c^2 .
$$
Since $H$ avoids $C_{2k}$, that count gives $A_c e(H)\le\tau\binom s2+Js$. Use $C\ge(k-7)/6$ and bound each ceiling of a quarter below by that quarter. This gives
$$
L(s)=4k^2-6k+3+\frac{s(s+1)-s_0(s_0+1)}8+\frac{(s-s_0)(k-7)}6
\le T(s)
$$
at integer orders. Let $\Phi(s)=A_c L(s)-\tau s(s-1)/2-Js$. With $x=k-116$, the polynomials below, multiplied by 1728, have the following coefficients in the basis $\binom{x}{j}$, in increasing order of $j$.

| Polynomial | Coefficients in the binomial basis |
| --- | --- |
| $\Phi(N)$ | $257185048752,9563304352,263573632,4787904,43008$ |
| $-\Phi'(N)$ | $591420015,14642716,238672,1920$ |
| $\Phi''$ | $1805598,32400,288$ |

These coefficients are finite differences at $x=0$. The degrees are 4, 3 and 2, respectively. All coefficients are positive. Thus $\Phi$ is convex as a function of $s$ and its derivative at $N$ is negative. Hence $\Phi(s)\ge\Phi(N)>0$ for $s\le N$. This contradicts the four-cycle count and $e(H)>T(s)$. Therefore $H$ contains a triangle. [Gyárfás–Rousseau–Schelp](https://doi.org/10.1002/jgt.3190080109)

## Small separators

A separator of size $j\le26$ leaving at least three components gives three grouped orders $s_1\le s_2\le s_3$ after adding the separator to each group. They sum to $s+2j$, each is at least $D+21$, and each is less than $s$. Hence $s_3\le s/2+10$ and $e(H)\le\sum_i F(s_i)$. For $d=s-4k\ge-1$, the recurrence gives $T(s)-ks\ge-4k+19(d+2)+d^2/8$.

- If $s_3\ge s_0$, the other two orders lie below $s_0$, since $2s_0+k+21>N+52$. There are $s\ge8k-24$ and $s-s_3\ge4k-22$. Since $19(4k-22)>52k$, we get $T(s)-F(s_3)\ge(k+19)(s-s_3)>k(s_1+s_2)$.
- If $s_3<s_0$ and $d\ge10k/7$, then $T(s)-ks\ge(25/98)k^2+(162/7)k+38>52k$, whereas $\sum_i F(s_i)\le k(s+2j)$.
- If $d\le10k/7$, then $s_3\le19k/7+10<s_0$. The piecewise Woodall bound gives $e(H)\le\tfrac32ks-3k^2+3kj$. Completing the square yields
  $$
  T(s)-e(H)\ge k^2-82k+38+d^2/8-(k/2-19)d\ge k^2/2-44k-684>0 .
  $$
  Twice the last margin is $x^2+144x+1880$.

If $\kappa(H)<26$, a minimum cut of size $t\le25$ therefore leaves two components $A,B$, of orders $a\le m$. The larger side is 2-connected, since a cut vertex there would give a separator of at most 26 vertices leaving three components. We have $a\ge D-4$, $\delta(B)\ge D-5$, $m\le3D-21$, and $\delta(A)-a/2\ge20-3t/4\ge5/4$.

Use the previous linkage with these values. If $a\ge2k$, panconnectedness of $A$ suffices. Otherwise two disjoint linkages of total length $4\le\sigma\le27$ give the length interval $[\ell,u]=[\max\{1,2k-\sigma-a+1\},2k-\sigma-2]$ inside $B$. For $\ell=1$, take a geodesic, using $3(D-4)>m$ and $u\ge2k-29$. For $1<\ell\le\delta(B)$, use the rooted Erdős–Gallai bound. For $\ell>\delta(B)$, we have $a+D\le2k+1$, so $a\le k+1$, $D\le k+2$, $m\le3k-15$, and $\ell\le k+1$. The bound
$$
e(B)\ge4k^2-6k+4-\binom{k+26}{2}-25(3k-15)
$$
gives $2e(B)>(k+3)m$ with margin at least $4k^2-207k+153=4x^2+721x+29965$. The mean degree over the vertices other than the two endpoints exceeds $k+1$, so Fan gives the required lower bound for the length. [Fan](https://doi.org/10.1016/0095-8956%2890%2990024-T)

Choose a shortest admissible rooted path of length at least $\ell$. If its length $p$ exceeds $u$, then $p-\ell\ge D-6$ and $p\le3D-22$. Choose a central segment of length $h=D-5$, with both tails of length at most $h$. The inequality $2\delta(B)+h-3\ge3D-18>m$ gives the same two-edge chord shortcut, which shortens the path while keeping at least $\ell$ edges. The length in $[\ell,u]$ gives the cycle.

## Linkage from a reference triangle

Assume $\kappa(H)\ge26$. The initial construction with a triangle supplies a short bicycle since $4\delta(H)>s+14$. Choose a bicycle of length $L\le2k-1$ without a successor of length $L+1$ or $L+2$. The reference triangle leaves exactly one vertex outside its standard path $P$. After deleting that vertex, write $H_0$ for the remaining graph, with $\delta_0\ge D+b-1$ and $4\delta_0-n_0\ge4b-3$. Lemma 4.5 gives $4b-7\le p\le2k-3$, where $p$ is the length of $P$. In particular $p\ge73$.

The three-segment extension works up to $p/3-2$. In the first count the improved bound on $4\delta_0-n_0$ gives a margin $>4b-14>30$. In the second, $4b-101/3$ is still positive. The eight-edge shortcut also applies, since $4b-29>-3$ and $4b-39>-8$.

If an exterior component has at least three vertices, the end block from the comparison of degrees at most 25 and at least 26 has at least 26 vertices. The margin for Lemma 4.6(c) is $2(k+b-26)\ge p/2+3$. Fan gives a path of at least three edges between any two distinct vertices of the block. At least 25 of the 26 disjoint Menger linkages to the block depart from $P$, since the third triangle vertex can be the origin of at most one. Partition $P$ into three segments of diameter at most $\lfloor p/3\rfloor$. One contains at least nine departure vertices. The extreme ones have distance $8\le\mu\le p/3$. Shorten the exterior detour to a length in $[3,8]$ and then extend it to length $\mu-1$ or $\mu$. This extends $P$ by one or two edges. The exterior-edge count and the successor argument from threshold 134 finish the proof. [Brandt–Faudree–Goddard](https://people.computing.clemson.edu/~goddard/papers/weakpanFinal.pdf#page=14)

The exact arithmetic checker verifies the polynomial coefficients, the budget comparisons and the linkage thresholds.
