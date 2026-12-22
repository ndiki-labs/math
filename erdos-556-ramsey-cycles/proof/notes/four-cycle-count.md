<a id="section-1"></a>

# The four-cycle count for triangle-free graphs

Either $c=k-2\ge4$ and $N=8c+13$. Any simple graph without triangle on $N$ vertices and at least $N(N-1)/6$ edges contains a $C_{2c+4}$. The method covers in particular the case of the empty core for $k\ge12$.

<a id="section-2"></a>

## Count also the small degrees

Suppose $G$ avoids the desired cycle. For each edge $uv$, $A=N(u)\setminus\{v\}$, $B=N(v)\setminus\{u\}$ and note $a\le b$ their sizes, after possible exchange on both sides. The bipart between these two disjoint independent sets avoids any path to $2c+2$ vertices. Such a path would close in $C_{2c+4}$ by both ends of the edge $uv$. The theorem 1 and table III by Gyárfás, Rousseau and Schelp give the three upper bounds $ab$ for $a\le c$, $cb$ for $c\le a\le2c$, and $c(a+b-2c)$ for $a\ge2c$. In all three cases, we have
$$
e(A,B)\le c(a+b-2c)+c(2c-a)_+ +c(2c-b)_+,
\qquad x_+=\max(x,0).
$$
Indeed, if $a\le2c$, the first two terms are $cb$ and $ab\le cb$ when $a\le c$. [Gyárfás, Rousseau and Schelp, original item](https://users.renyi.hu/~gyarfas/Cikkek/18_GyarfasRousseauSchelp_AnExtremalProblemForPathsInBipartiteGraphs.pdf#page=4)

Note $e=e(G)$, $Q=\binom N2$, $S=\sum_v\binom{d(v)}2$ and $q_4$ the number of quadrilaterals. The sum on the edges gives
$$
4q_4\le 2c(S-ce)+c\sum_v d(v)(2c+1-d(v))_+.
$$
For a non-adjacent pair that has $j$ common neighbours, the completion of the square gives $\binom j2\ge rj-T$ for $r=4c/3$ and $T=(r+1/2)^2/2$. Each path of two edges has adjacent ends and each quadrilateral contributes to two opposite pairs. So $2q_4\ge rS-T(Q-e)$. By combining,
$$
\sum_v F(d(v))+(T+c^2)e\le TQ,\qquad
F(d)=(r-c)\binom d2-\frac c2 d(2c+1-d)_+.
$$

<a id="section-3"></a>

## The same line for the two degree ranges

Place $\lambda=c^2+c/3$ and $J=\tfrac32 c(c+1/2)^2$. A completion of the square in each range gives a uniform lower bound.
$$
F(d)-\lambda d+J=
\begin{cases}
\dfrac{2c}{3}\left(d-\dfrac32(c+1/2)\right)^2,& d\le2c+1,\\
\dfrac c6\bigl(d-3(c+1/2)\bigr)^2,& d\ge2c+1.
\end{cases}
$$
By summating the degrees you get $(2\lambda+T+c^2)e\le TQ+JN$. $e$ coefficient is positive. Like $e\ge Q/3$, it takes
$$
(c^2+2\lambda-2T)(N-1)\le 6J.
$$
Gold, for $t=c-4\ge0$, the less straight left difference, multiplied by 36, is exactly
$$
28c^3+12c^2-441c-108=112+999t+348t^2+28t^3>0.
$$
This contradiction gets to the original order. The lower bound by the two squares absorbs the cost of the small degrees that motivated the deletion. The independence pillar is also superfluous for this branch.

<a id="section-4"></a>

## Scope in Erdős \#556

With the $k=3,4,5$ cases of the previous reduction, the densest color of a counterexample on $K_{8k-3}$ must contain a triangle for any $k\ge3$. For $C_4$, the Ramsey terminal is already covered by the acquisitions of \#556. The branch with triangle remains to be treated evenly.

The lemma is given above in the form of written evidence. The new run examines its formulation and checks the sign of the last inequality as an arithmetic model. The details of the verdict and its scope are recorded in the experience receipt (historical archive). Polynomial identities are verified with `python3 verifier-coeur-vide.py`.
