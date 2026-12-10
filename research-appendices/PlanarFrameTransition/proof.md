# The first transition exponent for an odd number of planar frame vectors

Let $N=2k+1$ with $k\ge 1$. For a planar configuration of unit vectors $X=(x_1,\ldots,x_N)$ put
$$
 F_p(X)=\sum_{i\ne j}|\langle x_i,x_j\rangle|^p.
$$
The sum uses ordered pairs. Let $A_N$ consist of $k+1$ copies of the first coordinate vector and $k$ copies of the second. Write $p(N)$ for the supremum of the real numbers $p_0$ such that $A_N$ minimizes $F_p$ for every $0<p<p_0$. Adding the diagonal terms adds the same constant $N$ to every configuration, so either convention gives the same transition exponent.

**Theorem.** For every odd $N\ge3$,
$$
  2-\frac{2}{N-1}\ \le\ p(N)\ \le\ 2-\frac1{2N}.
$$
In particular $p(2k+1)\to2$, and the gap $2-p(2k+1)$ has order $1/(2k+1)$. The proof gives no monotonicity claim.

## Planar identities

For $x_i=(a_i,b_i)$ define the doubled-angle vector $u_i=(a_i^2-b_i^2,2a_ib_i)$ and set $s=\sum_i u_i$. Write $t_{ij}=|\langle x_i,x_j\rangle|^2$. The unit vector identities give
$$
 |u_i|=1,\qquad d_{ij}=\langle u_i,u_j\rangle=2t_{ij}-1,\qquad
 1-d_{ij}^2=4t_{ij}(1-t_{ij}).
$$
Summing $t_{ij}=(1+d_{ij})/2$ over all ordered pairs and subtracting the diagonal gives
$$
 F_2(X)=\tfrac12(N^2+|s|^2)-N.
$$
For $A_N$ we have $s=(1,0)$. Its inner products are all zero or one, hence $F_p(A_N)=F_2(A_N)$ for every $p>0$. Put $B=\sum_{i,j}(1-d_{ij}^2)$ and $\delta=1-|s|^2$.

## The elementary estimate used for the Lean limit

For each $i$, round each $d_{ij}$ to $\sigma_{ij}=1$ if $d_{ij}\ge0$ and to $-1$ otherwise. The sum of $N$ such signs is odd. Since $|d_{ij}|\le 1$, the triangle inequality gives
$$
 1\le \left|\sum_j\sigma_{ij}\right|
 \le |\langle u_i,s\rangle|+\sum_j(1-|d_{ij}|)
 \le |s|+\sum_j(1-d_{ij}^2).
$$
If $|s|\le1$, we can multiply $1-|s|$ by $1+|s|\le2$. If $|s|>1$, then $\delta<0$. Consequently, summing over $i$ gives
$$
 B\ \ge\ \tfrac N2\,\delta.
$$

For $0<p<2$ let $q=p/2$. For $0<t\le1$, convexity of $t\mapsto t^{q-1}$ gives $t^{q-1}\ge1+(1-q)(1-t)$ by its tangent line at one. Thus $t^q-t\ge(1-q)t(1-t)$, also at $t=0$. Consequently,
$$
 F_p(X)-F_p(A_N)\ \ge\ -\tfrac12\delta+\tfrac{2-p}{8}B.
$$
When $\delta\le0$ this is nonnegative. When $\delta>0$ the preceding parity bound makes it nonnegative for $p\le 2-8/N$. Hence $p(N)\ge2-8/N$. This remains valid if $2-8/N\le0$, as the defining condition for any such cutoff is vacuous.

## A stronger lower bound from the second moment

Let $M=\sum_i u_i u_i^{\mathsf T}$. It is a positive semidefinite real symmetric $2\times2$ matrix with trace $N$. Let its eigenvalues be $N-\mu\ge\mu\ge0$, and choose a unit vector $e$ for the larger eigenvalue. Expanding the trace of $M^2$ gives
$$
 B=N^2-\operatorname{tr}(M^2)=2\mu(N-\mu).
$$
Round the $N$ numbers $e\cdot u_i$ to signs as before. Let $r_i=1-|e\cdot u_i|$ and $D=\sum_i r_i$. The parity of the sum of signs gives $1\le |s|+D$. Since $0\le r_i\le1$ and $\sum_i(e\cdot u_i)^2=N-\mu$,
$$
 \mu=\sum_i r_i(2-r_i)=2D-\sum_i r_i^2\ge D.
$$
If $D\ge1$, then $\delta\le1\le\mu$. If $D\le1$, then $|s|\ge1-D\ge0$ and
$$
 \delta\le2D-D^2\le 2D-\sum_i r_i^2=\mu,
$$
since the cross terms in $D^2$ are nonnegative. Thus $\delta\le\min\{1,\mu\}$. If $\mu\le1$, we have $B=2\mu(N-\mu)\ge2(N-1)\mu$. If $1\le\mu\le N/2$, the product $\mu(N-\mu)$ is at least $N-1$. In both cases
$$
 B\ge 2(N-1)\delta.
$$
Substitution in the energy estimate proves $p(N)\ge2-2/(N-1)$.

## A competing configuration

Replace two copies of $(1,0)$ in $A_N$ by $(\sqrt3/2,1/2)$ and $(\sqrt3/2,-1/2)$. This is possible even for $k=1$. The sum of their doubled-angle vectors is $(1,0)$, while the two removed vectors contributed $(2,0)$. The new configuration $Y_N$ therefore has $s=0$, so $F_2(Y_N)=F_2(A_N)-1/2$.

For $0\le\varepsilon\le1$ and $0\le r\le1$,
$$
 0\le r^{2-\varepsilon}-r^2\le\varepsilon(r-r^2)\le\varepsilon/4.
$$
For $0<r\le1$ this follows from convexity of the exponential in the exponent between $1$ and $2$. At zero the two powers vanish. Inner products between two unchanged vectors belong to $\{0,1\}$, so they contribute no increase when the exponent drops. At most $N(N-1)-(N-2)(N-3)=4N-6$ ordered off-diagonal pairs involve a changed vector. Set $\varepsilon=1/(2N)$. Then
$$
 F_{2-\varepsilon}(Y_N)-F_{2-\varepsilon}(A_N)
 \le -\tfrac12+(4N-6)/(8N)<0.
$$
Thus no $p_0>2-1/(2N)$ satisfies the defining minimization property. This proves the claimed upper bound.

## Scope and related work

The Left to Solve step `arxiv-2212.04444.R1.H2` asks for the limit alone. The Lean development targets it using $2-8/N\le p(N)\le2$, with the upper estimate obtained from the quadratic-energy comparison. The improved constants in this note are separate paper arguments. A kernel audit of H2 only certifies the Lean development. The sibling step H1 asks for monotonicity in $k$.

[Ben-Av, Chen, Goldberger, Kang and Okoudjou, *Phase transitions for the minimizers of the p-frame potentials in the plane*](https://arxiv.org/pdf/2212.04444#page=12) give the threshold definition and the two claims in Conjecture 3.3. Their Theorem 1.1 establishes an $N$-independent range through $\log3/\log2$ for the repeated axes. Their Theorem 3.2 controls the normalized second moment of minimizers as $N$ grows. [The journal version appeared in 2024](https://doi.org/10.1137/22M1539915).

[Glazyrin and Park, *Repeated minimizers of p-frame energies*](https://arxiv.org/pdf/1901.06096#page=9) established the fixed planar cutoff $1.3$ in Theorem 4.2. Conjecture 5.1 proposes convergence to two more generally and the subsequent discussion explicitly asks for an elementary argument in the planar case. The $m$-dependent bound in their Theorem 3.2 concerns $N=d+m$ with $m<d$. In fixed dimension two it does not yield an increasing cutoff for an unbounded sequence of odd sizes.

The general conjecture first appeared as [Josiah Park, *Frame Potentials and Orthogonal Vectors*, Conjecture III.1](https://arxiv.org/pdf/1902.09443#page=3). Searches on 10 December 2026 using the paper title, the names of the authors, the transition notation and citations to the journal DOI did not locate an intervening proof of the planar limit. Crossref and Semantic Scholar returned zero indexed citations to the journal record. [OpenAlex](https://openalex.org/W4401034835) returned one, [Bilyk et al., *Optimizers of three-point energies and nearly orthogonal sets*](https://arxiv.org/abs/2303.12283), which considers a different energy. Citation coverage is incomplete, so this search does not establish priority.
