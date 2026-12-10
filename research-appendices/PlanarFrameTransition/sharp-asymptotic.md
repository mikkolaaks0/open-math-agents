# The leading constant of the first planar transition

This mathematical supplement uses the notation of `proof.md`. Here $N=2k+1\to\infty$. The limit below concerns odd $N$. It is a paper argument, separate from the formal H2 target.

**Theorem.** For the first transition exponent of the repeated coordinate axes,
$$
 \lim_{k\to\infty}(2k+1)\bigl(2-p(2k+1)\bigr)=\frac1{\log 2}.
$$
All logarithms are natural. Adopt $0\log0=0$.

## An entropy lower bound for arbitrary configurations

Put $H=\sum_{i,j}-t_{ij}\log t_{ij}$ and $L=\log 2$. The diagonal contributes zero. Recall $B=\sum_{i,j}(1-d_{ij}^2)$ and $\delta=1-|s|^2$. The main note gives $B=2\mu(N-\mu)\ge2(N-1)\delta$ with $0\le\mu\le N/2$. For every configuration with $\delta>0$ we will show the explicit finite-size bound
$$
 H\ge\bigl((N-1)L-64(1-L)\bigr)\delta.\tag{1}
$$

First, write $f(d)=-[(1+d)/2]\log[(1+d)/2]$. On $[-1,1]$ one has
$$
 \begin{aligned}
 f(d)+f(-d)&=L-\sum_{j\ge1}\frac{d^{2j}}{(2j-1)(2j)}\ \ge\ L(1-d^2),\\
 f(d)-f(-d)&=(L-1)d+\sum_{j\ge1}\frac{d^{2j+1}}{(2j)(2j+1)}.
 \end{aligned}
$$
These identities follow by integrating the power series for $\log(1+d)$, or by expanding $(1+d)\log(1+d)$. The series are absolutely convergent at both endpoints. In the first sum the coefficients add to $L$, as is seen by setting $d=1$. For each positive integer $m$,
$$
 \sum_{i,j}d_{ij}^{m}=\left\|\sum_i u_i^{\otimes m}\right\|^2\ge0
$$
by expansion in the ordinary tensor product with its Euclidean inner product. Adding the two displayed series and summing over pairs therefore gives
$$
 H\ge \tfrac12 LB-\tfrac12(1-L)|s|^2.\tag{2}
$$
We also have $H\ge B/4$ since $-t\log t\ge t(1-t)$ on $[0,1]$.

We first treat the case $0<\mu\le1/32$. The positivity of $\delta$ implies $\mu>0$ by the geometric estimate in the main note.

Choose a unit principal eigenvector $e$ as in the main note and divide the $u_i$ into positive and negative groups according to the sign of $e\cdot u_i$ (zero can be put in the first group). Let $m,n$ be their sizes, with the larger group named first. Rounding the projections shows
$$
 m-n\le |s|+\sum_i(1-|e\cdot u_i|)\le |s|+\mu<1+\mu.
$$
Since $m-n$ is odd and $\mu\le1/32$, we have $m=n+1$. Denote the vector sums in the two groups by $P,Q$, so $P+Q=s$. Since $|Q|\le n$, we have $|P|\le n+|s|$. Thus
$$
 m^2-|P|^2\ge(1-|s|)(N+|s|)
 =\delta\frac{N+|s|}{1+|s|}\ge\delta\frac{N+1}{2}.
$$
For **both orders** of a pair lying in opposite groups this implies
$$
 \sum_{\mathrm{cross}}t_{ij}=mn+P\cdot Q
 =\tfrac12\bigl(-\delta+(m^2-|P|^2)+(n^2-|Q|^2)\bigr)
 \ge\tfrac14(N-1)\delta.
$$
For any cross pair, the two vectors are close to opposite ends of the principal axis. Indeed, $|u_i-\operatorname{sign}(e\cdot u_i)e|^2=2(1-|e\cdot u_i|)\le2\mu$, hence $t_{ij}=|u_i+u_j|^2/4\le2\mu$. Consequently
$$
 H\ge \tfrac14(N-1)\delta\log\frac1{2\mu}\ge (N-1)L\,\delta,
$$
where $2\mu\le1/16$ gives the last inequality.

Now suppose $\mu>1/32$. If $\delta\le1/128$, then $H\ge B/4=\mu(N-\mu)/2\ge\mu N/4>N/128\ge N\delta$, which implies (1). If $\delta>1/128$, substitute $B\ge2(N-1)\delta$ in (2). The correction term in (2) is at most $(1-L)/2$, since $|s|^2<1$. This is at most $64(1-L)\delta$. All cases prove (1).

For fixed $c>1/L$ put $p=2-c/N$. When $N$ is large, $p>0$, and the tangent bound $\exp z\ge1+z$ gives $t^{p/2}\ge t+(c/(2N))(-t\log t)$ on $[0,1]$. The elementary energy identity gives
$$
 F_p(X)-F_p(A_N)\ge-\delta/2+cH/(2N).
$$
For large enough $N$, $c((N-1)L-64(1-L))/N>1$. The last quantity is therefore nonnegative for $\delta>0$ by (1), and it is nonnegative for $\delta\le0$ by $H\ge0$. Every smaller positive exponent also works, because all inner products have absolute value at most one and the axes have constant energy. We conclude that $p(N)\ge2-c/N$ for all sufficiently large odd $N$.

## An asymptotically matching competitor

Set $r=1/(2k)$ and use the following doubled-angle vectors. Take one copy of $(0,1)$, $k$ copies of $(\sqrt{1-r^2},-r)$, and $k$ copies of $(-\sqrt{1-r^2},-r)$. Every unit vector has a unit-vector preimage under the doubled-angle map. This gives a planar configuration $Y_N$ with $s=0$, so $F_2(Y_N)-F_2(A_N)=-1/2$.

There are $4k$ ordered pairs between the exceptional vector and the other vectors, each with squared inner product $b=(1-r)/2$. The $2k^2$ ordered pairs between the two large groups have squared inner product $r^2$. Within either large group all inner products have absolute value one. For each fixed $0<c<1/L$, put $p=2-c/N$. We obtain the exact difference
$$
 F_p(Y_N)-F_p(A_N)=-\tfrac12+4kb\bigl(e^{-c\log b/(2N)}-1\bigr)
 +2k^2r^2\bigl(e^{-c\log r/N}-1\bigr).
$$
Here $b\to1/2$ and $N(e^{x_N/N}-1)\to x$ whenever $x_N\to x$. Thus the first correction tends to $cL/2$. In the second term $2k^2r^2=1/2$ and $-\log r/N=\log(2k)/(2k+1)\to0$. The limiting difference is $(cL-1)/2<0$. Consequently $p(N)\le2-c/N$ for all sufficiently large odd $N$. Letting $c$ approach $1/L$ from below and above in the two inequalities proves the theorem.
