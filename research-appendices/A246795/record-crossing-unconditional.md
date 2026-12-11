# An elementary crossing criterion for record prime gaps

Put $p=p_j,\ q=p_{j+1},\ g=q-p,\ x_j=p_j^{1+1/j}$ and $w_j=x_j-p_j$. For every $j\ge2$ with $x_{j+1}>200$,

$$w_{j+1}-w_j<2 \quad\text{or}\quad w_{j+1}\le g.$$

Together with the strict increase of $x_j$, this proves the predecessor characterization for every record index using elementary inequalities and finite integer certificates alone.

## Large steps

Set $L=\log p$ and suppose $p\ge3275$. The elementary Chebyshev bound $p\le3jL$ and the derivative estimate from the monotonicity note show that *if* $2L^2g\le p$, then $w_{j+1}-w_j\le79/40<2$. The following argument covers each situation in which this numerical hypothesis might fail. [Chebyshev and derivative calculations](monotonicity.md)

For any prime $q=p_{j+1}\ge3275$ let $T=\log q$ and $v=T/(j+1)$. The same density and Taylor bounds give $v\le3T^2/q\le3/40<1/12$. Therefore

$$w_{j+1}=q(e^v-1)\le \frac{12}{11}qv\le\frac{36}{11}T^2.$$

Suppose first $p\ge2^{20}$. Then $L\ge13$, since $e^{13}<(11/4)^{13}<2^{20}$. For every $L\ge13$,

$$10L^4\le e^L.$$

Indeed $e^{13}>(8/3)^{13}>10\cdot13^4$ and $L/13=1+(L-13)/13\le \exp((L-13)/4)$. If $g\le p$, then $T\le \log(2p)\le(9/8)L$. Consequently $w_{j+1}\le(36/11)(9/8)^2 L^2<5L^2\le p/(2L^2)$. In particular $w_{j+1}<g$ whenever $2L^2g>p$. If $g>p$, then $q<2g$. As $40T^2\le q$, we again have $w_{j+1}\le(36/11)q/40<g$. This avoids a short-interval prime theorem and even avoids using Bertrand’s postulate.

## The finite transition

For $3275\le p<2^{20}$, the file `local-gaps.json` verifies $2L^2g\le p$ directly. It specifies 1,509 successive intervals $[a,b)$, starting at 3275 and ending at 1050253. Each right endpoint $b$ is prime. For every interval an integer $k$ certifies

$$b^{16}500^k\le1359^k,\qquad 2k^2(b-a)\le256a.$$

Since $1359/500<e$, the first inequality proves $\log b\le k/16$. For any prime $p\in[a,b)$ the next prime is at most $b$, and thus $2(\log p)^2g\le 2(k/16)^2(b-a)\le a\le p$. The standalone verifier uses trial division through the integer square root of each endpoint and exact integer powers throughout. Running `python verify_local_gaps.py` reproduces the finite check independently of the generator.

When $p<3275$, the 462 initial steps verify the first alternative whenever $x_{j+1}>200$. [Exact small-prime enclosures](geometry.md)

## Application

Let $N\ge2$ be a record index with $p_N>200$ and $p_N<x_{N-1}$. Choose the least $i$ for which $p_N<x_i$, so $i<N$. Put $j=i-1$. Here $j\ge2$, $x_j\le p_N$, and $g_N\ge g_j+2$ since both gaps are even and $N$ sets a strict record.

If $w_i-w_j<2$, then $x_i<x_j+g_j+2\le p_N+g_N=p_{N+1}$. If $w_i\le g_j$, then $x_i=p_i+w_i\le p_N+g_j<p_{N+1}$. In either case $p_N<x_i\le p_{N+1}$, so the exact count $A182134(i)=N-i$ follows. The five record primes at most 200 have explicit witnesses. Necessity follows from strict increase of the projected endpoints. Thus the original existential at each record prime is equivalent to Firoozbakht’s inequality immediately before that prime. Whether this inequality holds at every such predecessor remains open.
