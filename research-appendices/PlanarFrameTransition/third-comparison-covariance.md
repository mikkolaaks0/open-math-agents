# Seven and nine vectors by centered covariance

The first planar frame-potential transitions satisfy
$$
p(7)<\frac{1841}{1000}\le p(9).
$$
The proof uses the notation of [the finite bounds](proof.md) and [the five-to-seven comparison](second-comparison.md). The accompanying [rational interval checker](third-comparison-check.py) independently verifies the numerical inequalities used below. The comparison is a computer-assisted paper proof.

## A competitor below the nine-vector cutoff

Put $q=1841/2000$. The three-plus-three configuration with a single outlier has doubled-angle vectors $(0,1)$, three copies of $(\sqrt{1-r^2},-r)$ and three copies of $(-\sqrt{1-r^2},-r)$, where $r=1283/10000$. Write $b=(1-r)/2$. The ordered-pair energy difference at exponent $2q$ is
$$
2\cdot3\left(3r^{2q}+2b^q-1\right).
$$
The checker verifies $3r^{2q}+2b^q<1$ by rational upper bounds on both powers. Each bound comes from raising it to the relevant denominator power and comparing positive integers. Continuity gives a competitor with strictly lower energy at an exponent below $2q$ as well.

## Energy and geometry at nine vectors

Write $N=9$, $M=N-1$, $S=\sum_i u_i$, $s=|S|$, $\delta=1-s^2$, $d_{ij}=u_i\cdot u_j$, and $t_{ij}=(1+d_{ij})/2$. Let $\mu$ be the smaller eigenvalue of $\sum_i u_i u_i^{\mathsf T}$. Put $B=2\mu(N-\mu)$ and $E=\sum d_{ij}^2(1-d_{ij}^2)$. The binomial-series argument of the preceding comparison applies to the present $q$, giving
$$
2C\ge \alpha B+\gamma E-\beta s^2,\qquad C=\sum(t_{ij}^q-t_{ij}),
$$
where $z_0=2^{1-q}$, $\alpha=z_0-1$, $\gamma=\alpha-z_0q(1-q)/2$, and $\beta=1-z_0[q+(3/4){q\choose 3}]$. The checker uses rational lower bounds for $\alpha,\gamma$ and a rational upper bound for $\beta$, obtained from a lower enclosure of $z_0$ and the signs of its coefficients.

We take $s<1$, since $C\ge0$. Use eigenvector coordinates $(x_i,y_i)$ with $\sum y_i^2=\mu$ and $\sum x_i y_i=0$. Let $z=|\sum_i x_i|$ and $r=\max_i(1-|x_i|)$. Then $0\le z\le s\le1$ and $0\le r\le1$. The preceding sign-rounding argument gives
$$
\mu\ge\max\{1-s^2,(2-r)(1-z)\}.
$$
The same small-$\mu$ argument also works at size $N$. Put $\tau(s)=2[M/(N+s)]^{13}$. When $\mu\le\tau(s)<1$, rounding the projections gives sign groups of sizes five and four, since the absolute signed count is at most $s+\mu<2$. The sum of $t_{ij}$ over both directions of all cross pairs is at least $4(1-s)$. Each cross pair satisfies $t_{ij}\le\mu/2$, and $13(1-q)\ge1$ gives $t_{ij}^q-t_{ij}\ge t_{ij}(1+s)/M$. Therefore $2C\ge\delta$. We can use $\mu\ge\tau(s)$ in the remaining region.

Pick an index attaining $r$, and orient each coordinate so that this vector has coordinates $(c,v)$ with $c=1-r$ and $v=\sqrt{r(2-r)}$. Put $R=\mu-v^2$. The remaining $M$ coordinates have sums $A=\pm z-c$ and $T=\pm\sqrt{s^2-z^2}-v$. Their mixed sum is $-cv$. By centering both coordinate lists and applying Cauchy–Schwarz,
$$
(-cv-AT/M)^2\le
\Big(\sum_{j\ne *}x_j^2-A^2/M\Big)
\Big(R-T^2/M\Big)\le M(R-T^2/M).
$$
Thus $\mu\ge v^2+T^2/M+(-cv-AT/M)^2/M$. The signs in $A,T$ can be chosen independently when taking a lower bound.

## Separating the quartic correction

For pairs of vectors other than the chosen index, $1-d_{ij}^2=(x_i y_j-x_j y_i)^2\le 2R$. The total defect from these pairs is
$$
B_{\rm bulk}=B-2(M-D_2),\qquad D_2=\sum_{j\ne *}d_{*j}^2=c^2(N-\mu)+v^2\mu-1 .
$$
The equality for $D_2$ uses the diagonal second-moment matrix and subtracts the chosen diagonal entry. The bulk contribution to $E$ is at least $B_{\rm bulk}\max(0,1-2R)$.

If $R<v^2$, then every other $|y_j|\le\sqrt R$ and
$$
|d_{*j}|\le c\sqrt{1-R}+v\sqrt R.
$$
Indeed $c\sqrt{1-y^2}+vy$ increases for $0\le y\le v$. Write $D_{\max}$ for this bound, with $D_{\max}=1$ if $R\ge v^2$. The chosen row and column contribute at least $2D_2(1-D_{\max}^2)$ to $E$. Hence
$$
E\ge B_{\rm bulk}\max(0,1-2R)+2D_2(1-D_{\max}^2).
$$

## Exact interval certificate

The [checker](third-comparison-check.py) partitions $(s,z,r,\mu)$ with $s,z,r\in[0,1]$ and $\mu\in[0,2]$, discarding boxes inconsistent with the geometric lower bounds. For $\mu\ge2$ the simple bound $E\ge B\max(0,1-2\mu)$ suffices. In the retained boxes it uses the usual inclusion bounds for interval arithmetic and square roots rounded outwards on a dyadic grid. The simple bound uses the increasing function $2x(N-x)[\alpha+\gamma\max(0,1-2x)]$. On $[0,1/2]$ its derivative divided by two is at least $(N-1)\alpha-N\gamma>0$. On $[1/2,N/2]$ monotonicity follows from that of $x(N-x)$.

When this simple bound is insufficient, the checker lower bounds $B$, $B_{\rm bulk}$ and $D_2$ over the current box and upper bounds $R$ by $R_{\rm hi}$. If $R_{\rm hi}$ is below the lower endpoint of $v^2$, it substitutes $R_{\rm hi}$ into the increasing bound for $D_{\max}$ and rounds the square roots upwards. Otherwise it uses one. The final box comparison is
$$
\alpha B+\gamma E\ge 1-(1-\beta)s^2.
$$
Every step uses exact fractions and integer powers. The run certifies 3,313 boxes, discards 972 infeasible boxes, and uses 4,284 subdivisions with maximum depth 30. Thus $2C\ge\delta$ at $p=2q$ for every nine-vector configuration. Monotonicity of the potential in its exponent with constant axis energy gives $p(9)\ge2q$.
