# Strict increase of the projected prime endpoints

For the one-based prime sequence let $x_j=p_j^{1+1/j}$. Then $x_{j+1}>x_j$ for every $j\ge1$. The argument below proves monotonicity using an elementary Chebyshev bound. The upper jump

$$x_{j+1}-x_j<p_{j+1}-p_j+2\qquad (x_{j+1}>200)$$

also follows on applying Dusart’s prime-interval theorem. The latter is the only external arithmetic estimate used for the upper jump. [Dusart, 1998, Theorem 1.9](https://piyanit.nl/wp-content/uploads/2021/02/T1998_pierre_dussart.pdf#page=36)

## Elementary density bound

For $p\ge3275$ put $L=\log p$ and $t=\sqrt p\ge57$. From $\log32<7/2$ and $\log(t/32)\le t/32-1$ we get $L\le5+t/16\le t/6$. Hence $2tL\le p/3$. Also $\log(p+1)\le L+1\le p/64$. The elementary Chebyshev inequalities

$$p\log2-2\sqrt p\log p-\log(p+1)\le\vartheta(p)\le\pi(p)\log p$$

and $\log2>69/100$ now imply $p\le 3\pi(p)L$. This adapts the argument for the range $p\ge16384$ in the accepted A246780 R3 reduction. [Project proof, namespace PrimeRecordDensity](https://github.com/lefttosolve2/open-math-agents/blob/7045fceedf157e73934e95d1687cf2a3e0e6999d/reductions/oeis-a246780.R3.lean)

## Change in width

Write $p=p_j$, $g=p_{j+1}-p_j$, and $w_j=x_j-p_j$. For $p\ge3275$ we have $L\ge8$, since $e^8<(11/4)^8<3275$. The sum of the Taylor terms of $e^L$ of degrees zero through eleven bounds both $40L^2$ and $5L^3$ from above. After substituting $L=8+z$, the two polynomial differences have nonnegative coefficients. For $0\le u\le1/12$,

$$e^u\le \frac{1}{1-u}\le 1+\frac{12}{11}u.$$

Take $u=L/j$ and $v=L/(j+1)$. The density bound gives $0\le v\le u\le 3L^2/p\le 3/40$. In particular $e^u\le12/11$. From $1+(v-u)\le e^{v-u}$ we obtain $e^u-e^v\le(12/11)(u-v)$. When $j$ increases by one at fixed $p$, the loss in $p(e^{L/j}-1)$ is at most

$$\frac{12}{11}\,\frac{pL}{j(j+1)}\le \frac{108}{11}\,\frac{L^3}{p}\le\frac{108}{55}<2.$$

For a fixed index $j+1$ the width increases with the base $p\ge1$. Thus $w_{j+1}-w_j>-2$. The odd primes $p_j,p_{j+1}$ differ by at least 2, proving strict increase of $x_j$ throughout the large-prime range.

For the upper estimate use Dusart’s $g\le p/(2L^2)$. Put $a=1/j$ and $r=L^2/p$. Then $a\le3r/8<1/100$. For $p\le t\le p+g\le3p/2$, we have $\log t\le L+1/2\le17L/16$, so $a\log t\le51r/16<1/12$. The derivative of the width in the base variable obeys

$$\frac{d}{dt}(t^{1+a}-t)=(1+a)t^a-1\le
\left(\frac38+\frac{101}{100}\frac{12}{11}\frac{51}{16}\right)r
=\frac{17103}{4400}r<\frac{79}{20}r.$$

Multiplying by the gap $g$ bounds the increase at fixed $j$ by $79/40<2$. Increasing $j$ decreases the width at fixed base, proving the upper jump.

## Small primes and necessity

For $p<3275$ the 462 successive pairs ending at $p_{463}=3299$ are covered by the exact arithmetic certificates described in [the finite-window calculation](geometry.md). If a record index $N$ has a witness $m$ in A246795, put $i=N-m$. By the prime-counting equivalence, $p_N<x_i$, while monotonicity and $i\le N-1$ give $x_i\le x_{N-1}$. Thus the predecessor condition $p_N<x_{N-1}$ is necessary for every witness. The same necessity argument holds for any $N\ge2$ that admits a witness.
