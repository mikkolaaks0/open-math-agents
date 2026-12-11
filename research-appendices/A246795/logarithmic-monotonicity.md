# An eight-interval proof that the projected prime endpoints increase

Let $p=p_j$ and $q=p_{j+1}$. If $d>0$ and $p+d\le q$, then

$$\log q-\log p\ge\log(1+d/p)\ge \frac d{p+d}.$$

The second inequality follows by applying $\log t\le t-1$ to $t=p/(p+d)$. Directly comparing $\log(p^{1+1/j})$ and $\log(q^{1+1/(j+1)})$ now shows that

$$ (p+d)\log p<dj(j+2)\quad\Longrightarrow\quad
 p^{1+1/j}<q^{1+1/(j+1)}.$$

For $j=1$ use $p=2$, $q=3$, $d=1$ and $\log2<1$. For $j\ge2$ consecutive odd primes give $d=2$.

## Large primes

For $p\ge3275$, set $L=\log p\ge8$. The elementary Chebyshev bound $p\le3jL$ follows as in the density note. The bound $5L^3\le e^L=p$ follows from $5\cdot8^3<(27/10)^8<e^8$ and $L/8\le\exp((L-8)/3)$. Therefore

$$9(p+2)L^3\le\frac95(p+2)p<2p^2\le18j^2L^2.$$

Dividing gives $(p+2)L<2j^2<2j(j+2)$, proving the result. [Detailed elementary density estimate](monotonicity.md)

## The eight remaining intervals

For each range $u\le p\le v$ the table gives $m=\pi(u-1)+1$ and an integer $k$ with $v\le(8/3)^k<e^k$. Because $p$ itself is prime, $j\ge m$. The last two columns certify $(p+2)\log p<2j(j+2)$.

| $u$ | $v$ | $m$ | $k$ | $(v+2)k$ | $2m(m+2)$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 5 | 2 | 2 | 14 | 16 |
| 6 | 13 | 4 | 3 | 45 | 48 |
| 14 | 29 | 7 | 4 | 124 | 126 |
| 30 | 55 | 11 | 5 | 285 | 286 |
| 56 | 127 | 17 | 5 | 645 | 646 |
| 128 | 359 | 32 | 6 | 2166 | 2176 |
| 360 | 660 | 73 | 7 | 4634 | 10950 |
| 661 | 3274 | 121 | 9 | 29484 | 29766 |

The largest prime-counting query in this proof only concerns integers below 661. The [exact integer verifier](verify_monotone_ranges.py) checks the table entries by division and powers.
