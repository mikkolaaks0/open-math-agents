# Consecutive comparisons at thirteen and fifteen vectors

We continue the [moment argument](further-comparisons.md) for the planar first transition, proving
$$
 p(11)<362/191\le p(13),\qquad p(13)<170/89\le p(15).
$$
The [integer checker](further-comparisons-check.py) uses $(n,q,r_{\rm test})=(13,181/191,2/25)$ and $(15,85/89,9/133)$. Its upper bound on the smaller size uses the same three-direction configuration as the preceding note. It suffices to add an alternative lower bound $2C\ge1-s^2$ wherever the existing even moments are insufficient. Throughout, $M=n-1$, $t=r(2-r)$, $v=\sqrt t$, $w=\sqrt{s^2-z^2}$, and $u=\mu-t$. The exceptional vector $e$ has principal and perpendicular coordinates of absolute values $1-r$ and $v$. Define $\rho=\min(s,(1-r)z+vw)$. Then $e\cdot S\le\rho$.

## Separate the exceptional row

Write $\alpha=2^{1-q}-1,\ c=1-q2^{1-q}>0,\ a_1=\alpha-2^{1-q}q(1-q)/2$. Put $G(d)=2[((1+d)/2)^q-(1+d)/2]$. As before its even part is bounded below by $\alpha(1-d^2)+a_1d^2(1-d^2)$. The odd part has linear coefficient $-c$; all higher odd coefficients are positive and sum to $c$, by the vanishing of the odd part at $d=1$. Consequently if $|d|\le A\le1$,
$$
 G(d)\ \ge\ \alpha-(\alpha+c)d^2-cd+
       [a_1(1-A^2)+c(1-A)]d^2 .
 \tag{8}
$$
Indeed the odd tail is at least $-c|d|^3\ge-c A d^2$.

For $d_j=e\cdot u_j,\ j\ne i_0$, write $H=\sum d_j^2=M-\mu-(n-2\mu)t$, by the principal-axis identity. One may use $A=1$; a sharper value is $A=\min(1,1-r+\sqrt{u})$, because the perpendicular coordinates of remaining vectors have absolute values at most $\sqrt u$. Summing (8) in both directions gives an exceptional-row contribution at least
$$
    2\alpha M-2(\alpha+c)H+2c(1-\rho)
          +2[a_1(1-A^2)+c(1-A)]H .
 \tag{9}
$$

## Opposite-sign pairs among the remaining vectors

Use the alternative bound only if $u<1$ and $z+1-r+u<2$. The absolute value of the rounded sign sum of the $M$ remaining principal coordinates is then less than two. In fact their true sum has absolute value at most $z+1-r$, and the rounding error is at most $u$. Since $M$ is even the two sign groups have equal size. Let $P,Q$ be their vector sums and $k=M/2$. Their ordered cross mass satisfies
$$
 2\sum_{\rm cross}t_{ij}
 =2k^2+2P\cdot Q
 =|P+Q|^2+(k^2-|P|^2)+(k^2-|Q|^2)
 \ge |S-e|^2\ge 1+s^2-2\rho .
$$
All these cross pairs satisfy $t_{ij}\le u/2$, by the two-coordinate calculation in the [seven-vector note](second-comparison.md). If a nonnegative $U\le 1$ bounds $2t_{ij}$ for all these pairs, their contribution to $2C$ is at least
$$
 \ell(U)\max(0,1+s^2-2\rho),\qquad
 \ell(U)=2(1-q)\sum_{\substack{1\le h\le13\\ h\ {\rm odd}}}
 \frac{1}{h}\left(\frac{2-U}{2+U}\right)^h .
 \tag{10}
$$
For $0<U\le1$, the logarithm series bounds $\ell(U)\le(1-q)\log(2/U)\le (U/2)^{q-1}-1$. If $U=0$ the cross mass and $\max(0,1+s^2-2\rho)$ both vanish. The contributions of all same-sign pairs left out of (9)–(10) are nonnegative.

## Variance bounds for fifteen vectors

Write $Y=\sum_{j\ne i_0} y_j$, $m=Y/M$, $V=\sum_{j\ne i_0}(y_j-m)^2=u-Y^2/M$. We have $|Y|\ge(v-w)_+$, where $x_+=\max(0,x)$. If $u<1$, so that the sign groups have equal size under our test above, the following improve the box bounds. Set $g=|z-(1-r)|$.

* Since $\sum_{\rm rest}\sigma_j=0$ for the signs $\sigma_j$, the absolute sum of the remaining parallel coordinates is at most $\sum_{\rm rest}|\sqrt{1-y_j^2}-\sqrt{1-m^2}|$. In this sentence the absolute sum means $|\sum_{\rm rest} x_j|$. This is at least $g$ by the reverse triangle inequality. Divide each difference of squares by a denominator at least $2\sqrt{1-u}$. Cauchy–Schwarz gives $\sum |y_j^2-m^2|\le\sqrt{V}\sqrt{\sum(y_j+m)^2}\le2\sqrt{Vu}$. Hence $Vu\ge(1-u)g^2$.
* The bulk principal sum has absolute value at most $u$ by sign cancellation. The eigenvector equation yields $\sum_{\rm rest} x_j y_j=-x_{i_0}y_{i_0}$. Therefore $MV\ge(\sum_{\rm rest} x_j(y_j-m))^2 \ge [(1-r)v-(w+1)u/M]_+^2$. Here $|m|\le(w+1)/M$ and $\sum_{\rm rest}x_j^2\le M$.
* The squared perpendicular coordinates of two remaining vectors sum to at most $(\sqrt{2u/M}+\sqrt V)^2$, by decomposing the pair as $(m,m)+(y_i-m,y_j-m)$. We may therefore take $U=\min\{u,(\sqrt{2u/M}+\sqrt V)^2\}$ in (10). For $n=13$ we use only $U=u$.

## Exact bounds

At $n=13$ and $15$ the moment bound (6) in the preceding note uses 16 and 24 positive even-moment coefficients beyond its constant index, respectively. If this check fails on a box, the checker attempts (9) plus (10). For (9) the positive constant coefficient and $c$ in the terms $2c(1-\rho)$ and the square bracket round down; the loss coefficient $\alpha+c$ rounds up. The check uses upper bounds for $\rho,H,A$ in subtracted terms and a lower bound for $H$ in the positive bracket. For (10) the upper bound for $U$ gives a lower bound for each positive summand. All such bounds round outwards on a grid with unit $2^{-19}$. Where a new geometric estimate rules out the entire box, the checker discards the box as infeasible. The initial (13-vector) implementation uses $A=1$ in (8).

| $n$ | Passing boxes | Infeasible boxes | Subdivisions |
|---|---:|---:|---:|
| 13 | 15,485 | 8,359 | 23,843 |
| 15 | 5,636 | 2,100 | 7,735 |

These are complete interval verifications under the stated geometry, in exact integer arithmetic. They prove the two stated consecutive comparisons.
