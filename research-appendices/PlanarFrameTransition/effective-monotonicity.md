# An explicit starting index for strict increase

The stability argument in [Consecutive differences](eventual-monotonicity.md) gives the following effective result with coarse constants.

**Theorem.** For every odd $N\ge100001$,
$$
 p(N)-p(N-2)>0.19/N^3.
$$
Together with $p(3)\le p(5)$, this reduces full monotonicity to the 49,997 consecutive comparisons with upper endpoint $N=7,9,\ldots,99999$. None of those comparisons is settled by this reduction alone.

We use the notation and inequalities of the preceding [stability proof](eventual-monotonicity.md) and [entropy estimate](sharp-asymptotic.md). All decimal constants in inequalities below denote exact terminating decimals. We use $0.693<L=\log 2<0.694$.

## A quantitative competitor

Put $c=(1-1/4000)/L<1.45$, $r=1/(N-1)$ and $b=(1-r)/2$. At exponent $2-c/N$ the trial configuration from the leading-constant argument has discrepancy
$$
 -\tfrac12+(N-2)(e^x-1)+\tfrac12(e^y-1),\qquad
 x={c(-\log b)\over2N},\quad y={c\log(N-1)\over N}.
$$
Here $0\le x<1/N$, since $-\log b\le L+2r$. Using $e^z-1\le z/(1-z)$ for $0\le z<1$, we have
$$
 (N-2)(e^x-1)\le(cL/2+cr)(1+2/N)\le cL/2+3/N.
$$
The last bound uses $c<1.45$ and $r=1/(N-1)$. Because $\log t/t$ decreases for $t\ge10^5$, $y<0.000168$, so $(e^y-1)/2<0.000085$. The sum of this error and $3/N$ is less than $0.000115<1/8000$. Since $cL/2=1/2-1/8000$, the trial configuration strictly beats the axes.

Take $p=p(N)+N^{-4}$, $\epsilon=2-p$, and a configuration with $D_N(X,p)<0$. The preceding bound gives $N\epsilon\ge c-N^{-3}>0$, hence
$$
 H<\delta/\epsilon \le 1.00026\,LN\delta.
\tag{1}
$$
Here $H,\delta$ are the entropy and moment deficit of $X$. In particular $\delta>0$. We have $0<\delta\le\mu$ and $N\mu/4\le H$, giving $\mu<2.8$.

## An explicit exceptional point

The quartic slack $E=\sum_{i,j}d_{ij}^2(1-d_{ij}^2)$ satisfies
$$
 E/12\le 2H-2L\mu(N-\mu)+(1-L)|s|^2
 \le 2LN(0.00026)+2L(2.8)^2+1.
$$
It follows that $E/N<0.0058$. The same inequality with $E\ge0$, together with (1), yields
$$
 \mu\le1.00026\,\delta+((2.8)^2+1/(2L))/N<\delta+0.00035.
\tag{2}
$$
As in the stability proof we can take a row with row defect at most $2B/N\le4\mu<11.2$ and quartic row sum at most $2E/N<0.0116$. Set $v$ equal to its unit vector and $c_i=v\cdot u_i$, and call $i$ regular when $c_i^2\ge1/2$. Both $\sum_{\rm reg}(1-c_i^2)$ and $\sum_{\rm exc}c_i^2$ are less than $0.0232$. The number $J$ of exceptional points is at most 22 by the row defect.

With $\nu=\sum_i(1-c_i^2)$, one has $|\nu-J|<0.0232$. The off-diagonal entry in the associated two-dimensional matrix obeys
$$
 |b'|\le\sqrt{0.0232N}+\sqrt{22\cdot0.0232}
$$
by Cauchy–Schwarz on the two groups. Consequently
$$
 0\le\nu-\mu=(b')^2/(N-\nu-\mu)<0.0240,
$$
since $\nu<11.2,\ \mu<2.8,\ N\ge10^5$. If $J=0$ then $\mu\le\nu<0.0232<1/32$. The small-$\mu$ estimate would imply
$$
 H/(N\delta)\ge(1-1/N)\log(1/(2\mu))/4
 >(1-10^{-5})\log(20)/4>0.72,
$$
contrary to (1). If $J\ge2$ then $\mu>2-0.0232-0.0240>1.95$, contradicting (2). Thus $J=1$. Inequality (2) gives $\delta>1-0.0232-0.0240-0.00035>0.9524$, hence $|s|<0.22$.

The exceptional point satisfies $|c_*|<\sqrt{0.0232}$, and
$$
 \sum_{\rm reg}|u_i-\operatorname{sign}(c_i)v|^2<0.0464.
$$
The difference between the two regular group sizes has absolute value at most $|s|+|c_*|+0.0232<1$, so the groups have equal size $k=(N-1)/2$. For all regular $i$, $|d_{i*}|\le\sqrt{0.0464}+\sqrt{0.0232}<0.38$. Thus $0.31<t_{i*}<0.69$. On this interval $-t\log t>1/4$. This last inequality follows by concavity from the two endpoints, where $-\log t\ge 2(1-t)/(1+t)$ suffices.

## Removing two points

Delete two random indices, one uniformly and independently from each regular group. For their sum $W$ we have $\mathbb EW=(s-u_*)/k$ and $\mathbb E|W|^2/2<0.0464/k$. The expected increase of the quadratic part of the discrepancy is at most
$$
 {\,|s|-|s|^2+0.0464\over k}<0.44/N.
$$
Indeed $|s|<0.22$, $t-t^2$ increases on $[0,0.22]$, and $k=(N-1)/2$. Deletion removes at least the four ordered incidences of the selected points with the exceptional point. Each contributes $\Phi_p(t)\ge(\epsilon/2)(-t\log t)>\epsilon/8$, while all other removed corrections are nonnegative. By (1)'s bound $1/(N\epsilon)<1.00026L$, the removed cost is greater than $0.71/N$. Some pair therefore leaves a configuration $Z$ satisfying $D_{N-2}(Z,p)<-0.27/N$.

For any configuration of $N-2$ points and exponent $q\ge1$, the absolute exponent derivative of its discrepancy is at most $N^2$, because $\sup_{0\le t\le1}t^q(-\log t)=1/(eq)\le1$ for the absolute inner products. From the [finite lower bound](proof.md), $p(N)\ge2-2/(N-1)$, so $q=p-1/(5N^3)>1$. At that exponent $D_{N-2}(Z,q)<(-0.27+0.20)/N<0$. Hence $p(N-2)\le q=p(N)+N^{-4}-1/(5N^3)$, which proves the theorem.
