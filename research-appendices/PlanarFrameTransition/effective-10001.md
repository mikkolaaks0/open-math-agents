# Strict increase from 10,001 planar vectors

The [explicit stability argument](effective-monotonicity.md) can be tightened by averaging the removals involving the exceptional point. With that change, for every odd $N\ge10001$,
$$
p(N)-p(N-2)>0.079/N^3.
$$
Together with [the first comparison](first-comparison.md), this leaves 4,997 comparisons for full monotonicity, with upper odd size $7,9,\ldots,9999$.

Use the notation of [the stability argument](eventual-monotonicity.md). In particular $L=\log 2$, $\delta=1-|s|^2$, $B=2\mu(N-\mu)$, and $E=\sum_{i,j}d_{ij}^{2}(1-d_{ij}^{2})$. The bounds $\delta\le\mu$ and
$$
H\ge B/4,\qquad
2H\ge LB+E/12-(1-L)|s|^2
$$
follow from the geometric and entropy estimates there. Terminating decimals in inequalities below are exact rationals. We use $0.693<L<0.694$.

## A tighter entropy bound for the competing configuration

Take $c=(1-1/500)/L$ and the explicit competitor from [the leading-constant argument](sharp-asymptotic.md). Put $r=1/(N-1)$ and $b=(1-r)/2$. At exponent $2-c/N$ the competitor's discrepancy from the repeated axes is
$$
-\tfrac12+(N-2)(e^x-1)+\tfrac12(e^y-1),\qquad
x=\frac{-c\log b}{2N},\quad y=\frac{c\log(N-1)}N.
$$
As in the coarser estimate, $x<1/N$ and $(N-2)(e^x-1)\le cL/2+3/N$. Here the same estimates use $c<1.45$ and $N\ge10001$. The quantity $y$ is less than $0.001337$, since $\log t/t$ decreases for $t\ge10000$. Using $e^y-1\le y/(1-y)$, the sum of the two error terms is less than $0.000970$. Since $cL/2=1/2-0.001$, the competitor beats the axes.

Take $p=p(N)+N^{-4}$ and a violating configuration $X$, and put $\epsilon=2-p$. It follows that $N\epsilon\ge c-N^{-3}>0$ and
$$
0<\delta\le1,\qquad H<\delta/\epsilon<1.00201\,LN\delta.
\tag{1}
$$
Since $H\ge N\mu/4$, we have $\mu<2.8$. The entropy inequalities now yield
$$
\frac{E}{12}\le2LN(0.00201)\delta+2L\mu^2+(1-L)|s|^2.
\tag{2}
$$
They also give $\mu <\delta+0.003$ by discarding $E\ge0$ and applying $\mu<2.8$. The numerical inequalities follow from $N\ge10001$ and the two bounds on $L$.

## Locating the exceptional point

In particular (2) implies $E/N<0.048$. Pick a row with row defect at most $2B/N<11.2$ and quartic row sum at most $2E/N<0.096$. Such a row exists by selecting a smallest quartic row among the at least $N/2$ rows satisfying the first bound. Let $v$ be its vector. Write $c_i=u_i\cdot v$, and call $i$ regular if $c_i^2\ge1/2$. Let $J$ count exceptional indices. Then
$$
\sum_{\mathrm{reg}}(1-c_i^2)<0.192,\qquad
\sum_{\mathrm{exc}}c_i^2<0.192,\qquad J\le22.
$$
For $\nu=\sum_i(1-c_i^2)$ this gives $|\nu-J|<0.192$. In the axes $v,v^\perp$, bound the off-diagonal entry $b'$ of $\sum_i u_iu_i^{\mathsf T}$ by
$$
|b'|\le\sqrt{0.192N}+\sqrt{22\cdot0.192}.
$$
Consequently $0\le\nu-\mu=(b')^2/(N-\nu-\mu)<0.212$. The upper bound follows by substituting $\nu<11.2$, $\mu<2.8$, and $N\ge10001$. After division by $N$ each term in the upper numerator and the reciprocal of the lower denominator is nonincreasing with $N$. The lower bound $\mu>J-0.192-0.212$ rules out $J\ge2$ by $\mu<\delta+0.003\le1.003$.

If $J=0$, then $\delta\le\mu\le\nu<0.192$. Substitution in (2) improves the bound to $E/N<0.0069$. In this case every row has all squared entries above one half. Indeed, after changing signs to align the vectors with $v$, their total deviation $\sum_i(1-|c_i|)$ is less than $0.192/(1+\sqrt{0.808})<0.102$. Each pair of the aligned vectors has squared distance at most four times this deviation. Their inner product is greater than $0.796$, and $0.796^2>1/2$. Choose a row with quartic sum at most $E/N$. Its defect is at most twice that value, so the smaller eigenvalue satisfies $\mu<0.0138$. The [small-eigenvalue bound](sharp-asymptotic.md) then gives
$$
H/(N\delta)\ge (1-1/N)\log(1/(2\mu))/4>0.8,
$$
contradicting (1). Thus $J=1$, and its point is $u_*$. Now $\delta>0.593$ and $|s|<0.64$.

Write $D=\sum_{\mathrm{reg}}(1-|c_i|)<0.102$. The difference of the sizes of the two regular sign groups is an even integer of absolute value at most $|s|+|c_*|+D<2$, so both sizes are $k=(N-1)/2$.

## Averaging the gain under deletion

For regular $i$ put $t_i=(1+u_i\cdot u_*)/2$ and $t_i^0=(1+\operatorname{sign}(c_i)c_*)/2$. We have
$$
|u_i\cdot u_*|\le |c_*|+|u_i-\operatorname{sign}(c_i)v|
<\sqrt{0.192}+\sqrt{0.204}<0.89.
$$
Hence both $t_i$ and $t_i^0$ lie in $[0.055,0.945]$. The function $f(t)=-t\log t$ is 2-Lipschitz there. By Cauchy–Schwarz and $\sum_{\mathrm{reg}}|u_i-\operatorname{sign}(c_i)v|^2=2D$,
$$
\frac1{N-1}\sum_{\mathrm{reg}} f(t_i)
\ge \frac{f((1+c_*)/2)+f((1-c_*)/2)}2-\sqrt{\frac{2D}{N-1}}
\ge \frac{L(1-c_*^2)}2-\sqrt{\frac{2D}{N-1}}>0.275 .
$$
The entropy inequality from the leading-constant argument gives the second inequality. Delete one independent uniform point from each regular group. The expected cost removed just from their four ordered incidences with $u_*$ is
$$
\frac2k\sum_{\mathrm{reg}} \Phi_p(t_i)
\ge \frac{\epsilon}{k}\sum_{\mathrm{reg}} f(t_i)>0.79/N,
$$
by (1). The other removed corrections are nonnegative.

Let $P,Q$ be the vector sums of the two regular groups, and let $W$ be the sum of the two random vectors deleted. If $D_+$ and $D_-$ are the two parts of $D$, then $|P|\ge k-D_+$, $|Q|\ge k-D_-$, and $P+Q=s-u_*$. It follows that
$$
\mathbb E|W|^2/2
=1+P\cdot Q/k^2
\le D/k+|s-u_*|^2/(2k^2).
$$
Also $\mathbb EW=(s-u_*)/k$. The expected change in the quadratic energy discrepancy is at most
$$
\mathbb E[-s\cdot W+|W|^2/2]
\le\frac{|s|-|s|^2+D}{k}+\frac{|s-u_*|^2}{2k^2}
<\frac{0.705}{N}.
$$
For the last estimate, $t-t^2\le1/4$, $D<0.102$, and $|s-u_*|<1.64$. The comparison at $N=10001$ gives $0.704609/N$, and the dimensionless upper bound decreases as $N$ increases. Some deletion therefore produces $D_{N-2}(Z,p)<-0.085/N$.

As in the preceding effective argument, the absolute exponent derivative for $Z$ is at most $N^2$ for exponents at least one. The lower cutoff bound ensures $p-0.08/N^3>1$. Thus $Z$ also beats the axes at $p-0.08/N^3$, implying
$$
p(N-2)\le p(N)+N^{-4}-0.08/N^3.
$$
Since $N\ge10001$, this proves the claimed strict gap.
