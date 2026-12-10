# Five and seven planar unit vectors

For the first transition exponents of the planar frame potential in [Ben Av, Chen, Goldberger, Kang and Okoudjou, Conjecture 3.3](https://arxiv.org/abs/2212.04444), we prove
$$
                  p(5)<16/9\le p(7).
$$
The proof uses the doubled-angle vectors and ordered-pair conventions of [the finite bounds](proof.md). The accompanying [integer certificate checker](second-comparison-check.py) verifies the explicit rational inequalities below. This is a computer-assisted paper proof.

## A competitor for five vectors

Let $q=8/9$, $r=9/47$, and $b=(1-r)/2=19/47$. Use one doubled-angle vector $(0,1)$ and two copies each of $(\sqrt{1-r^2},-r)$ and $(-\sqrt{1-r^2},-r)$. Every unit vector in the plane has a doubled-angle preimage. For $d=u_i\cdot u_j$, the corresponding original squared inner product is $t=(1+d)/2$. It equals $b$ for the eight ordered outlier-to-group pairs and $r^2$ for the eight ordered pairs between the groups. There are four further off-diagonal ordered pairs internal to the groups, all with $t=1$. The repeated axes have eight ordered off-diagonal pairs with $t=1$. Thus the difference from their energy at $p=16/9$ is $8(b^q+r^{2q})-4$.

Raising to the ninth power verifies
$$
 b^q<44705470/10^8,\qquad r^{2q}<5294351/10^8 .
$$
The two right sides sum to strictly less than $1/2$. The competitor wins at an exponent strictly below $16/9$ as well, by continuity. Hence $p(5)<16/9$.

## A uniform energy correction

For seven arbitrary doubled-angle unit vectors write $S=\sum_i u_i$, $s=|S|$, $\delta=1-s^2$, $d_{ij}=u_i\cdot u_j$, $t_{ij}=(1+d_{ij})/2$, $B=\sum_{i,j}(1-d_{ij}^2)$, and $C=\sum_{i,j}(t_{ij}^q-t_{ij})$. The energy excess over the repeated axes at $16/9$ is $C-\delta/2$. We can assume $s<1$, since $C\ge0$. Put $z_0=2^{1-q}=2^{1/9}$.

Expand
$$
 2(t^q-t)=z_0(1+d)^q-1-d
$$
in powers of $d$. The binomial series is absolutely convergent for $-1\le d\le1$, since $0<q<1$ and its absolute coefficients beyond the constant have finite sum by the binomial theorem at $-1$ (or the $O(m^{-1-q})$ bound). The constant coefficient is $\alpha=z_0-1$. The even coefficients of degrees at least two are negative. Their sum is $-\alpha$, since the displayed function vanishes at both endpoints. The degree-two coefficient is $-z_0q(1-q)/2$. For all even $m\ge4$, $d^m\le d^4$. It follows that the even part is bounded below by
$$
 \alpha(1-d^2)+\gamma(d^2-d^4),
 \qquad \gamma=\alpha-z_0q(1-q)/2 .
$$

Every odd coefficient above degree one is positive. For any odd positive integer $m$,
$\sum_{i,j} d_{ij}^m=\|\sum_i u_i^{\otimes m}\|^2\ge0$.
In degree three the identity $\cos^3\theta=(3\cos\theta+\cos3\theta)/4$ gives the stronger lower bound $3s^2/4$, as $\sum_{i,j}\cos(3\theta_i-3\theta_j)\ge0$. The degree-one term sums to $(z_0q-1)s^2$. Altogether
$$
 2C\ \ge\ \alpha B +\gamma\sum_{i,j}d_{ij}^2(1-d_{ij}^2)-\beta s^2,\qquad
 \beta=1-z_0\left(q+\tfrac34 {q\choose3}\right).
 \tag{1}
$$
Let $\mu$ be the smaller eigenvalue of $\sum_i u_i u_i^{\mathsf T}$, and resolve the vectors as $(x_i,y_i)$ relative to a unit principal direction and its perpendicular. Then $\sum_i y_i^2=\mu$, $0\le\mu\le7/2$, and $B=2\mu(7-\mu)$. If $i\ne j$, then
$$
 1-d_{ij}^2=(x_i y_j-x_j y_i)^2\le2(y_i^2+y_j^2)\le2\mu .
$$
The same bound holds on the diagonal. Set $a=8005/10^5$, $e=2670/10^5$, and $b_0=2515/10^5$. The exact inequality $2>(108005/10^5)^9$ gives $\alpha\ge a,\ \gamma\ge e,\ \beta\le b_0$. Thus (1) gives
$$
 2C\ \ge\ f(\mu)-b_0s^2,\qquad
 f(x)=2x(7-x)[a+e\max(0,1-2x)].
 \tag{2}
$$
The function $f$ is increasing on $[0,7/2]$. For $x\le1/2$, $f'(x)/2\ge6a-7e>0$. The other half of the formula is immediate.

## Geometry in seven vectors

Put $z=|\sum_i x_i|$, $r=\max_i(1-|x_i|)$, and $v=\sqrt{r(2-r)}$. Then $0\le z\le s\le1,\ 0\le r\le1$. We have the three bounds
$$
 \mu\ge1-s^2,\qquad \mu\ge(2-r)(1-z),\qquad
 \mu\ge r(2-r)+\frac{\max(0,v-\sqrt{s^2-z^2})^2}{6}.
 \tag{3}
$$
For the first, set $r_i=1-|x_i|$ and $D_1=\sum r_i$. Rounding all projections to signs gives $D_1\ge1-z$, as an odd sum of signs has absolute value at least one. Also $\mu=\sum r_i(2-r_i)$. If $D_1\ge1$ then $\mu\ge1$. Otherwise $\mu\ge2D_1-D_1^2\ge1-z^2\ge1-s^2$. The second follows from $r_i\le r$ and $D_1\ge1-z$. For the third, choose an index attaining $r$. Its perpendicular coordinate has absolute value $v$. The other six perpendicular coordinates sum in absolute value to at least $\max(0,v-|\sum_i y_i|)$, and $|\sum_i y_i|=\sqrt{s^2-z^2}$. Apply Cauchy–Schwarz to these six numbers.

The very small $\mu$ range has a direct bound. Specifically, suppose
$$
 \mu\ \le\ \tau(s)=2[6/(7+s)]^9 <1 .
$$
The signed group-size difference in the rounded projections has absolute value at most $z+D_1\le s+\mu<2$, giving group sizes four and three. Write $P,Q$ for their vector sums, respectively. Then $|Q|\le3$, $|P|\le3+s$, and summing $t_{ij}$ over both directions of all cross pairs gives
$$
 12+P\cdot Q
 =\tfrac12\{-\delta+(16-|P|^2)+(9-|Q|^2)\}
 \ge3(1-s).
$$
For a cross pair, let $v_i=|y_i|$, $v_j=|y_j|$ and $h=|x_ix_j|$, $k=v_iv_j$. We have $h^2-k^2=1-v_i^2-v_j^2\ge1-\mu\ge0$ and $h+k\le1$ by Cauchy–Schwarz. Therefore $(h-k)(1-h-k)\ge0$ implies $2t_{ij}\le1-h+k\le v_i^2+v_j^2\le\mu$. For such pairs, $t^q-t\ge t(1+s)/6$, since $(\tau(s)/2)^{-1/9}-1=(1+s)/6$; this also holds for $t=0$. Hence $2C\ge(1+s)(1-s)=\delta$. It remains to handle $\mu\ge\tau(s)$.

## Closing the remaining interval by exact inequalities

Let $m$ be the maximum of the three right sides of (3) and $\tau(s)$. We now have $\mu\ge m$. In view of (2) it suffices to check
$$
             f(m)\ge 1-(1-b_0)s^2
 \qquad(0\le z\le s\le1,\ 0\le r\le1).
 \tag{4}
$$
The [checker](second-comparison-check.py) starts at $[0,1]^3$ and bisects a longest side of any undecided box. All coordinates are integers in units $1/D$ with $D=16384$. It discards boxes having $z_{\min}>s_{\max}$. For every other box it bounds $m$ from below by using $s_{\max}$ in $1-s^2$ and $\tau$; $r_{\max},z_{\max}$ in $(2-r)(1-z)$; and $r_{\min},s_{\max},z_{\min}$ in the final bound of (3). It rounds the positive square root down and the subtracted square root up, then rounds the resulting four bounds down to multiples of $1/D$. Thus its integer $\mathtt{mu}/D$ is a lower bound for $m$. It tests (4) with $m$ replaced by this lower bound and $s$ on the right replaced by $s_{\min}$. It multiplies by a common positive denominator, using ordinary exact integer arithmetic throughout.

The exhaustive check returns **419 passing boxes and 10 empty boxes in 428 subdivisions**. The longest side selected for a bisection was bisected at most to dyadic level seven. This proves $2C\ge\delta$ for every configuration of seven vectors. The repeated axes therefore minimize at $16/9$, and at all smaller positive exponents by pointwise monotonicity of the frame potential. This proves $16/9\le p(7)$.
