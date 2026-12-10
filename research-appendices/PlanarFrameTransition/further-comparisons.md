# Seven, nine and eleven planar frame vectors

The method of [the five-to-seven comparison](second-comparison.md) gives two further strict comparisons for the planar threshold of [Conjecture 3.3](https://arxiv.org/abs/2212.04444). With the same notation and conventions, we obtain
$$
 p(7)<81/44\le p(9),\qquad p(9)<208/111\le p(11).
$$
The [integer checker](further-comparisons-check.py) is sufficient to reproduce the finite verifications. No floating-point evaluation is used.

## Comparisons and exponents

For upper size $n$, use $q=p/2$ and a competitor of size $n-2$. It has a doubled-angle outlier $(0,1)$ and $k=(n-3)/2$ copies each of $(\pm\sqrt{1-r^2},-r)$. Comparing the ordered off-diagonal energies gives a strict improvement precisely when
$$
 2((1-r)/2)^q + k r^{2q} <1 .
$$
The checker verifies this predicate by raising positive rational bounds to the denominator of $q$. We use $(n,q,r)=(9,81/88,5/39)$ and $(11,104/111,5/51)$. Continuity in the exponent again gives strict inequalities for the transition.

For the lower bounds, let $S$ be the sum of the $n$ doubled-angle vectors, $s=|S|<1$, and $(x_i,y_i)$ their coordinates along and perpendicular to the principal direction. Put $z=|\sum x_i|$, $r=1-\min |x_i|$, $t=r(2-r)$, $w=\sqrt{s^2-z^2}$, and $\mu=\sum y_i^2\le n/2$. Choose an exceptional index $i_0$ realizing the maximum $y_{i_0}^2=t$. The three bounds (3) of the preceding note apply with $n-1$ in the denominator of the last bound. If
$\mu\le\tau(s)=2[(n-1)/(n+s)]^{1/(1-q)}<1$, the sign groups have sizes $(n+1)/2,(n-1)/2$. Their ordered cross mass is at least $(n-1)(1-s)/2$ by the same norm argument. Every cross inner product satisfies $t_{ij}\le\mu/2$, whence these terms alone imply $2C\ge1-s^2$. Thus in the remaining region we may include the weaker rational bound
$$
 \mu\ge2[(n-1)/(n+s)]^{\lceil1/(1-q)\rceil}.
$$
For the two numerical exponents the displayed threshold $\tau(s)$ is indeed below one, including at $s=0$. This follows by raising to a positive integer power.

## A fourth geometric bound

The $n-1$ remaining principal coordinates round to an even integer sum. The distance from their actual sum to the even integers is at least
$$
     g=|z-(1-r)|.
$$
In fact the actual sum, up to sign, is either $z-(1-r)$ or $z+(1-r)$. The distance of the first to $2\mathbb Z$ is $g$. The distance of the second is $\min(z+1-r,2-z-1+r)\ge g$ because $z,1-r\in[0,1]$. Therefore $D_{\mathrm{rest}}=\sum_{i\ne i_0}(1-|x_i|)\ge g$. As in the preceding note, if $D_{\mathrm{rest}}\ge1$ then $\sum_{i\ne i_0} y_i^2\ge1$; otherwise it is at least $2D_{\mathrm{rest}}-D_{\mathrm{rest}}^2\ge2g-g^2$. This proves
$$
                  \mu\ge t+g(2-g).
 \tag{5}
$$

## The higher even moments

For $d_{ij}=u_i\cdot u_j$ write
$$
 B_h=\sum_{i,j} d_{ij}^{2h}(1-d_{ij}^2),\qquad
 B_0=2\mu(n-\mu),\quad z_0=2^{1-q},\quad
 a_h=z_0-1+z_0\sum_{j=1}^h {q\choose 2j}.
$$
The same even-and-odd binomial estimate as (1) of the preceding note gives, for any integer $H\ge1$,
$$
 2C \ge \sum_{h=0}^H a_h B_h-\beta s^2,\qquad
 \beta=1-z_0\bigl(q+3{q\choose3}/4\bigr).
 \tag{6}
$$
Indeed the $a_h$ are the absolute tails of the negative even coefficients, so are positive. Collecting like powers in $\sum_{h=0}^H a_h d^{2h}(1-d^2)$ matches the even power series through degree $2H$; the remaining negative coefficients are bounded below after replacing every remaining even power by $d^{2H+2}$. The finite tail estimate works also at $d=\pm1$.

Let $J=\sum x_i^2y_i^2,\ K_1=\sum x_i y_i^3$. The choice of principal direction ensures $\sum x_i y_i=0$. Writing $u_i=(\cos\theta_i,\sin\theta_i)$ gives $\sum\cos(4\theta_i)=n-8J,\quad \sum\sin(4\theta_i)=-8K_1$. Since $d^2(1-d^2)=(1-\cos(4(\theta_i-\theta_j)))/8$, we have
$$
 B_1=2nJ-8(J^2+K_1^2)\ge 2(n-4\mu)J .
$$
Here $K_1^2\le J\sum y_i^4=J(\mu-J)$ by Cauchy–Schwarz. With $u=\mu-t$ one has two useful bounds
$$
 J\ge(1-t)\mu,\qquad J\ge t(1-t)+u(1-u).
$$
The former uses $y_i^2\le t$. The latter uses $\sum_{i\ne i_0}y_i^4\le(\sum_{i\ne i_0}y_i^2)^2$. The earlier estimate $B_1\ge(1-2\mu) B_0$ still applies.

Finally the exceptional row of $B_0$ is $\mu+(n-2\mu)t$, by the principal-axis identity $\sum (u_{i_0}\cdot u_j)^2=(n-\mu)(1-t)+\mu t$. Its diagonal entry vanishes. Removing both the row and its column leaves
$$
 B_{\mathrm{rest}}=B_0-2\{\mu+(n-2\mu)t\}.
$$
Among the remaining vectors $\sum y_i^2=u$. For all remaining pairs $d_{ij}^2\ge\max(0,1-2u)$ by the determinant estimate. Thus for $h\ge1$,
$$
                  B_h\ge B_{\mathrm{rest}}\max(0,1-2u)^h .
 \tag{7}
$$

## Interval verification

The checker uses (6) with $H=1$ at $n=9$ and $H=12$ at $n=11$. It computes each $a_h$ rounded down to a multiple of $10^{-8}$, using a rational lower bound on $z_0$ found by exact bisection. This direction is valid since $1+\sum_{j=1}^h {q\choose2j}>0$, as is also seen from the positive tail formula. It rounds $\beta$ upward. The resulting strengthening required of the checker is
$$
       \sum_{h=0}^H a_h B_h\ge1-(1-\beta)s^2.
$$
It covers $(s,z,r,\mu)\in[0,1]^3\times[0,n/2]$ by recursive bisection of longest sides and drops infeasible boxes using $z\le s$ and the geometric lower bounds on $\mu$. Geometric endpoints are stored on a grid with unit $2^{-19}$; each bound rounds outwards. For clarity, in a box, write $\mathrm{ml}\le\mu\le\mathrm{mh}$, $\mathrm{tl}\le t\le\mathrm{th}$, and $\mathrm{ul}\le u\le\mathrm{uh}$, after dividing integers by the scale. The quadratic $2\mu(n-\mu)$ increases through $n/2$. The minimum of each concave quadratic $x(1-x)$ over an interval occurs at one of its endpoints, also when the interval extends beyond one. These give the lower bounds for $B_0$ and $J$. The lower bound for $B_1$ uses the maximum of zero, $(1-2\mathrm{mh})B_0$, $2(n-4\mathrm{mh})J$, and the $h=1$ case of (7). Negative terms cannot improve this maximum. For (7) the checker bounds the two removed rows above by $2\mathrm{mh}+2(n-2\mathrm{ml})\mathrm{th}$. The fixed-point divisions and powers all round downward for lower bounds and upward for upper bounds. It accepts a box only when the resulting lower bound exceeds or equals the upper bound on the right, and verifies that the accepted or infeasible leaves exhaust the original box.

| $n$ | Passing boxes | Infeasible boxes | Subdivisions |
|---|---:|---:|---:|
| 9 | 1,678 | 1,744 | 3,421 |
| 11 | 5,151 | 3,141 | 8,291 |

This proves axis optimality at the stated exponents. Pointwise monotonicity of the potential in its exponent extends it to every smaller positive exponent.
