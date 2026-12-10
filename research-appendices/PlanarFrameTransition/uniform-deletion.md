# Strict monotonicity at all odd sizes from 101 onward

For the first planar transition exponent of [Ben Av, Chen, Goldberger, Kang and Okoudjou, Conjecture 3.3](https://arxiv.org/abs/2212.04444), we prove that every odd $n=2k+1\ge101$ satisfies
$$
                p(n)-p(n-2)\ \ge\ {1\over 20000\,k n^2}>0 .
$$
One [exact four-variable certificate](uniform-deletion-check.py) covers every such $n$, with no upper size cutoff. Together with the [finite comparisons through 99](comparisons-to-99.md) and their linked predecessors this establishes monotonicity at every odd size. The [finite bounds](proof.md) give the limit $p(n)\to2$ independently. This is a computer-assisted mathematical proof. The dimension-independent checker uses rational arithmetic and integer square roots only.

## A violating configuration close to the transition

Fix $n\ge101$ and set $p=p(n)+\epsilon=2q$, where $0<\epsilon<0.02/n$ can be arbitrarily small. For this exponent there exists a configuration with strictly lower energy than the repeated axes. Indeed, if the axes minimized at $p$, they would minimize at every smaller positive exponent, since their energy is independent of the exponent and all competitors' energies are nonincreasing. This would give $p\le p(n)$. We may also assume $p>1$, by the known uniform lower bound $\log3/\log2$, or by the [elementary bound](proof.md).

Write $h=1-q$. We first prove $nh\ge c=16/25$. At the exponent $2(1-0.65/n)$, take one doubled-angle outlier $(0,1)$ and $k$ copies each of $(\pm\sqrt{1-r^2},-r)$, where $r=1/(n-1)$. Put $b=(1-r)/2$. The ordered off-diagonal energy minus that of the repeated axes is
$$
 (n-2)(e^x-1)+\tfrac12(e^y-1)-\tfrac12,\qquad
 x=0.65\,\log(1/b)/n,\quad y=1.30\,\log(n-1)/n.
$$
Here $\log(1/b)\le\log2+1/(n-2)<0.705$. The first seven terms in the power series for $e^5$ sum to more than 100, so $\log100<5$. Because the derivative of $\log(t-1)/t$ is negative for $t\ge101$, we have $\log(n-1)/n\le\log(100)/101<5/101$. Thus $x<0.0046,\ y<0.065$. Since $e^t-1\le t/(1-t)$ for $0\le t<1$, the two positive terms are respectively less than $0.461$ and $0.035$. Their sum is less than $1/2$, so this exponent bounds $p(n)$ from above. The restriction on $\epsilon$ now gives $nh\ge c$.

For a violating configuration use the unit doubled-angle vectors $u_i$, $S=\sum u_i,\ s=|S|,\ \delta=1-s^2,\ d_{ij}=u_i\cdot u_j,\ t_{ij}=(1+d_{ij})/2$. Write $C=\sum_{i,j}(t_{ij}^{1-h}-t_{ij})$. Its energy discrepancy equals $C-\delta/2<0$, so $0\le s<1$. Let $x_i,y_i$ be the principal and perpendicular coordinates, $\mu=\sum y_i^2\le n/2$, $z=|\sum x_i|$, $r=1-\min|x_i|$, $t=r(2-r)$, $v=\sqrt t$, $w=\sqrt{s^2-z^2}$, $u=\mu-t$. Choose an exceptional index $i_0$ realizing $|y_{i_0}|=v$, and put $e=u_{i_0}$. The variables $r,t$ in the rest of the proof describe this arbitrary configuration.

## Uniform geometric and entropy estimates

The scalar tangent bound $t^{1-h}-t\ge h t(1-t)$ gives $2C\ge h\mu(n-\mu)$, using $\sum(1-d_{ij}^2)=2\mu(n-\mu)$. Since $2C<1,\ nh\ge c$ and $\mu\le n/2$, first $\mu<2/c=3.125$; substitution back gives $\mu<1/[c(1-3.125/101)]<1.7$.

We also have $\mu>2/25$. Otherwise, round the principal coordinates to signs; their counts must be $k+1,k$ because the rounding error is at most $\mu$ and $s<1$. The [cross-pair calculation](second-comparison.md) gives $\sum_{\rm cross}t_{ij}\ge k(1-s)$ and $t_{ij}\le\mu/2\le1/25$ on these pairs. For $0<t_{ij}\le1/25$,
$$
 t_{ij}^{-h}-1\ge h\log25 \ge (c/n)\log25 > 2/(n-1) \ge (1+s)/(n-1).
$$
Here $\log25=4\log2+\log(25/16)>4(0.693)+18/41>3.2$. The strict bound holds at $n=101$ and the dimensionless right side decreases afterwards. Thus $2C\ge\delta$, a contradiction. Zero cross terms contribute zero. The [geometric parity estimates](further-comparisons.md) also give
$$
 \mu\ge 1-s^2,\quad \mu\ge(2-r)(1-z),\quad
 \mu\ge t+g(2-g),\qquad g=|z+r-1|.
 \tag{1}
$$

Put $L=\log2$, $G(d)=-2T\log T$ for $T=(1+d)/2$, continuously extended to zero at $T=0$. Since $2(T^{1-h}-T)\ge hG(d)$, it suffices to obtain lower bounds for this entropy. Let $B_j=\sum d_{ij}^{2j}(1-d_{ij}^2)$. The [positive even-moment estimate](further-comparisons.md), divided by $h$ and then taken to the limit $h\downarrow0$, gives
$$
 \sum G(d_{ij})\ge L B_0+(L-\tfrac12)B_1+
 (L-\tfrac12-\tfrac1{12})B_2+
 (L-\tfrac12-\tfrac1{12}-\tfrac1{30})B_3
 -(\tfrac78-L)s^2.
 \tag{2}
$$
The finite formula requires no interchange of an infinite series with this limit. For each fixed $j\ge1$, ${1-h\choose 2j}/h\to-1/[2j(2j-1)]$, and ${1-h\choose3}/h\to1/6$. The pointwise limit divided by $h$ is $G$, also at both endpoints. For a single pair, $G(d)=(1+d)(L-\log(1+d))$ and $\log(1+d)\le d$ give the following simpler bound, also valid at $d=-1$ by continuity:
$$
                     G(d)\ge L-d^2-(1-L)d .
 \tag{3}
$$
We use the rational lower coefficients $0.693,\ 0.193,\ 0.109,\ 0.076$ and upper coefficient $0.182$ in (2). The elementary logarithmic bounds follow, for example, from $\log2=2\sum_{j\ge0}(1/3)^{2j+1}/(2j+1)$ and its geometric tail.

Write $b_j=B_j/n$. The normalized estimates of the [moment argument](further-comparisons.md) give
$$
\begin{split}
 b_0&=2\mu(1-\mu/n),\\
 J&=\sum x_i^2y_i^2\ge\max\{(1-t)\mu,\ t(1-t)+u(1-u)\},\\
 b_1&\ge\max\{0,(1-2\mu)b_0,\ 2(1-4\mu/n)J\},\\
 b_j&\ge b_R\max(0,1-2u)^j,\qquad j\ge1,\\
 b_R&=b_0-2\{\mu/n+(1-2\mu/n)t\}\ge b_0-2(\mu/n+t).
\end{split}
\tag{4}
$$
If the right side of (2) divided by $n$, with (4) substituted and multiplied by $c$, is at least $1-s^2$, it follows that $2C\ge\delta$. The use of $nh\ge c$ is legitimate even if an intermediate entropy bound is negative, since the true entropy is nonnegative. It remains to treat the boxes where this energy test is inconclusive.

## A loss estimate when deleting two points

Suppose $u<1$ and $z+1-r+u<2$. The principal coordinates excluding $i_0$ round to a sign sum of absolute value less than two. Because $n-1$ is even the two groups have equal size $k$. Write $P,Q$ for their vector sums, and let $W$ be the sum of two vectors drawn independently and uniformly, one from each group. Define $D=\sum_{i\ne i_0}(1-|x_i|)\le u/(1+\sqrt{1-u})$ and $\rho=\min\{s,(1-r)z+vw\}$, so $e\cdot S\le\rho$. The expected **increase** in the quadratic discrepancy from deleting the two drawn vectors is
$$
 {\mathbb E}[-S\cdot W+|W|^2/2]\le
 {1\over k}\left(D+\rho-s^2+{1+s^2-2\rho\over n-1}\right).
 \tag{5}
$$
In fact ${\mathbb E}W=(S-e)/k,\ {\mathbb E}|W|^2/2=1+P\cdot Q/k^2$, and
$|P|^2+|Q|^2\ge2k^2-2kD$. Use $2P\cdot Q=|S-e|^2-|P|^2-|Q|^2$. The coefficient of $e\cdot S$ in the combined upper bound is nonnegative.

The expected correction **removed** is at least $k^{-1}\sum_{j\ne i_0}2(t_{i_0j}^{1-h}-t_{i_0j})$, just from the two ordered incidences of the exceptional vector with each removed vector. Write $H=\sum_{j\ne i_0}d_{i_0j}^2=n-1-\mu-(n-2\mu)t$. Since $\sum_{j\ne i_0} d_{i_0j}=e\cdot S-1$, the bound (3) and $\rho\le1$ give the following simpler lower bound for $k$ times the expected correction removed:
$$
  c\left[L(1-1/101)-(1-t+\mu/101)\right].
 \tag{6}
$$
Here $H/n\le1-t+\mu/101$. The entropy bound remains valid when (6) is negative by the nonnegativity of the removed correction.

## One rational certificate valid for every size

The [checker](uniform-deletion-check.py) covers $0\le z\le s\le1,\ 0\le r\le1,\ 2/25\le\mu\le1.7$, discarding boxes inconsistent with (1). All endpoint calculations use rational arithmetic; lower and upper square roots are respectively rounded down and up on the grid $2^{-13}$. In (4) all occurrences of $1/n$ in subtracted nonnegative terms can be replaced by $1/101$. The positive base bound becomes $b=2\mu_l(1-\mu_h/101)$; the remaining lower bounds follow by interval arithmetic, with the maxima protecting the signs of factors multiplying that lower bound. For (2) the negative term is bounded below using $-0.182\,s_h^2/101$.

If the energy test fails, the checker verifies the two sign-group conditions and compares (6) with $k$ times (5), using outward bounds for $D,\rho$ and $t,\mu$. For clarity, the upper bound on the part of (5) involving $\rho,s$ is
$$
  \rho_h-s_l^2+\max(0,1+s_l^2-2\rho_h)/100 .
$$
For fixed $n$ the original expression increases with $\rho$ and decreases with $s^2$; after substituting these endpoints, the positive part permits replacement of $n$ by 101. The checker requires the removal lower bound to exceed the loss upper bound by at least $10^{-4}$. It returns **970 energy boxes, 344 deletion boxes, 631 infeasible boxes, and 1,944 subdivisions**. Each subdivision covers the entire original closed box. Thus any strictly violating configuration falls in a deletion box, and some choice of the two removed vectors has discrepancy less than $-10^{-4}/k$ for the corresponding size $n-2$.

For $p\ge1$ the derivative of each term $|a|^p$, $0\le|a|\le1$, has absolute value at most one; the endpoint cases are constant. Consequently the discrepancy of any size-$(n-2)$ configuration is $n^2$-Lipschitz in the exponent there. The reduced configuration still violates axis optimality at $p-1/(20000 k n^2)>1$, giving
$$
     p(n-2)\le p(n)+\epsilon-1/(20000kn^2).
$$
Let $\epsilon\downarrow0$. This proves the claimed strict gap and completes the uniform argument.
