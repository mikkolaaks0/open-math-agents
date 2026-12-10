# The three- and five-vector comparison

The [source paper](https://arxiv.org/pdf/2212.04444#page=3) gives $p(3)=\log3/\log2$ and a uniform lower bound of this value for odd sizes. Here is a separate argument giving a quantitative separation,
$$
 p(3)<8/5\le p(5).
$$
Use the notation of the [finite bounds](proof.md). The sum defining the frame energy is over ordered off-diagonal pairs. The diagonal terms vanish in every correction used below.

## Five vectors

For $0\le t\le1$ set $\Phi(t)=t^{4/5}-t$. We have
$$
 \Phi(t)\ \ge\ {t(1-t)\over5}+{3t(1-t)^2\over25}.
\tag{1}
$$
For $0<t\le1$, this follows by taking the quadratic Taylor lower bound at zero for $g(x)=(1-x)^{-1/5}$, with $x=1-t$, and multiplying by $t$. Indeed, $g(0)=1,\ g'(0)=1/5,\ g''(0)=6/25$, and $g'''\ge0$. At $t=0$ both sides vanish.

Write $t_{ij}=(1+d_{ij})/2$, $s=\sum_i u_i$, $\delta=1-|s|^2$, $B=\sum(1-d_{ij}^2)$, and $C=\sum\Phi(t_{ij})$. The ordered sums satisfy
$$
 \sum t_{ij}(1-t_{ij})=B/4,\qquad
 \sum t_{ij}(1-t_{ij})^2=
 {B-|s|^2+\|\sum_i u_i^{\otimes3}\|^2\over8}.
$$
Thus (1) gives $200C\ge13B-3|s|^2$. It suffices to show $C\ge\delta/2$, because $D_5(X,8/5)=C-\delta/2$. This is immediate when $\delta\le0$, so suppose $\delta>0$. Let $\mu$ be the smaller eigenvalue of $\sum_i u_i u_i^{\mathsf T}$, so $\delta\le\mu\le5/2$ and $B=2\mu(5-\mu)$ by the odd-cardinality argument in the main note.

* If $1/10\le\delta\le1$, monotonicity of $z(5-z)$ on $[0,5/2]$ gives $B\ge2\delta(5-\delta)$. Consequently $200(C-\delta/2)\ge33\delta-26\delta^2-3$. This concave quadratic is positive at $1/10$ and at $1$, hence throughout the interval.
* If $\delta<1/10$ and $\mu\ge1/5$, then $B\ge2(1/5)(5-1/5)=48/25$. Therefore $200(C-\delta/2)\ge13(48/25)-3-10>0$.
* Suppose $\mu<1/5$. Resolve the vectors into a unit principal direction $e$ and its perpendicular. Group them by the signs of $e\cdot u_i$. Rounding the projections shows that the absolute difference in group sizes is at most $|s|+\mu<2$, so the group sizes are 3 and 2. Denote the two group sums by $P,Q$ in this order. Then $|Q|\le2,\ |P|\le2+|s|$, and
  $$
   \sum_{\rm cross}t_{ij}=6+P\cdot Q
   =\tfrac12\bigl(-\delta+(9-|P|^2)+(4-|Q|^2)\bigr)
   \ge {2\delta\over 1+|s|}\ge\delta,
  $$
  where cross includes both orders. For a cross pair let $x,y$ be the absolute perpendicular coordinates. Their squared sum is at most $\mu$. With $a=\sqrt{1-x^2}, b=\sqrt{1-y^2}$, we have $ab\ge xy$ since $x^2+y^2\le1$, and $ab+xy\le1$ by Cauchy–Schwarz. Therefore
  $$
   x^2+y^2-(1-ab+xy)=(ab-xy)(1-ab-xy)\ge0.
  $$
  Opposite parallel signs imply $2t_{ij}\le1-ab+xy$, so $t_{ij}\le\mu/2<1/10$. For $0<t\le1/10$, $t^{-1/5}\ge3/2$ since $(3/2)^5<10$, giving $\Phi(t)\ge t/2$, also true at zero. The cross terms alone contribute at least $\delta/2$.

This proves optimality of the repeated axes at $8/5$. Their energy is constant in the exponent, while the energy of any other configuration is nonincreasing. They therefore minimize at all smaller positive exponents, giving $p(5)\ge8/5$.

## Three vectors

Take vectors at angles $0,2\pi/3,4\pi/3$, whose three pairwise absolute inner products are $1/2$. Their ordered energy at exponent $8/5$ is $6\cdot2^{-8/5}<2$, because $2^8=256>243=3^5$. The axes have energy $2$. The inequality persists for some exponent strictly smaller than $8/5$ by continuity. This proves $p(3)<8/5$.
