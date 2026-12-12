# A 373-leaf certificate for weighted pair deletion

This is a shorter energy test for the [weighted deletion argument](../weighted-deletion.md).
It applies to all odd sizes $n=2m+1\ge 9$. The competitor, the geometric
constraints and the deletion rule are unchanged. Only two weighted Gram
moments need interval bounds.

## A rational tangent

For the doubled-angle vectors $u_i$ put $d_{ij}=u_i\cdot u_j$,
$s=\|\sum_i u_i\|$, and $B_k=\sum_{i,j} d_{ij}^{2k}(1-d_{ij}^2)$.
The [finite entropy inequality](../uniform-entropy-polynomial.md) gives
$$
1000\sum_{i,j}G(d_{ij})\ge
693 B_0+193 B_1+109 B_2+76 B_3-182s^2,
$$
where $G(d)=-(1+d)\log((1+d)/2)$ and $G(-1)=0$.
For $0\le x\le 1$ we have the exact identity
$$
693+193x+109x^2+76x^3-(675+291x)
=\left(x-\frac13\right)^2\left(76x+\frac{479}{3}\right)+\frac7{27}.
$$
Thus $675+291x$ is the tangent at $1/3$ shifted down by $7/27$.
Substitute $x=d_{ij}^2$, multiply by $1-x\ge0$, and sum to get
$$
1000\sum_{i,j}G(d_{ij})\ge 675 B_0+291 B_1-182s^2.
$$
The Lean lemma `two_moment_tangent` proves this reduction before the box calculations.

## Interval bounds

In the principal coordinates $(x_i,y_i)$ let $\mu=\sum_i y_i^2$,
$t=\max_i y_i^2=r(2-r)$ and $u=\mu-t$. For a strict violation we have
$1/15\le\mu\le2$. The [principal moment bounds](../uniform-deletion.md)
therefore give
$$
\begin{aligned}
 B_0/n &\ge b=2\mu(1-\mu/9),\\
 J&=\max\{0,(1-t)\mu,t(1-t)+u(1-u)\},\\
 B_1/n &\ge b_1=\max\{0,(1-2\mu)b,2(1-4\mu/9)J\}.
\end{aligned}
$$
Here $1-4\mu/9\ge0$. If $1-2\mu$ is negative, the first entry
of the maximum already gives the needed bound.
The correction sum $C$ satisfies $2C\ge h\sum G(d_{ij})$, where
$h=1-p/2$ and $nh\ge2/3$. Since the entropy is nonnegative, we obtain
$$
2C\ge\frac{675b+291b_1-182s^2/9}{1500}.
$$
If this lower bound reaches $1-s^2$, the box cannot contain a strict violation.

On a clipped interval $\mu_l\le\mu\le\mu_h$ the checker uses the single
lower endpoint $b_l=2\mu_l(1-\mu_l/9)$, justified by
$$
b-b_l=\frac29(\mu-\mu_l)(9-\mu-\mu_l)\ge0.
$$
For $b_1$ it uses $\mu_h$ in the two decreasing factors, $b_l$ in
the first product and the interval lower bound for $J$ in the second.
The minima of $t(1-t)$ and $u(1-u)$ occur at endpoints by concavity.
All remaining tests are those of the weighted deletion proof.

## Replay

Run `python -B finite_deletion_check.py` in this directory with the
[checker](finite_deletion_check.py) and [cuts](cuts.txt) together.
All comparisons use fractions and integer square roots. The cuts partition
the initial box $[0,1]^3\times[0,2]$ in the coordinates $(s,z,r,\mu)$.
Every split uses two closed children with a common face.

| Subdivision | Extra deletion margin | Infeasible | Energy | Deletion | Total leaves |
|---|---:|---:|---:|---:|---:|
| Stored cuts | $0$ | 32 | 228 | 113 | 373 |
| Same stored cuts | $1/1000000$ | 32 | 228 | 113 | 373 |
| Longest-edge bisection | $1/1000$ | 494 | 1,014 | 467 | 1,975 |

The middle-interval submission uses the stored cuts with zero extra margin.
The standalone proof reuses them with the positive margin in the second row.
The larger subdivision is generated
independently by the checker and supplies the extra margin for the paper
estimate $p(n)-p(n-2)\ge1/(1000mn)$.
