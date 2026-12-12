# Strict monotonicity from seven vectors onward by weighted pair deletion

For each odd number $n\ge3$ of planar unit vectors let $p(n)$ be the transition
exponent of the repeated coordinate axes as in [the finite bounds](proof.md).
For every odd $n=2m+1\ge9$ we obtain the quantitative estimate
$$
       p(n)-p(n-2)\ \ge\ {1\over 1000mn}\ >\ {1\over 500n^2}.
$$
This is a computer-assisted mathematical proof. It uses one rational
subdivision in four bounded variables for all sizes. The corresponding
Lean target asks for non-strict monotonicity on a finite interval. The
quantitative estimate here is a separate paper argument.

We write $F_p(X)=\sum_{i\ne j}|\langle X_i,X_j\rangle|^p$ and $A_n$ for
the repeated axes. The energy of the axes is independent of $p>0$, whereas
the energy of any competitor is nonincreasing in $p$. In particular, at every
$p>p(n)$ a strict competitor exists. We first give a strict competitor at
size $n-2$ at the explicit exponent $P=2-4/(3n)$. Then we transport any
strict violation at size $n$ and exponent $p\le P$ to size $n-2$. Finally
we control the energy cost of a small decrease in the exponent.

## A single smaller competitor

Put $r_*=1/n$, $b=(1-r_*)/2$, $q=P/2$. In the original plane use one
copy of $(1,0)$ and $(n-3)/2$ copies each of
$(\sqrt b,\pm\sqrt{1-b})$. Its energy minus the repeated-axis energy is
$$
 (n-3)\left(2b^q+{n-3\over2}r_*^{2q}-1\right).
$$
Define $x=-2\log b/(3n)$ and $y=4\log n/(3n)$. The parenthesis equals
$$
  {2n(n-1)(e^x-1)+(n-3)e^y-2n\over 2n^2}.
$$
We have $\log 2<52/75$ and $\log20<3$, the latter also following from
$20^{31}<2^{134}$. The tangent bound $\log z\le z-1$ gives
$$
 -\log b\le {52\over75}+{1\over n-1},\qquad \log n\le2+{n\over20}.
$$
Hence $x\le2(52n+23)/(225n(n-1))$ and $y\le2(n+40)/(30n)$.
For $z\ge0$, $(2-z)e^z\le 2+z$ since the derivative of the difference
is $(1-z)e^z-1\le0$. Write $d=225n(n-1)-(52n+23)$ and
$v=30n-(n+40)$, both positive. The resulting bounds are
$d(e^x-1)\le2(52n+23)$ and $ve^y\le31n+40$. The numerator above is
at most $-K/(dv)$, where
$$
\begin{aligned}
 K&=2ndv-4n(n-1)v(52n+23)-(n-3)d(31n+40)\\
  &=43n^4-1870n^3+31886n^2-36299n-2760.
\end{aligned}
$$
In fact $K>10n^4$, since
$33n^2-1870n+31886=((33n-935)^2+178013)/33>5000$
and $5000n^2>36299n+2760$ for $n\ge9$. Using $d<225n^2$ and $v<30n$,
the competitor improves over the axes by more than
$$
 { (n-3)\,10n^4\over 2n^2\cdot225n^2\cdot30n}
 \ \ge\ {1\over2025}\ >\ {1\over1000m}.
$$

## Geometric constraints

Suppose now that $0<p\le P$ and $F_p(X)<F_p(A_n)$. Let $u_i$ be the
doubled-angle vectors. Put $S=\sum_i u_i$, $s=|S|$, $\delta=1-s^2$,
$d_{ij}=u_i\cdot u_j$, $t_{ij}=(1+d_{ij})/2$, $h=1-p/2$ and
$$
 g_{ij}=t_{ij}^{1-h}-t_{ij},\qquad C=\sum_{i,j}g_{ij}.
$$
All entries are nonnegative, the diagonal vanishes, and the discrepancy
$F_p(X)-F_p(A_n)=C-\delta/2$ is strictly negative. Thus $s<1$ and $nh\ge2/3$.

Use principal coordinates $(x_i,y_i)$ for the $u_i$ with
$\sum x_i y_i=0$ and $\mu=\sum y_i^2\le n/2$. Take $e$ to be an index
maximizing $y_i^2$. Define
$$
 z=\left|\sum_i x_i\right|,\qquad r=1-|x_e|,\qquad
 t=y_e^2=r(2-r),\qquad u=\mu-t,\qquad a=|z+r-1|.
$$
Then $0\le z\le s\le1$, $0\le r\le1$, and the parity estimates give
$$
 \mu\ge \max\{1-s^2,(2-r)(1-z),t+a(2-a)\}.
$$
Indeed, the sum of the $n$ rounded principal signs is odd, so
$\sum_i(1-|x_i|)\ge1-z$. Each summand contributes
$(1-|x_i|)(1+|x_i|)$ to $\mu$. If the total rounding error is $D$,
these contributions sum to at least both $D$ and $D(2-D)$. This proves
the first two lower bounds. After omitting $e$ the rounded sum is even.
The distance from the remaining sum to any even integer is at least
$|z-|x_e||=a$, giving the third bound by the same argument.

The elementary tangent estimate gives $h\mu(n-\mu)\le2C<1$.
It follows successively that $\mu<3$, $\mu<9/4$, $\mu<2$, by using
$\mu/n\le1/2,1/3,1/4$ respectively in $(2/3)\mu(1-\mu/n)<1$.

We also have $\mu>1/15$. Otherwise the full sign groups have sizes
$m$ and $m+1$ because the rounding error is at most $\mu$ and $s<1$.
If $U$ is the sum of the smaller group, the mass $\sum_{\rm cross}t_{ij}$
with both orders included is $m(m+1)+U\cdot(S-U)\ge m(1-s)$.
For opposite signs $t_{ij}\le(y_i^2+y_j^2)/2\le1/30$. This follows
by squaring the inequality
$\sqrt{(1-y_i^2)(1-y_j^2)}\ge 1-y_i^2-y_j^2+y_i y_j$
when the right side is positive, leaving
$(y_i-y_j)^2(1-y_i^2-y_j^2)\ge0$. Since
$\log30=5\log2+\log(15/16)\ge5(0.693)-1/15>27/8$,
each cross correction is at least $(27/8)h t_{ij}$.
Consequently $2C\ge(27/4)hm(1-s)\ge 2(1-s)\ge\delta$, a contradiction.

## The two tests

Use [the four-moment inequality](uniform-entropy-polynomial.md) and
the normalized bounds in [the earlier deletion proof](uniform-deletion.md).
For clarity, with $B_k=\sum_{i,j} d_{ij}^{2k}(1-d_{ij}^2)$ put
$$
\begin{aligned}
 b &= 2\mu(1-\mu/9), \qquad f=\max(0,1-2u),\\
 J &= \max\{0,(1-t)\mu,t(1-t)+u(1-u)\},\\
 R &= \max\{0,b-2(\mu/9+t)\},\\
 b_1 &=\max\{0,(1-2\mu)b,2(1-4\mu/9)J,Rf\}.
\end{aligned}
$$
These are lower bounds $B_0/n\ge b$, $B_1/n\ge b_1$,
$B_j/n\ge R f^j$ for $j=2,3$. For example, the exceptional row
of $B_0$ equals $\mu+(n-2\mu)t$, and on the remaining pairs
$d_{ij}^2\ge f$. Also $\sum x_i^2 y_i^2\ge J$ and the coefficient
$1-4\mu/9$ stays nonnegative. Substituting these into the entropy
bound and using nonnegativity if the bound is negative yields
$$
 2C \ge {693 b +193 b_1+109 Rf^2 +76 R f^3 -182 s^2/9\over1500}.
$$
The energy test rules out a box whenever the right side is at least $1-s^2$.

For all remaining feasible boxes the checker proves
$$
 u<1,\qquad z+1-r+u<2,\qquad
 D_*+{1\over1000}< {3\over8}(1+s^2-2\rho),
$$
where
$$
 D_*={u\over1+\sqrt{1-u}},\qquad
 \rho=\min\{s,(1-r)z+\sqrt t\sqrt{s^2-z^2}\}.
$$
In particular $u_e\cdot S\le \rho$ and $\sum_{i\ne e}(1-|x_i|)\le D_*$.
The remaining sign groups have equal size $m$ because their rounded
sum is an even integer of absolute value below two.

## Accounting for all correction terms

Delete one uniformly random point from each remaining sign group,
independently. Denote the sum of these two points by $W$ and the two
group sums by $U,V$. Write $\Delta=-S\cdot W+|W|^2/2$.
Since $\mathbb EW=(S-u_e)/m$, $\mathbb E|W|^2/2=1+U\cdot V/m^2$ and
$|U|^2+|V|^2\ge2m^2-2mD_*$, we have
$$
 m\,\mathbb E\Delta\le D_*+\rho-s^2+{1+s^2-2\rho\over 2m}
 <{\delta\over2}-{1\over1000}.
$$
The first inequality uses $2U\cdot V=|S-u_e|^2-|U|^2-|V|^2$
and the nonnegative coefficient of $S\cdot u_e$ in the result.
For the second, subtract the middle expression from $\delta/2$ to obtain
$$
 {m-1\over 2m}(1+s^2-2\rho)-D_*.
$$
This is greater than $1/1000$ by the removal test, since $m\ge4$ and
$1+s^2-2\rho\ge(1-s)^2\ge0$.

For each regular index $i$ count the full ordered row $\sum_j g_{ij}$
and the additional entry $g_{ei}$. These weights sum to $C$ because
$g_{ee}=0$. On deleting any two regular indices their weights count
disjoint entries that are all removed. Each regular row is selected
with probability $1/m$, so the expected correction removed is at least
$C/m$. The expected discrepancy at size $n-2$ therefore satisfies
$$
 \mathbb E\big[F_p(Y)-F_p(A_{n-2})\big]
 < (1-1/m)(C-\delta/2)-{1\over1000m}< -{1\over1000m}.
$$
At least one deletion attains the claimed strict advantage.

## Cost of changing the exponent

Take $p=\min(P,p(n)+\epsilon)$ with $\epsilon>0$. If $p=P$ use
the explicit competitor. Otherwise apply the preceding deletion.
In both cases the resulting configuration $Y$ has advantage greater
than $1/(1000m)$ at size $n-2$. Write $\eta=1/(1000mn)$.
By the [elementary bound](proof.md), $p\ge2-8/n$, hence $p-\eta>1$.

For each absolute inner product $a\in(0,1]$ in $Y$ let $L=-\log a$,
$\lambda=2-p\ge4/(3n)$. If $L\le n$, then
$$
 a^{p-\eta}-a^p\le {\eta L a^p\over1-\eta L}
 \le {\eta(1/\lambda+L)\over 1-\eta L}(a^p-a^2)
 \le {175\over99}\,n\eta(a^p-a^2).
$$
Here $e^v\le1/(1-v)$ for $0\le v<1$, $1-e^{-\lambda L}\ge
\lambda L/(1+\lambda L)$, and $n\eta<1/100$.
Summing uses $\sum(a^p-a^2)<1/2$, which follows from the strict
advantage and the discrepancy identity at size $n-2$.
For $L>n$ the mean value theorem bounds the change by
$\eta L e^{-L}\le\eta n e^{-n}$. There are at most $n^2$ terms
and $e^n\ge n^6/720+n^7/5040>16n^2$ for $n\ge9$.
Zero inner products contribute nothing. Thus the total cost is less
than $(175/198+1/16)n\eta<n\eta$, so $Y$ still improves over the
axes at $p-\eta$. We conclude that
$p(n-2)\le p(n)+\epsilon-\eta$. Letting $\epsilon$ decrease to zero
proves the asserted estimate.

## Verification

Run the [integer and rational checker](finite_deletion_check.py)
with [the cut list](cuts.txt) in the same directory using
**python -B finite_deletion_check.py**. The first subdivision has
865 leaves and verifies the non-strict monotonicity argument with
zero extra margin. The second subdivision uses only longest-edge
bisection and verifies the $1/1000$ margin used here with
1,917 energy leaves, 836 deletion leaves and 974 infeasible leaves.
Both begin with $[0,1]^3\times[0,2]$, update the lower bound on
$\mu$ from the geometric constraints, and enclose square roots by
integer square roots on the $1/8192$ grid. The lower bound for each
concave term $z(1-z)$ uses the lesser of the two endpoint values.
All calculations in the checker are rational. Each cut covers the
whole parent box with its two closed children.
