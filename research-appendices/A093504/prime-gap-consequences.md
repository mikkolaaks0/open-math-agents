# Growth of A093503 and the frequency of A093504 indices

Let $b_0=2$, and let $b_{i+1}$ be the smallest prime at least $b_i+i+1$. An index $i$ contributes to A093504 exactly when $b_i$ and $b_{i+1}$ are consecutive primes. The elementary bounds below and an unconditional prime-gap theorem yield

$$
b_n=2+\frac{n(n+1)}2+O_\varepsilon(n^{1.73+\varepsilon}),\qquad
\#\{i<N:b_i,b_{i+1}\text{ are consecutive primes}\}
    =O_\varepsilon(N^{0.46+\varepsilon}).
$$

Both statements hold for every fixed $\varepsilon>0$. Hence $b_n\sim n^2/2$, and the exceptional indices have natural density zero. The bound allows infinitely many exceptions. [OEIS A093503](https://oeis.org/A093503) and [OEIS A093504](https://oeis.org/A093504)

## Elementary estimates

Write $T_n=n(n+1)/2$ and let $\pi(x)$ count the primes at most $x$. The choice of $b_{i+1}$ gives $b_{i+1}\ge b_i+i+1$. Every prime strictly between $b_i$ and $b_{i+1}$ lies among the $i$ integers from $b_i+1$ through $b_i+i$. Including the right endpoint adds at most one more prime. Summing from $i=0$ gives

$$
b_n\ge 2+T_n,\qquad \pi(b_n)\le 1+T_n.
$$

For $n>500$, the Lean proof in `GrowthBounds.lean` supplies $b_n<n^3$. It uses the elementary Chebyshev estimate $x\le 3\pi(x)\log x$ for integral $x\ge16384$. By the lower bound above, this estimate applies also to $x=b_n$. Thus

$$
b_n\le 3\pi(b_n)\log b_n\le 9(1+T_n)\log n.
$$

The explicit Chebyshev lemma comes from a previously accepted Left to Solve reduction. [PrimeRecordDensity.count_density](https://github.com/lefttosolve2/open-math-agents/blob/7e73687e21068d06e29d14dc44c3076158811360/reductions/oeis-a246780.R3.lean#L268-L285)

## Two finite inequalities

For a prime $p$, let $p^+$ denote the next prime. Set

$$
M(x)=\sum_{p\le x\atop p\text{ prime}} (p^+-p)^2,
\qquad E(K)=\{i: K\le i<2K,\ b_i^+=b_{i+1}\}.
$$

For all integers $K,n\ge0$,

$$
K^2 |E(K)|\le M(b_{2K}),\qquad
(b_n-2-T_n)^2\le nM(b_n).
$$

For the first inequality, each $i\in E(K)$ provides the gap starting at $b_i$. Its length is at least $i+1\ge K$, and the strictly increasing sequence has distinct left endpoints. Each endpoint lies below $b_{2K}$.

For the second, put $e_i=b_{i+1}-b_i-i-1\ge0$ and denote by $r_i$ the prime immediately preceding $b_{i+1}$. The defining minimality gives $b_i\le r_i<b_i+i+1\le b_{i+1}$, so $e_i\le r_i^+-r_i$. The intervals $[b_i,b_{i+1})$ are disjoint, and each contains its $r_i$. Therefore $\sum_{i<n} e_i^2\le M(b_n)$. The left side of the desired inequality is $(\sum_{i<n} e_i)^2$ by telescoping. Cauchy–Schwarz bounds this by $n\sum_{i<n}e_i^2$.

## Applying the prime-gap theorem

Julia Stadlmann's Theorem 1 states $M(x)\ll_\delta x^{1.23+\delta}$ for every $\delta>0$. Its sum uses exactly the left endpoint convention in $M$, including the possible gap ending above $x$. [Stadlmann, *On the mean square gap between primes*, Theorem 1](https://arxiv.org/html/2212.10867v2#S1)

First use $b_n\ll n^2\log n$. For any $\eta>0$, choose $\delta=\eta/4$. The inequality $(\log n)^{1.23+\delta}\ll_\eta n^{\eta/2}$ gives

$$
M(b_n)\ll_\eta n^{2.46+\eta}.
$$

The first finite inequality now yields $|E(K)|\ll_\eta K^{0.46+\eta}$. The dyadic intervals $[2^j,2^{j+1})$ cover the positive indices up to any $N$, with at most one partially used final interval. Their bounds form a geometric series with sum $O_\eta(N^{0.46+\eta})$. Index zero contributes at most one. Choosing, for example, $\eta=0.1$ proves density zero. The second finite inequality gives

$$
0\le b_n-2-T_n\ll_\eta n^{1.73+\eta/2}.
$$

Putting $\eta=2\varepsilon$ proves the stated error bound. Any fixed $0<\varepsilon<0.27$ then yields the asymptotic formula. The published mean-square estimate is an external input to this final analytical deduction. The project already mentioned $b_n\sim n^2/2$ informally in its earlier reduction. [Earlier reduction](https://github.com/lefttosolve2/open-math-agents/blob/7e73687e21068d06e29d14dc44c3076158811360/reductions/oeis-a093504.R1.H2.R1.lean)
