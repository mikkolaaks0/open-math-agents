# Prime rounding after polynomial increments

Let $w_0,w_1,\ldots$ be positive integers. Start at $q_0=2$ and let $q_{i+1}$ be the least prime at least $q_i+w_i$. Put $B_n=2+\sum_{i<n}w_i$ and $E_n=q_n-B_n$. Call $i$ exceptional if $q_i,q_{i+1}$ are consecutive ordinary primes.

For $w_i=(i+1)^2$, the set of exceptional indices is finite, and for every $\varepsilon>0$,

$$
q_n=2+\frac{n(n+1)(2n+1)}6+O_\varepsilon(n^{2.345+\varepsilon}).
$$

In particular $q_n/n^3\to 1/3$. The finiteness proof gives no explicit last exceptional index. Linear increments produce OEIS A093503. For that recurrence the same method gives an upper bound on the number of exceptions, and the question of their finiteness remains open. [OEIS A093503](https://oeis.org/A093503)

## Two inequalities for arbitrary positive increments

For a prime $p$ let $g_p$ be its distance to the next prime. Write $M(x)=\sum_{p\le x}g_p^2$, with prime left endpoints. Then

$$
E_n^2\le nM(q_n),\qquad i\text{ exceptional}\ \Longrightarrow\ w_i^2\le M(q_i).
$$

The amount rounded up at step $i$ is $e_i=q_{i+1}-(q_i+w_i)$. The prime $r_i$ immediately preceding $q_{i+1}$ satisfies $q_i\le r_i<q_i+w_i$ by minimality. Thus $0\le e_i\le g_{r_i}$. Different transitions use disjoint intervals $[q_i,q_{i+1})$ and hence different $r_i$. Cauchy–Schwarz gives $E_n^2=(\sum_{i<n}e_i)^2\le n\sum_{i<n}e_i^2\le nM(q_n)$. If $i$ is exceptional, the gap starting at $q_i$ is at least $w_i$, which proves the second inequality. A related earlier argument treats the recurrence with increments equal to the indexed primes. [A064337 prime-rounding reduction](https://github.com/lefttosolve2/open-math-agents/blob/7e73687e21068d06e29d14dc44c3076158811360/reductions/oeis-a064337.R1.H2.R1.lean)

## Polynomially growing increments

Write $\sigma=1.23$. Stadlmann's Theorem 1 gives $M(x)\ll_\delta x^{\sigma+\delta}$ for each $\delta>0$. Assume $w_i\asymp(i+1)^d$ for some fixed real $d>1/(2-\sigma)-1=23/77$. Then $B_n\asymp n^{d+1}$. For the upper bound each of the $n$ terms is $O(n^d)$, and for the lower bound the last $\lfloor n/2\rfloor$ terms are each $\gg n^d$. [Stadlmann, *On the mean square gap between primes*, Theorem 1](https://arxiv.org/html/2212.10867v2#S1)

Choose $\delta>0$ so that $(d+1)(2-\sigma-\delta)>1$. If $q_n\ge2 B_n$, then $q_n\le2E_n$, so $q_n^{2-\sigma-\delta}\ll_\delta n$. Since $q_n\ge B_n\gg n^{d+1}$, this inequality eventually fails. Consequently $B_n\le q_n<2B_n$ for all sufficiently large $n$. Substituting this bound into the first finite inequality, with $\delta=2\varepsilon/(d+1)$, gives

$$
0\le q_n-B_n\ll_\varepsilon n^{(1+\sigma(d+1))/2+\varepsilon}.
$$

The exponent without $\varepsilon$ is smaller than $d+1$, so $q_n\sim B_n$. For positive integer $d$ and $w_i=(i+1)^d$ this gives $q_n\sim n^{d+1}/(d+1)$.

If $K\le i<2K$ is exceptional, its left endpoint $q_i$ contributes at least $cK^{2d}$ to $M(q_{2K})$, with $c>0$ depending on the sequence. These endpoints are distinct. Using $\delta=\varepsilon/(d+1)$ yields

$$
\#\{i\in[K,2K): i\text{ exceptional}\}
 \ll_\varepsilon K^{\sigma(d+1)-2d+\varepsilon}.
$$

For $d>\sigma/(2-\sigma)=123/77$, choose $\varepsilon$ so that the exponent is negative. The integer on the left vanishes for sufficiently large $K$. This proves finiteness for every integer $d\ge2$.

The same second moment quantifies how many primes each late transition crosses. Put $L_i=\pi(q_{i+1})-\pi(q_i)$. The interval between these two primes is the union of $L_i$ consecutive ordinary gaps. Cauchy–Schwarz gives $w_i^2\le(q_{i+1}-q_i)^2\le L_i M(q_{i+1})$. Thus $L_i\gg_\varepsilon i^{2d-\sigma(d+1)-\varepsilon}$. For $d=2$ this gives $L_i\gg_\varepsilon i^{0.31-\varepsilon}$. The finite estimate and its consequence in this paragraph are paper deductions.

For the quadratic case the Lean argument also gives a short polynomial contradiction. Take $\delta=0.02$ in Stadlmann's result, so that $M(x)^4\ll x^5$. At any exceptional index $n$, $n^{16}\le M(q_n)^4\ll q_n^5\ll n^{15}$. Only finitely many $n$ satisfy that inequality.

## Comparison with a pointwise prime-gap theorem

Baker, Harman and Pintz proved $g_p\ll p^{0.525}$. This theorem alone gives a separate route to finiteness. Put $\theta=0.525$. The selected predecessor primes satisfy $r_i<q_n$ for $i<n$, so $E_n\le \sum_{i<n}g_{r_i}\ll n q_n^\theta$. If $q_n\ge2B_n$, this forces $q_n\ll n^{1/(1-\theta)}$. It contradicts $q_n\gg n^{d+1}$ for large $n$ whenever $d>\theta/(1-\theta)=21/19$. Therefore $q_n\ll n^{d+1}$ in that range. An exceptional gap would now satisfy $n^d\ll g_{q_n}\ll n^{\theta(d+1)}$, which is impossible for large $n$ by the same strict inequality. This wider finiteness range uses the pointwise theorem and is proved here on paper. The quadratic Lean proof uses Stadlmann's second-moment hypothesis. [Baker, Harman and Pintz, *The Difference Between Consecutive Primes, II*](https://doi.org/10.1112/plms/83.3.532)
