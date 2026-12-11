# Multiplicity and longest constant runs in A246778

Let $p_j$ be the $j$th prime, $w_j=p_j^{1+1/j}-p_j$, and $b_j=\lfloor w_j\rfloor$. For a nonnegative integer $m$, let $M_m$ count all indices $j$ such that $b_j=m$, and let $R_m$ be the largest number of consecutive indices on which $b_j=m$, taking zero if the value is absent. [OEIS A246778](https://oeis.org/A246778)

**Theorem.** As $m\to\infty$ through the integers, each of $M_m$ and $R_m$ has the expansion

$$\frac{\sqrt e\,e^{\sqrt m}}{2m}
       \left(1+\frac{3}{8\sqrt m}+O(m^{-1})\right).$$

In particular, every sufficiently large integer occurs, and one consecutive run contains all but an $O(m^{-1})$ fraction of its occurrences.

## The real width

Put $p=p_j$ and $L=\log p$. The prime-counting expansion gives

$$j=\frac pL\left(1+\frac1L+\frac2{L^2}+\frac6{L^3}
                      +O(L^{-4})\right).$$

This unconditional estimate follows from the classical prime number theorem with remainder by integration by parts. The same source gives expansions through arbitrary fixed orders. Kourbatov previously analyzed the real width $w_j$ and its first error terms in his appendix. The argument here uses that expansion to count each integer level and its longest contiguous run. [Axler, INTEGERS 18 (2018), A52, equation (3.8)](https://math.colgate.edu/~integers/s52/s52.pdf#page=10) · [Kourbatov, J. Integer Sequences 18 (2015), 15.11.2, Appendix and subsequent corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL18/Kourbatov/kourb7.html)

Since $L/j=O(L^2/p)$,

$$w_j=p\big(e^{L/j}-1\big)
   =\frac{pL}{j}+O(L^4/p)
   =T(L)+O(L^{-2}),\qquad T(L)=L^2-L-1-\frac3L.$$

The four inverse-series coefficients are $1,-1,-1,-3$. The error estimate is uniform over all sufficiently large primes. In particular $w_j\to\infty$, so each $M_m$ is finite.

## An inner interval and an outer interval

For large $t$ let $\lambda(t)$ denote the unique large positive root $T(\lambda)=t$, and put $X(t)=e^{\lambda(t)}$. Write $s=\sqrt m$ and $\lambda=\lambda(m)$. We have $\lambda\sim s$. There is an absolute $C$ such that $|w_j-T(\log p_j)|\le C/(\log p_j)^2$ for all sufficiently large $p_j$. Primes below this cutoff have bounded widths, so they contribute nothing when $m$ is large. For any remaining prime with $b_j=m$, the width expansion implies $\log p_j\sim s$ uniformly: indeed $m\le w_j<m+1$ and $w_j=(\log p_j)^2+O(\log p_j)$. In particular $\log p_j\ge s/2$. This last inequality also holds for all primes between $X(m-1)$ and $X(m+2)$ when $m$ is large.

Set $\eta=(4C+1)/s^2$. Every prime with $b_j=m$ lies between $X(m-\eta)$ and $X(m+1+\eta)$. Conversely, every prime in the closed interval

$$[X(m+\eta),\,X(m+1-\eta)]$$

has $m<w_j<m+1$ and therefore $b_j=m$. This follows by the strict margin $\eta>4C/s^2$ and monotonicity of $T$, since $T'(L)=2L-1+3/L^2>0$ for large $L$. The indices of the primes in the inner interval are consecutive. Thus its prime count bounds $R_m$ from below, and the outer prime count bounds $M_m$ from above.

## Counting the primes in both intervals

The inverse has the expansion

$$\lambda=s+\tfrac12+\tfrac{5}{8s}+O(s^{-2}),\qquad
 X(m)=\sqrt e\,e^s\left(1+\tfrac{5}{8s}+O(s^{-2})\right).$$

Indeed, substituting $s+1/2+5/(8s)$ in $T$ gives $m+O(s^{-1})$, and $T'$ is of order $s$. Uniformly for $|t-m|\le2$, implicit differentiation gives

$$\lambda'(t)=\frac{1}{2\lambda(t)-1+3/\lambda(t)^2}
             =\frac{1}{2s}+O(s^{-3}).$$

Consider either the inner or the outer interval, with endpoints $A=X(m+O(\eta))$, $B=X(m+1+O(\eta))$. Integrating the derivative and recalling $\eta=O(s^{-2})$ yields

$$\log A=\lambda+O(s^{-3}),\qquad
  \log(B/A)=\frac{1}{2s}+O(s^{-3}),$$

and hence

$$B-A=X(m)\left(\frac{1}{2s}+\frac{1}{8s^2}
                         +O(s^{-3})\right).$$

To count the primes one needs a remainder smaller than the main short-interval term. The same prime-counting expansion above implies

$$\pi(y)=\operatorname{li}(y)+O\!\left(\frac{y}{\log^4 y}\right).$$

Subtract this estimate at $B$ and at $A$. Endpoint inclusions can change the count by at most two. Throughout the interval $1/\log y=\lambda^{-1}+O(s^{-3})$. It follows that

$$\#\{p\in[A,B]\}
   =\frac{B-A}{\lambda}+O\!\left(\frac{X(m)}{s^4}\right)
   =\frac{X(m)}{2s^2}\left(1-\frac1{4s}+O(s^{-2})\right).$$

Substituting the expansion for $X(m)$ gives the displayed theorem, since $5/8-1/4=3/8$. The two enclosing counts share the same first two terms. Applying their difference to $M_m-R_m$ gives the relative $O(m^{-1})$ bound.
