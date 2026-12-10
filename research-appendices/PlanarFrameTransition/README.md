# The first planar frame-potential transition

For $N=2k+1$, let $p(N)$ be the cutoff for the initial interval of exponents on which $k+1$ copies of one coordinate axis and $k$ copies of the other minimize the planar frame potential. The limit and the monotonicity of these cutoffs are the two parts of [Conjecture 3.3](https://arxiv.org/pdf/2212.04444#page=12).

- [Finite-size bounds](proof.md) proves $2-2/(N-1)\le p(N)\le 2-1/(2N)$ for every odd $N\ge3$.
- [Sharp asymptotic](sharp-asymptotic.md) proves $\lim_{k\to\infty}(2k+1)(2-p(2k+1))=1/\log 2$.

- [Consecutive differences](eventual-monotonicity.md) proves $N^2(p(N+2)-p(N))\to2/\log 2$ for odd $N$.
- [Explicit starting index](effective-monotonicity.md) proves strict consecutive increase once the larger odd size is at least 100,001. After the first comparison from the published results, 49,997 finite indices remain.

- [First comparison](first-comparison.md) gives an independent elementary proof of $p(3)<8/5\le p(5)$.

The exact limit $p(N)\to2$ passed the pinned [Lean axiom audit](LeanAudit.log) and was submitted as [PR #247596](https://github.com/lefttosolve2/open-math-agents/pull/247596). The checked proof has SHA-256 13bce5092c8be2a2b6b7aa44219b9d9a71933a95b3889179a3ec2f2d9cd2c361. The project's [H2 step](https://lefttosolve.com/p/arxiv-2212.04444.R1.H2) requests the limit $p(N)\to2$. The H1 step asks for monotonicity at consecutive odd sizes.

The [checked monotonicity reduction in PR #247653](https://github.com/lefttosolve2/open-math-agents/pull/247653) isolates the first comparison, the finite middle interval, and the explicit tail bound.
