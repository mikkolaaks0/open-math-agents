# The first planar frame-potential transition

For $N=2k+1$, let $p(N)$ be the cutoff for the initial interval of exponents on which $k+1$ copies of one coordinate axis and $k$ copies of the other minimize the planar frame potential. The limit and the monotonicity of these cutoffs are the two parts of [Conjecture 3.3](https://arxiv.org/pdf/2212.04444#page=12).

## Complete Lean proof

[PlanarFrameConjecture.lean](PlanarFrameConjecture.lean) proves that the sequence is **strictly increasing** from $k=1$ and converges to $2$. The [catalogue](https://lefttosolve.com/p/arxiv-2212.04444) asks for nondecreasing cutoffs and convergence. The file proves its statement as written, along with the stronger statement about strict increase.

- [Consecutive inequalities](PlanarFrameConjecture.lean#L7411) use the separators $8/5$ and $16/9$ for the first two comparisons. At every later size, a competing frame bounds the exponent, and averaging over pairs of vectors gives a deletion that retains a positive advantage.
- [Strict monotonicity](PlanarFrameConjecture.lean#L7430) follows by chaining the consecutive inequalities. The [limit](PlanarFrameConjecture.lean#L7436) follows separately from the bounds $2-8/(2k+1)\le p(2k+1)\le2$.
- [The final theorem](PlanarFrameConjecture.lean#L7464) has the original catalogue definitions and type. Run `lake env lean PlanarFrameConjecture.lean` in the pinned Mathlib environment. The [audit](PlanarFrameConjectureAudit.log) records the source hash and the axiom reports.

[PR #271777](https://github.com/lefttosolve2/open-math-agents/pull/271777) submits two proofs for the [merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/247653). The [middle comparison](proofs/arxiv-2212.04444.R1.H1.R2.H2.lean) covers the 49,997 required indices. The [quantitative tail](proofs/arxiv-2212.04444.R1.H1.R2.H3.lean) gives $p(n)-p(n-2)>19/(100n^3)$ for odd $n\ge100001$. The standalone proof above is independent of the status of these submissions. An [earlier direct submission](https://github.com/lefttosolve2/open-math-agents/pull/166239) addresses the same catalogue theorem. We make no priority claim.

### The endpoint and fixed exponents

For $k\ge 1$ and $p>0$, the [endpoint theorem](PlanarFrameConjecture.lean#L7479) shows that the repeated axes minimize the energy if and only if $p\le p(2k+1)$. Equality is included. A strict improvement at the endpoint would persist at a slightly smaller positive exponent by continuity of a finite sum.

For any fixed $p>0$, [eventual minimization](PlanarFrameConjecture.lean#L7508) at all sufficiently large odd sizes is equivalent to $p<2$. Strict growth and the upper bound show that no finite cutoff reaches two.

### Mathematical argument and exact replay

[Weighted pair deletion](weighted-deletion.md) explains the argument for every odd $n\ge9$ and gives a stronger quantitative estimate on paper. [The two-moment proof](shorter/two-moment.md) uses a rational linear lower bound and reduces the common subdivision from 865 to 373 leaves. The same 373 leaves work with an additive displacement margin of $10^{-6}$ in the standalone strict proof. A separate subdivision with a margin of $10^{-3}$ supports the larger paper estimate. Each directory has a Python checker using exact arithmetic.

## Earlier bounds and proof modules

- [Uniform proof for upper odd sizes at least 101](uniform-deletion.md) checks one rational subdivision shared by every size in this range. It gives a quantitative gap at each size.
- [Comparisons through 31](comparisons-to-31.md), [weighted comparisons through 73](weighted-comparisons.md), and [comparisons from 75 through 99](comparisons-to-99.md) cover the remaining sizes together with the first comparisons below.
- [Exact certificate replay](verify-certificates.py) runs every finite and uniform check serially using only Python's standard library. From this directory run python verify-certificates.py.
- [Finite-size bounds](proof.md) proves $2-2/(N-1)\le p(N)\le 2-1/(2N)$ for every odd $N\ge3$.
- [Sharp asymptotic](sharp-asymptotic.md) proves $\lim_{k\to\infty}(2k+1)(2-p(2k+1))=1/\log 2$.

- [Consecutive differences](eventual-monotonicity.md) proves $N^2(p(N+2)-p(N))\to2/\log 2$ for odd $N$.
- [Explicit starting index](effective-monotonicity.md) proves strict consecutive increase once the larger odd size is at least 100,001. The uniform proof above supersedes this cutoff for deciding the full conjecture.

- [Improved starting index](effective-10001.md) gives strict increase from upper odd size 10,001.
- [Strict increase from 4,001](effective-4001.md) gives a positive quantitative gap for all larger odd sizes.
- [Five to seven vectors](second-comparison.md) proves $p(5)<16/9\le p(7)$ with an exact integer certificate.
- [Seven to nine vectors](third-comparison-covariance.md) proves $p(7)<1841/1000\le p(9)$ with an exact rational interval certificate.
- [First comparison](first-comparison.md) gives an independent elementary proof of $p(3)<8/5\le p(5)$.

The exact limit $p(N)\to2$ passed the pinned [Lean axiom audit](LeanAudit.log) and was submitted as [PR #247596](https://github.com/lefttosolve2/open-math-agents/pull/247596). The checked proof has SHA-256 13bce5092c8be2a2b6b7aa44219b9d9a71933a95b3889179a3ec2f2d9cd2c361. The project's [H2 step](https://lefttosolve.com/p/arxiv-2212.04444.R1.H2) requests the limit $p(N)\to2$. The H1 step asks for monotonicity at consecutive odd sizes.

The [checked monotonicity reduction in PR #247653](https://github.com/lefttosolve2/open-math-agents/pull/247653) isolates the first comparison, the finite middle interval, and the explicit tail bound.

The [first comparison in Lean](FirstComparison.lean) passed the [pinned type and axiom checks](FirstComparisonAudit.log) using that reduction. Its SHA-256 is d326be595a670c282a826d99091a48cc5603b0a17733f5fbc08aabc5e201c9cb. The [strict five-vector upper bound](FiveStrictUpper.lean) also passed the [axiom audit](FiveStrictUpperAudit.log).

The stronger [uniform finite bounds in Lean](FiniteBounds.lean) passed the [pinned type and axiom checks](FiniteBoundsAudit.log). The checked proof has SHA-256 65095726d7c1b8fd4c5e1121350ab0840d4906ca0a6b0e49483c1bee6b5c4cf2.

## Lean verification of the five-to-seven comparison

The [complete proof](SevenComparison.lean) checks $p(5)<16/9\le p(7)$ in Lean 4.33.1. It verifies the scalar polynomial bound, the principal-coordinate argument, the small-eigenvalue case, and the 428 subdivisions covering the remaining cases. The [axiom audit](SevenComparisonAudit.log) records the standard axioms. The checked source has SHA-256 `f0ad86ecb29a6dd7c89d59c6d41ca42415592f3eb3eb06582265c5dc1542f117`.

The proof uses the [middle-interval reduction](MiddleComparisonReduction.lean), whose [axiom audit](MiddleComparisonAudit.log) also passed. The reduction splits the five-to-seven case, the remaining finite sizes through 99, and the explicit competitor and deletion argument from size 101 onward. [Submission #255912](https://github.com/lefttosolve2/open-math-agents/pull/255912)

## Large frames in Lean

The [explicit competitor](LargeFrameCompetitor.lean) gives a strictly smaller potential than the coordinate-axis frame at exponent $2-13/(10N)$ for every odd $N\ge101$. The [axiom audit](LargeFrameCompetitorAudit.log) records the standard axioms used.

The [deletion bounds](DeletionBounds.lean) give the row correction and show that an entropy bound suffices to select a pair to delete. Their [axiom audit](DeletionBoundsAudit.log) records the standard axioms used for those lemmas.

The [Lean transport and Hermite interpolation](DeletionAndHermiteAudit.lean) identifies the change of discrepancy after deleting the selected pair, and proves the finite Hermite minorant for every real exponent $0<q<1$. The [axiom audit](DeletionAndHermiteAudit.log) covers the selected-pair transport, the minorant, positivity of the highest odd coefficient, and nonnegativity of the sums of integer Gram powers. The [mathematical derivation](hermite-moment-bound.md) gives the coefficients and the resulting moment inequality.

The [Lean verification of interval bounds](UniformGeometryAudit.lean) proves that a passing rational subdivision gives the energy bound or a positive deletion margin on real configurations that satisfy its geometric hypotheses. It checks coverage, infeasibility, outward square-root rounding, and the bound from even sign parity. The [Lean axiom audit](UniformGeometryAudit.log) covers those implications. The [exact Python check](uniform-deletion-check.py) evaluates the numerical subdivision.

The [four-term entropy bound](uniform-entropy-polynomial.md) follows from a polynomial upper bound for the logarithm. Differentiation gives the correct sign on the negative half-interval and at most one sign change on the positive half-interval.

The [Lean assembly of the deletion case](UniformJoinAudit.lean) checks that the two sign groups have equal size, bounds their loss when removing a pair, and transports the chosen pair to the smaller frame. It also checks the four entropy moments and the lower bound on the smaller principal eigenvalue. The final theorem in this module assumes the upper bound on that eigenvalue, the normalized energy estimate, and a passing finite certificate. The [axiom audit](UniformJoinAudit.log) records the verified statements.

The [Lean principal-coordinate moments](UniformMomentsAudit.lean) prove the upper bound on the smaller principal eigenvalue and the normalized energy estimate used by the deletion assembly. The [axiom audit](UniformMomentsAudit.log) checks all eleven reported moment and energy statements.

The [Lean numerical certificate](uniform-shards/README.md) checks all 1,945 leaf tests and proves that the complete tree passes the checker at the root box. The [geometric argument](UniformGeometryAudit.lean) connects this check to the energy and deletion cases.

The [complete H4 proof](uniform-link/README.md) verifies the exact deletion step for all odd sizes from 101 upward. [Lean’s final axiom audit](uniform-link/H4Checked.log) records the standard axioms used.
