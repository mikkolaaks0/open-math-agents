# Conditional Lean proof for the A093504 value set

`PowerSaving.lean` deduces growth and counting bounds from the single hypothesis `MeanSquareGaps`. This is the natural-number instance of Julia Stadlmann's Theorem 1. For each $\delta>0$, the sum of squared consecutive prime gaps with left endpoint at most $x$ is $O_\delta(x^{1.23+\delta})$. Lean also proves that the upper-bound definition used in the file is equivalent to Mathlib's ordinary big-O notation. [Stadlmann, *On the mean square gap between primes*, Theorem 1](https://arxiv.org/html/2212.10867v2#S1)

For the sequence $b_0=2$, with $b_{n+1}$ the least prime at least $b_n+n+1$, the conclusions hold for every fixed $\varepsilon>0$.

| Declaration in `A093504Asymptotics` | Conclusion |
|---|---|
| `excess_power_bound` | $b_n-2-n(n+1)/2=O_\varepsilon(n^{1.73+\varepsilon})$. |
| `quadratic_asymptotic` | $b_n/n^2\to 1/2$. |
| `exceptional_count_bound` | The number of indices $i<N$ at which $b_i,b_{i+1}$ are consecutive primes is $O_\varepsilon(N^{0.46+\varepsilon})$. |
| `exceptional_density_zero` | The proportion of such indices among $0,\ldots,N-1$ tends to zero. |
| `value_count_bound` | The number of elements below $X$ in the actual set defining A093504 is $O_\varepsilon(X^{0.23+\varepsilon})$. |

For the last statement, the unconditional lemma `values_le_prefix` bounds this value count by the index count up to $\lfloor\sqrt{2X}\rfloor+1$. Indeed, $b_i<X$ and $2+i(i+1)/2\le b_i$ give $i^2\le 2X$. The value bound follows by applying the index estimate with $2\varepsilon$ and taking square roots. The power saving quantifies the possible exceptions and leaves open whether the four known values exhaust the set.

A related earlier Left to Solve reduction for the distinct sequence A064337 also assigns prime-rounding errors to distinct consecutive prime gaps and invokes Stadlmann. Its recurrence increments by the indexed prime. Here the increment is the index itself, and the formal conclusions include a bound for the A093504 value set. [A064337 reduction and credit](https://github.com/lefttosolve2/open-math-agents/blob/7e73687e21068d06e29d14dc44c3076158811360/reductions/oeis-a064337.R1.H2.R1.lean)

With the project's pinned Lean 4.33.1 toolchain and the merged A093504 reduction staged, compile `GrowthBounds.lean` and `GapTransfer.lean` into their corresponding top-level modules before checking `PowerSaving.lean`. The two finite prime-gap inequalities and the starting growth bound are unconditional. The 71-page analytical estimate in Stadlmann's paper enters the Lean file as a hypothesis.

On 8 December 2026 the final Lean run exited successfully with zero warnings. The axiom report for all nine public theorems lists exactly `propext`, `Classical.choice` and `Quot.sound`. The SHA-256 digest of `PowerSaving.lean` is `33cb93ad7ad24a24392e4905c4b62e730001dae418aba90fad7eadb28bf91e01`.
