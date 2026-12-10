# Restrictions on eventual affine periods with a flat phase

These results concern the original [A262922 recurrence](https://oeis.org/A262922). Assume the positive sequence has eventually zero second differences along some positive stride $T$, and at least one phase is constant. The offset is $R$.

- [MixedSieve.lean](MixedSieve.lean) connects the earlier divisor-product estimate to the actual recurrence. Its theorem `A262922Sieve.period_bound_of_flat` gives $2^{B_K$R-7$}\le 6T$ for every $K$. The function $B_K$ is described in the [division sieve notes](../DyadicSieve/README.md).
- [MixedPrimorial.lean](MixedPrimorial.lean) checks that the product of all primes at most $R-7$ divides $T$. The [A262922 board](https://lefttosolve.com/p/oeis-a262922) records a stronger paper bound $R-6$ by @CleitinBala. The Lean proof here gives a direct formalization for $R-7$ using the terminal division run from @logic233-art.
- [Divisor products in consecutive intervals](divisor-intervals.md) gives a paper proof of (log Tge e^{-gamma}Rloglog R-O$R$) for such periods and tracks when higher prime powers are forced. The [exact CRT construction](crt_example.py) exhibits the local obstruction to forcing every small prime square from the terminal run alone.

- [ResetWindow.lean](ResetWindow.lean) certifies that 221,760 is the minimum product of nontrivial divisors at 11 consecutive integers greater than one. In the actual recurrence for $R\ge18$, the reduced slope denominator at the terminal reset is at least 36,960. Every positive update modulus representing that reset is at least 36,960. The source hash is d8caf5198d59b7b5906e8d322b3e9fe6f1f09305abe622c796371171b5ee4156.

The Lean files were checked separately with Lean 4.33.1 and the pinned Mathlib. The declaration audits reported `propext`, `Classical.choice` and `Quot.sound`. They import the [merged R2 reduction](https://github.com/lefttosolve2/open-math-agents/blob/2833412018b05ee918168e6fb62de938663c18a3/reductions/oeis-a262922.R2.lean). Compile the existing `DivisorRun.lean` and `TerminalBound.lean` from the neighboring `DyadicSieve` directory before `MixedSieve.lean`.
