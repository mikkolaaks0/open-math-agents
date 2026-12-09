# Smooth-prime reciprocal sum in an Erdős 1052 reduction

Let $T$ be a finite set of primes $p>7$ with $p\equiv1\pmod 3$ and all prime factors of $p+1$ in $\{2,17,29\}$. This Lean proof gives

$$
\sum_{p\in T}\frac1{p-1}\le\frac{354911}{4969440}=\frac1{14}-\frac7{709920}.
$$

Use the geometric series on the $\{2,17,29\}$-smooth integers. Each $p$ contributes the two distinct terms $p+1$ and $(p+1)/2$, which occupy distinct classes modulo 3. Ten additional smooth integers are absent from this contribution, giving the strict margin. The proof checks the few admissible candidates below 31 separately.

`TerminalPrimeBound.lean` is self-contained with the pinned Mathlib version used by Left to Solve. Lean 4.33.1 checked the displayed bound with `propext`, `Classical.choice` and `Quot.sound`.

The [exact reduction-step proof](ExactReductionStep.lean) was also checked in Lean 4.33.1 with the project's pinned prerequisite modules and the same three axioms. The original source SHA-256 is `88de863ba6f10f4cfe4a3ee30cf3dec939dd4fbc18128edb6fd5c776c8ed8ff1`.

This gives a quantitative result for one hypothesis deep in the Erdős 1052 reduction. [Left to Solve hypothesis](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R2.H2.R1.H2.R3.H1)
