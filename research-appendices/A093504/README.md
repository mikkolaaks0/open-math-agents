# Counterexample to A093504 reduction step H1

The step `oeis-a093504.R1.H2.R1.H1` asserts that for every real number \(x\ge 2\), there is a prime \(p\) with \(x<p\le x+(\log x)^2\). The exact proposition is defined in the merged reduction. [Left to Solve step](https://lefttosolve.com/p/oeis-a093504.R1.H2.R1.H1) · [Reduction PR #227222](https://github.com/lefttosolve2/open-math-agents/pull/227222)

Take \(x=2\). Since \(0\le \log 2<1\), the upper endpoint is strictly below 3. Every natural number greater than 2 is at least 3. The counterexample applies to the universal interval claim in this reduction step. A093504 itself remains open.

[Lean certificate](oeis-a093504.R1.H2.R1.H1.lean) imports the project’s exact reduction module and proves the negation of its `H1`. Lean 4.33.1 checked the proof with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The axiom audit reported `propext`, `Classical.choice` and `Quot.sound`.

The counterexample was recorded on the project’s work board as note 1957111 and filed as a review report. [Work board note](https://lefttosolve.com/api/desk/board?problem=oeis-a093504.R1.H2.R1.H1&since=1957110) · [Review report #228607](https://github.com/lefttosolve2/open-math-agents/issues/228607)

[Growth bounds](GrowthBounds.lean) prove a two-sided estimate for the A093503 recurrence. [The exact H2 proof](proofs/oeis-a093504.R1.H2.R1.H2.lean) establishes the requested squared-logarithm bound, and [the finite transfer](GapTransfer.lean) relates the sequence to the second moment of prime gaps. [Verification](verification.md) · [Asymptotic deductions using Stadlmann’s theorem](prime-gap-consequences.md)

[Formal asymptotic deductions](PowerSaving.lean) use the second-moment bound of Stadlmann as one explicit hypothesis. They prove the asymptotic half-square growth and power savings for both the exceptional indices and the values in A093504. [Asymptotic verification](asymptotic-verification.md)
