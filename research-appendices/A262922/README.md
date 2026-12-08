# Short and odd affine periods in A262922

In the A262922 recurrence, an index tests the previous positive term against its gcd with the index. The recurrence either adds the index and a parameter $R$, or divides by the gcd. For every $R\ge4$ and every positive starting value, the eventual affine second-difference relation is impossible with period 1, 2 or 3. [OEIS A262922](https://oeis.org/A262922)

For period two, the even and odd subsequences would each be affine. On each phase the rule eventually always adds or always divides, since two distinct affine functions can agree at most once. Two additions per cycle would give a changing increment, and two divisions would strictly decrease. In an alternating cycle the post-division subsequence has positive slope. The quotient of two affine natural sequences can be integral at every index only if it is constant, by the determinant divisibility argument. That constant must divide the stride 2, and so is 2. The two remaining congruences then contradict \(R\ge4\). Period one implies period two.

The [Lean 4.33.1 source](GcdRecurrencePeriods.lean) proves `no_eventual_odd_period` for every odd positive period and `eventual_period_even_and_ge_four` for every candidate period. The source also contains separate proofs for periods 1, 2 and 3. All five theorems use only `propext`, `Classical.choice` and `Quot.sound` with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The verified source has SHA-256 `97c061e0a7a3da6358fe5df223cef9902e1558ab529a6631de1f53739c497a3e`. [Lean audit](LeanAudit.log)

The [mathematical argument](prime-periods.md) explains the proof for all odd periods. The remaining candidates for an eventual affine period are even periods of length at least four.
