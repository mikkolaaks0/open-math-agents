# Short and prime affine periods in A262922

In the A262922 recurrence, an index tests the previous positive term against its gcd with the index. The recurrence either adds the index and a parameter $R$, or divides by the gcd. For every $R\ge4$ and every positive starting value, the eventual affine second-difference relation is impossible with period 1, 2 or 3. [OEIS A262922](https://oeis.org/A262922)

For period two, the even and odd subsequences would each be affine. On each phase the rule eventually always adds or always divides, since two distinct affine functions can agree at most once. Two additions per cycle would give a changing increment, and two divisions would strictly decrease. In an alternating cycle the post-division subsequence has positive slope. The quotient of two affine natural sequences can be integral at every index only if it is constant, by the determinant divisibility argument. That constant must divide the stride 2, and so is 2. The two remaining congruences then contradict \(R\ge4\). Period one implies period two.

The [Lean 4.33.1 proof](GcdRecurrencePeriods.lean) treats every positive trajectory of the exact recurrence. All three theorems use only `propext`, `Classical.choice` and `Quot.sound` with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

A separate [mathematical proof](prime-periods.md) excludes every odd prime period. It also excludes all powers of 5 and all odd periods $P$ with $\varphi(P)>5P/6$. The existence of an eventual affine period in general remains open.
