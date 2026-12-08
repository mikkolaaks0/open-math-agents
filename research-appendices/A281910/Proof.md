# The seventh partial-sum constant is 2124

Jeffrey Shallit's OEIS entry A281910 asks how small the coefficients of p(X)/(1−X)ⁿ can remain when every coefficient of p(X) is either +1 or −1. For n=7 the entry reports a lower bound of 2124 and conjectures equality. A periodic construction attains that bound. [OEIS A281910](https://oeis.org/A281910)

Starting from seven zeros, read a sign s. Add s to the first coordinate, then add the updated first coordinate to the second, and continue in order through the seventh coordinate. After the k-th sign, the seventh coordinate is the coefficient of degree k−1 of p(X)/(1−X)⁷.

## A periodic construction

The 1664 signs in `cycle2124.json` return all seven coordinates to zero. The minimum of the seventh coordinate is −1948 and the maximum is 2124. The entire trajectory repeats when the period repeats, so the bounds hold indefinitely. In zero-based indexing the positive maximum is attained at 81 and 1575. The minimum is attained at 743 and 913.

The Lean proof stores a single period of the seventh coordinates. It verifies their absolute bounds, recovers the first seven signs by one-sided differences, and checks the seventh finite difference at every residue modulo 1664. This verifies directly that multiplication of the resulting formal power series by (1−X)⁷ gives a series with every coefficient equal to +1 or −1.

## Excluding 2123

From any seven-coordinate state the updates are nondecreasing in each coordinate and in the next sign. After t more signs any continuation therefore lies coordinatewise between the all-minus and all-plus continuations. Discard a state if its seventh coordinate already violates the proposed bound, if the all-minus continuation exceeds 2123, or if even the all-plus continuation is below −2123. It suffices to make these future tests at t = 1, 2, 3, 4, 6, 8, 12, 16, 20, 24, 32 and 48.

Starting from zero, enumerate both signs at every step among the remaining states. The admissible frontier is empty at depth 106. The independent Python checker fixes the first sign to +1 using sign symmetry. Even before identifying states related by signs, the Lean certificate proves that the unrestricted depth-106 search from zero fails. Thus no infinite sign sequence attains bound 2123, and no smaller bound can be attained either.

Run `python independent.py` to reproduce the two-period construction check, the seventh-difference identity, and the enumeration excluding 2123. Run the supplied Lean file against the catalogue's pinned Lean/Mathlib to check the exact statement. Its entry point is `OMA.solution`.
