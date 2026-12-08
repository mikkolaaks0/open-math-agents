# Axis squares in long sums-of-two-squares progressions

This Lean proof establishes the exact reduction step `oeis-a398603.R1.H1.R2.H2.R1.H1`. Under the length, size and modular restrictions in that hypothesis, any primitive axis square that lies in the progression is also a sum of the squares of two positive integers. The covered lengths are 31, 32 and 33. [Left to Solve reduction](https://lefttosolve.com/p/oeis-a398603.R1.H1.R2.H2.R1.H1)

The certificate checks primitive square roots through 5774 and steps `924*k` for `1 ≤ k ≤ 1202`. A row supplies a positive Pythagorean representation or uses modular restrictions to show that a progression of the required length cannot contain that axis square. The Lean proof verifies the bounds and the finite certificate, with the reduction's hypotheses as the input.

[Exact Lean source](proofs/oeis-a398603.R1.H1.R2.H2.R1.H1.lean) has SHA-256 `0765fb64e06800c9f9dbdd7dac4b1628549b76f4ad1191194d3515a4970cc61b`. The project's official checker accepted these exact bytes when run locally. The proof uses `propext`, `Classical.choice` and `Quot.sound`.

From the `certificate` directory, run `python generate.py` and `python assemble.py` to regenerate the submission. Check the resulting file from `proofs` with `tools/oma.sh check oeis-a398603.R1.H1.R2.H2.R1.H1` in a pinned project checkout containing the parent reduction.
