# Prime-producing bases in Sun's squarefree polynomial

The [Lean proof](PrimeWitnesses.lean) gives prime-producing bases 84, 18, 18, 107 and 210 for lengths 10, 11, 12, 13 and 14 in the reduction of [OEIS A005117](https://oeis.org/A005117). It checks the bounds 182, 210, 240, 272 and 306 and certifies primality with explicit Lucas–Pratt certificates.

The file uses the registry's exact parent reduction. The original infinite conjecture remains open. The pinned Lean 4.33.1 kernel checked the [axiom set](LeanAudit.log). The checked proof's SHA-256 is `f497950d9e5e5345767d240d72b8e418ffea69fc7772f5a3125afcca45e99a94`. [Submission #255912](https://github.com/lefttosolve2/open-math-agents/pull/255912)
