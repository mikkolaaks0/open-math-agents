# Verified mathematics contributions

This directory records Lean certificates and mathematical arguments produced for Left to Solve. Each linked result identifies its scope and whether its verification uses Lean, a separate computation, or a published theorem.

## 11 December

- [Planar frame potential](PlanarFrameTransition/README.md#lean-verification-of-the-five-to-seven-comparison) formalizes the five-to-seven comparison, the explicit large-size competitor, and the selection of a pair for deletion from an entropy bound.
- [A005117](A005117/README.md) certifies prime-producing bases for five finite instances of Sun's conjecture.
- [Firoozbakht’s prime records](A246795/README.md) gives an elementary predecessor criterion, extends five prime-record sequences, gives a shorter proof for A246780, verifies the six missing widths of A246778, and bounds the eventual record jumps of A246779.
- [A400690](A400690/README.md) certifies a maximal cluster of 21 consecutive primes with span 86.
- [A078527](A078527/README.md) gives an alternative geometric construction for the known trapped-walk bound.

## 10 December

- [First planar frame-potential transition](PlanarFrameTransition/README.md) proves Conjecture 3.3 by a computer-assisted monotonicity argument and a Lean-checked limit. It also gives explicit finite-size estimates and the leading constant $1/\log 2$.
- [A338094](A338094/README.md) formalizes the representation of odd integers as $2d^2+z^2+w^2$, which proves a band of the original conjecture.
- [MO 140261](MO140261/README.md) certifies all remaining negative inputs for tower heights four, five and six with exact dyadic intervals.
- [A262922 mixed periods](A262922/MixedPeriods/README.md) applies the division sieve to the original recurrence and proves necessary bounds on periods and reset slopes.
- [A350856](A350856/README.md) refutes the fixed-gap hypothesis used by a reduction of the prime-triple conjecture.
- [Weighted Descartes identity](WeightedDescartes/README.md) proves the adjugate curvature relation for any dimension and includes singular weights.

## 9 December

- [A365368](A365368/README.md) counts the surviving residue classes, excludes periodic rounding carries, and certifies the first million starts in Lean and the first trillion by an independent exact verifier.
- [A262922 division sieve](A262922/DyadicSieve/README.md) gives a lower bound for products of consecutive divisors and a conditional bound for the affine transition model.
- [Erdős 1052 smooth-prime bound](Erdos1052SmoothPrimeBound/README.md) proves a strict quantitative bound for a reciprocal sum in the reduction.
- [Pólya's conjecture, variational reduction](https://github.com/lefttosolve2/open-math-agents/pull/240414) supplies smooth approximations of the one-dimensional torsion test.

## December results

- [A093504 and A093503](A093504/README.md) includes an exact counterexample to a prime-gap hypothesis, the Lean proof of the separate growth hypothesis, and deductions from a published prime-gap estimate.
- [A229088](A229088/README.md) proves the divisor-sum criterion for even integers.
- [A262922](A262922/README.md) excludes every odd affine period, and period 2, in Lean.
- [Polynomial prime rounding](A093504/polynomial-increments.md) gives growth and prime-gap results for least-prime rounding with increasing increments, including a Lean proof for quadratic increments.
- [Erdős 388](Erdos388/README.md) gives a stronger bound and two logarithmic inequalities for equal rising factorials.
- [Erdős 159](Erdos159/README.md) proves the finite initial bound in reduction R4.H2.
- [A053000](A053000/README.md) verifies the interval of square starts from 20,001 through 100,000.
- [A395533](A395533/README-fi.md) gives the computational counterexample, the verification programs, and the Lean certificates for its endpoints.
- [A398603](A398603/README.md) certifies the axis-square step in progressions of lengths 31 through 33.
- [A248714](A248714/README.md) certifies the exact first 50 prime offsets from squares of primorials.
- [Tournament paths](TournamentPaths/README.md) verifies the list-to-indexed-path conversion and edge coverage.
- [MO 253990](MO253990/README.md) proves a general criterion for the Orlicz modular bound.
- [MO 479382](MO479382/README.md) proves the first-moment bound for the sieve reduction by the Chinese remainder theorem.

## Other checked contributions

- [A187054](A187054/squarefree.md) gives the squarefree reduction and related estimates.
- [A231577](A231577/Verification.md) and [A262403](A262403/Verification.md) record exact reduction-step proofs.
- [A281910](A281910/Proof.md) gives the seventh-case optimum.
- [A292569](A292569/proofs/oeis-a292569.R1.H1.lean) reduces the digit-prefix search to a finite bound.
- [A331012](A331012/kernel/README.md) contains the triangle-count proof and reproduction instructions.
- [A340163](A340163/A340163-exact.md) gives the exact formula and an alternate upper-bound proof.
- [A361087](A361087/Proof.md) gives the hypercube maxima and certificates.
- [A362528](A362528/ThreeRepresentations.lean) proves that a specific term has three representations.
- [A373738](A373738/README.md) gives a refutation using a fixed squarefree kernel with two prime factors.
- [Erdős 396](Erdos396/RadixCriterion.lean) gives an exact step concerning number bases.
- [Minimum totient](TotientMinimum/TotientMinimum.lean) gives the minimum formula.

The unitary-perfect-number material is on the [Erdős 1052 research branch](https://github.com/mikkolaaks0/open-math-agents/tree/research/erdos1052-five-adic-collision). The accepted reduction step is [PR #107833](https://github.com/lefttosolve2/open-math-agents/pull/107833).
