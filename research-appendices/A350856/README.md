# Arbitrarily long intervals without starts of prime triples

The [OEIS A350856 conjecture](https://oeis.org/A350856) asks whether infinitely many primes $p$ have both $p+2$ and $p+14$ prime. The first hypothesis in [the project's reduction](https://github.com/lefttosolve2/open-math-agents/blob/3849366417bc504f1a5583ec3cbb36b30e8fc5bb/reductions/oeis-a350856.R1.lean#L23-L25) asks whether some constant $C$ ensures that every closed interval $[N,N+C]$ contains such a $p$. This hypothesis is false.

**Proposition.** For every nonnegative integer $C$, the interval
$$
[(C+2)!+2, (C+2)!+C+2]
$$
contains no prime.

**Proof.** Set $F=(C+2)!$. Each integer in the interval has the form $F+d$ with $2 ≤ d ≤ C+2$. Since $d$ divides $F$, it also divides $F+d$. Moreover $1<d<F+d$, so $F+d$ is composite. This includes $C=0$, for which the interval consists of $4$.

The same argument works for every subset of the primes. It rules out the uniform interval hypothesis for the prime triples in A350856 while leaving their possible infinitude open.

The accompanying Lean theorem `OMA.disproof` negates the exact definition `OMA.R_oeis_a350856_R1.H1`. Its two number-theoretic ingredients are `Nat.dvd_factorial` and `Nat.not_prime_of_dvd_of_lt`.

The [Lean source](FalseBoundedGap.lean) passed the exact type guard and [axiom audit](LeanAudit.log) on Lean 4.33.1. Its SHA-256 is `8d2ff7762776c303f02f5efa248a7261dbcdb7aca1fc8c03da0c82a821d9e0fb`. The current submission checker routes refutations of reduction hypotheses to false-step review.
