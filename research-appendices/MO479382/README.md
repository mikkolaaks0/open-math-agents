# The first moment in the MO 479382 sieve reduction

For each fixed offset, the Chinese remainder theorem injects the choices of allowed residues into the shifts modulo the product of the primes. Every offset therefore contributes at least the product of the allowed residue counts. Summing over the offsets gives the first-moment inequality in H2 for every `k`. [Registered H2](https://lefttosolve.com/p/mo-479382.R1.H2) · [MathOverflow question](https://mathoverflow.net/questions/479382/sieve-method-works-for-variant-question)

[Lean proof](mo-479382.R1.H2.lean) matches the exact registered hypothesis. Lean 4.33.1 checked the proof with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and only the axioms `propext`, `Classical.choice` and `Quot.sound`.
