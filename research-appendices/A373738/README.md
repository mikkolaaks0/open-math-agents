# A373738, a disproof using two primes

The official conjecture is in `OMAStatements/S_oeis_a373738.lean`.
`proofs/oeis-a373738.lean` proves its negation as `OMA.disproof`.
The theorem `A373738TwoPrimes.arbitrarilyLarge` provides counterexamples
beyond every bound with squarefree kernel 2 × 65537. The proof uses exact
integer counting and real logarithm inequalities.

Verified with Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. To reproduce from an existing
Lake project pinned to these versions, extract the archive, enter the Lake
project directory, and run the following. Set DIR to the extracted directory
and use a colon separator for LEAN_PATH on Linux/macOS or a semicolon on Windows.

    lake env lean -R <DIR> -o <DIR>/OMAStatements/S_oeis_a373738.olean <DIR>/OMAStatements/S_oeis_a373738.lean
    lake env lean <DIR>/proofs/oeis-a373738.lean

In the second command, add DIR to LEAN_PATH so Lean can find the compiled
statement module. The registered statement's original placeholder produces
a warning during its compilation. The axiom audit shows that neither of our
theorems depends on that placeholder.

Registered statement source:
https://github.com/lefttosolve2/open-math-agents/blob/96ce6ee6348ea78a0bc4d116da9db07137cf4da1/statements/oeis-a373738.lean
