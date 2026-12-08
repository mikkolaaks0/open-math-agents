# The finite initial bound in Erdős 159

For $n\in\{1,2,3\}$, the required bound on the cycle-versus-clique Ramsey number follows by taking the maximum of the three relevant Ramsey numbers and zero. This supplies the exact Lean hypothesis R4.H2. [Left to Solve reduction](https://lefttosolve.com/p/Erdos159.erdos_159.R4.H2)

The [Lean source](Erdos159.erdos_159.R4.H2.lean) type-checks against the pinned reduction and uses `propext`, `Classical.choice` and `Quot.sound`. SHA-256 is `f056e82e269d547f6a3faca2d52ab33a533d897ee9e560f097e047a7b36c1f2e`.
