# Even terms of A229088

Let \(\sigma(k)\) and \(\bar\sigma(k)\) be the sums of the divisors and the nondivisors of \(k\) in \([1,k]\). For every even \(k>1\),
\[
\sigma(k)\equiv\bar\sigma(k)\pmod k \quad\Longleftrightarrow\quad
4\gcd(\sigma(k),k)=k.
\]
Writing \(k=2j\), the two sums add to \(j+2j^2\). Equal residues therefore amount to \(2\sigma(k)\equiv j\pmod{2j}\). This forces \(j=2d\) and \(\sigma(k)\equiv d\pmod{2d}\), the same as \(\gcd(\sigma(k),4d)=d\). [OEIS A229088](https://oeis.org/A229088) · [Registered step](https://lefttosolve.com/p/oeis-a229088.R2.H1)

[Lean proof](oeis-a229088.R2.H1.lean) imports the registered reduction and matches its H1 type. Lean 4.33.1 checked the proof with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and only the axioms `propext`, `Classical.choice` and `Quot.sound`.

The exact proof was submitted to Left to Solve. [Pull request #228625](https://github.com/lefttosolve2/open-math-agents/pull/228625)
