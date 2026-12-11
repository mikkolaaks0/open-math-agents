# A246795 small record primes

The exact statement of A246795.R1.H1 assigns a witness to every record index $N\ne1$ for which $p_N\le200$. The five pairs $(N,m)$ are $(2,1),(4,1),(9,1),(24,2),(30,2)$. Their record primes are $3,7,23,89,113$. This result discharges the finite hypothesis of the reduction.

The proof verifies a table through $p_{47}=211$ by trial division and counts primes in disjoint successive intervals. Trial divisors through 14 suffice for every table entry. For each non-record index the table gives an earlier index whose outgoing gap is at least as large. For each remaining $N$ it gives $m$ and the integer inequalities

$$p_N^{\,k}<p_k^{\,k+1}\le p_{N+1}^{\,k},\qquad k=N-m.$$

They imply $p_N<p_k^{1+1/k}\le p_{N+1}$. The exact counting theorem of the parent reduction then gives $A182134(k)=m$.

**Reproduction.** Run the standalone audit source with the project's pinned Lean 4.33.1 and Mathlib from this directory.

~~~sh
lake env lean -j 1 -M6200 SmallLowAudit.lean
~~~

The December 11 run exited 0 without warnings and printed

~~~text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The audit source contains the exact registered sequence definitions, the verified parent counting theorem, the exact H1 definition and the project-form proof body. The imports are limited to seven Mathlib modules for this build. The project-form source replaces this local prelude by its canonical parent-module import. Its static gate validated the exact target OMA.R_oeis_a246795_R1.H1 with no errors. Earlier attempts with the full import and less efficient prime counts reached the host's internal memory ceiling. Publication and upstream checker status are tracked separately.

| File | SHA-256 |
|---|---|
| proofs/oeis-a246795.R1.H1.lean | 9eb0a2d791f0e28c149d196085b2ad9dbb9553992e6ec303785d0349239edd3a |
| SmallLowAudit.lean | 2d66cbacc13063325ba9f2de97b29e42bfc0720b8756f2ecd2553bb972aa45d4 |
| PredecessorReduction.lean | 7e1b06cf941446ef38b5616d2784766d5ab91b4f969bb2de97689e82f4a68a82 |
