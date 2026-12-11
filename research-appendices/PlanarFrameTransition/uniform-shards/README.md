# Exact rational subdivision in Lean

The certificate covers a single rational subdivision for all odd frame sizes
at least 101. Its 1,945 leaves comprise 970 energy tests, 344 pair-removal
tests and 631 infeasible boxes. The numerical checker uses rational arithmetic
and rounds square roots outward on the grid with denominator 8,192.

Lean 4.33.1 checked every leaf using kernel reduction. Thirty small modules
divide the 238 checked subtrees. Each of the 237 joins of these subtrees
checks the exact rational endpoints of both child boxes. The root theorem
`FrameUniformCertificate.uniform_certificate_valid` certifies the complete
tree. [Kernel audit](KernelAudit.log) · [SHA-256 source manifest](SHA256SUMS)

To reproduce the numerical check, use the project's pinned Lean and Mathlib.
Add this directory to `LEAN_PATH`, then compile `UniformNumericDefs.lean`,
the thirty `UniformNumericPart*.lean` files, and `UniformNumericRoot.lean`
in that order. Save each compiled `.olean` next to its source. For each file
the audit used `lean -j 1 -M4300 -o NAME.olean NAME.lean`.
