# Exact H4 statement

The [Lean proof](H4Checked.lean) links the checked rational subdivision to the
analytic deletion proof. For every odd frame size $N\ge101$, a strict
competitor at an exponent $0<p<2-(32/25)/N$ yields a strict competitor with two
fewer vectors. The conclusion has the exact type of H4 in the [middle-interval
reduction](https://github.com/lefttosolve2/open-math-agents/pull/255912).

## Reproduction

Use the project's pinned Lean 4.33.1 and Mathlib, with the original frame
statement and the middle-interval reduction available on the Lean path. Build
the [32 numerical modules](../uniform-shards/README.md) first. Add both this
directory and the numerical directory to `LEAN_PATH`, with this directory
before the parent appendices directory. This selects the version of
`UniformGeometryAudit` that imports the numerical checker definitions.
Compile these files in order, writing each `.olean` next to its source.

1. [DeletionAndHermiteAudit.lean](../DeletionAndHermiteAudit.lean)
2. [UniformGeometryAudit.lean](UniformGeometryAudit.lean)
3. [UniformJoinAudit.lean](../UniformJoinAudit.lean)
4. [UniformMomentsAudit.lean](../UniformMomentsAudit.lean)
5. [H4End.lean](H4End.lean)
6. [H4Checked.lean](H4Checked.lean)

The [final Lean 4.33.1 audit](H4Checked.log) records kernel acceptance of
`OMA.solution` using only the three standard axioms.

The [single-file project source](../proofs/arxiv-2212.04444.R1.H1.R2.H2.R1.H4.lean)
passes the [project's static gate](ProjectLint.json). The kernel verification
uses the modular files above. The prerequisite reduction is tracked in
[PR #255912](https://github.com/lefttosolve2/open-math-agents/pull/255912).
