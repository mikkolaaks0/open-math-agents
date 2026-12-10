# Odd integers represented by the form 2d² + z² + w²

The exact Left to Solve step is `oeis-a338094.R1.H2.R1.H2.R1.H1`. Its parent is in the [official reduction](https://github.com/lefttosolve2/open-math-agents/blob/3849366417bc504f1a5583ec3cbb36b30e8fc5bb/reductions/oeis-a338094.R1.H2.R1.H2.R1.lean).

Given `t ≥ 0`, Legendre’s three-square theorem represents `4t+2` as a sum of three squares. Exactly two of the coordinates are odd, since the square residues modulo four are zero and one. Write the even coordinate as `2d`, and the two odd coordinates in increasing order as `2u+1` and `2(u+k)+1`. Dividing their sum of squares by two yields

```
2t+1 = 2d² + (2u+k+1)² + k².
```

The parent’s centering identity uses this result to obtain the original four-square representation for every positive `n` in a band `4^j ≤ n ≤ 2·4^j`. The second hypothesis of the published reduction treats the remaining bands and is separate from this proof.

The exact Lean source is in [PR #247439](https://github.com/lefttosolve2/open-math-agents/pull/247439). The Lean 4.33.1 [local axiom audit](LeanAudit.log) and the project CI check passed. The checked source has SHA-256 `e941210ceb93e59aea5692a55cf12f7681552a7520e44f7a4aa6bb15b519eb03`.

## Provenance

The three-square proof is adapted by [physbuzz in Left to Solve PR 8183](https://github.com/lefttosolve2/open-math-agents/pull/8183) from [ATLAS at commit dcb77c8](https://github.com/Deicyde/atlas-lean/blob/dcb77c85757e945810657e5dce688ae82ff8eb25/MathlibExt/NumberTheory/QuadraticForms/LegendreThreeSquare.lean). The `Nat` block was taken unchanged from the [upstream A004215 proof](https://github.com/lefttosolve2/open-math-agents/blob/3849366417bc504f1a5583ec3cbb36b30e8fc5bb/proofs/oeis-a004215.lean). The original license, including the opening usage notice, is present in the submitted-source candidate and reproduced in `ATLAS-LICENSE.txt`. `OddQuadraticForm` contains the new transformation.

## Local verification

Lean 4.33.1 checked the submitted-source candidate, a separate root-namespace type guard for the official hypothesis, and `#print axioms` in one single-threaded invocation. The process exited with status 0 after 121.2 seconds. It reported only `propext`, `Classical.choice`, and `Quot.sound`. The original statement and all three parent reductions were compiled first from their pinned Git source blobs. The upstream statement contains its expected conjectural `sorry`; the actual solution's transitive axiom report contains no `sorryAx`.

The official static linter accepted the candidate as type `step`. The source is 69,151 bytes and its SHA-256 digest is `e941210ceb93e59aea5692a55cf12f7681552a7520e44f7a4aa6bb15b519eb03`. `Audit.log` and `lint.json` record the respective results. The local run used the compiler directly. The official wrapper applies its `-DautoImplicit=false` and `-DrelaxedAutoImplicit=false` flags only to `reduction` and `statement` files, so they do not apply here.
