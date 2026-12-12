# A rescaling counterexample to the universal chart condition on the four-sphere

The [reduction](https://github.com/lefttosolve2/open-math-agents/blob/45b51027397187f641199fa8c3cac02cb0a24dd0/reductions/mo-179898.R1.lean#L26-L30) asks in H2 that both transitions of **every** pair of charts arise as locally uniform limits of symplectomorphisms. That hypothesis is false. The [original question by Chris Gerig](https://mathoverflow.net/questions/179898) asks whether **some** atlas exists. The counterexample leaves that question open.

Let $e$ be the stereographic chart with target $\mathbb R^4$. Compose it with $x\mapsto x/4$ to obtain a second chart $f$. Then $f\circ e^{-1}$ sends the closed ball of radius two into the closed ball of radius one half.

If the transition were a symplectic limit in the sense of the [catalogue](https://github.com/lefttosolve2/open-math-agents/blob/45b51027397187f641199fa8c3cac02cb0a24dd0/statements/mo-179898.lean), an approximant would be uniformly within $1/2$ of that transition on the compact radius-two ball. Its image would be contained in the unit ball. But for a symplectic derivative $D$, the four-dimensional determinant identity for the standard alternating form gives $\det D=1$. The change-of-variables theorem therefore forces the image to have sixteen times the volume of the unit ball, a contradiction.

## Reproduction

[The standalone file](StereographicRescaling.lean) contains the original definitions, both reduction hypotheses, the determinant calculation, change of variables, the uniform approximation argument and an axiom check. Run `lake env lean StereographicRescaling.lean` in the pinned Mathlib environment. Lean 4.33.1 checked the file using selective Mathlib imports. The axiom report was

```text
'OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[The corresponding project-format file](proofs/mo-179898.R1.H2.lean) uses the merged reduction as its only import. The proof body is identical. The project currently directs false-step results to review reports.

The formal definitions were supplied by @Ho2ru and the reduction by @EN1AK. The counterexample concerns only the universal quantifier in H2.
