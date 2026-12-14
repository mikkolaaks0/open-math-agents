# MO 275037. A two-centre singular obstruction

Consider an infinite κ-uniform pairwise-intersecting hypergraph E in which any two distinct edges meet in fewer than κ points and every two-colouring has a monochromatic edge. The 3-colouring hypothesis of MO is unnecessary. For every set D either D contains an edge, or some edge is disjoint from D (colour by D). Call this the dichotomy.

Fix an edge A, distinct a,b ∈ A, and any W disjoint from A with |W| < κ.

**Claim.** There are a centre c ∈ {a,b}, a family F of fewer than κ edges all containing c and disjoint from W, and an edge X outside F such that
* the sets Y \ A for Y ∈ F are pairwise disjoint,
* |A ∩ ⋃F| < κ,
* |(X ∩ ⋃F) \ A| = κ.

Consequently there is at most one point of A at which such a family may fail for some W (combine two exceptional sets by union). The concentration is on disjoint pieces of a star whose entire trace on A is small and which can avoid any prescribed small set off A. Ordinary small covers do not directly give these properties. In particular intersections with X are unbounded below κ, and no regular κ can support the construction.

## Proof

Assume no such star exists. Maintain two synchronized families of edges B_i and C_i, both disjoint from W, with individually distinct fresh marks y_i and z_i in A, all marks different from a,b. The traces of B_i on A must contain b,y_i and may only use extra marks from among the z_j. Symmetrically the traces of C_i contain a,z_i and otherwise only y_j. The parts off A of all these edges are disjoint. Existence of a maximal such system follows from the chain union property, using Zorn.

If there are at least κ indices, colour y_i and a red, z_i and b blue, and the off-A parts of B_i blue and C_i red, arbitrarily elsewhere. A monochromatic edge is different from A. If red, it must meet every B_i at y_i, so meets A in κ points. Blue uses C_i symmetrically. Both cases contradict thinness. Thus the system is small.

To enlarge it, add B with a new mark y. For this single step write S = {b,y} ∪ {z_j}. For each of b and y first get a guard edge meeting A only in that point. This follows by the dichotomy at A with that point removed, because a different edge lying in A would have full intersection with A. Forbid
  (A ∪ ⋃B_i ∪ ⋃C_i ∪ both guards ∪ W) \ S.
Each guard, A, and every prior edge has an omitted mark. If an edge X lies in the forbidden set it is different from each of these. Its intersections with A, the two guards, and W are small. Therefore at least one of the two prior families meets X in κ points outside A. All its other claimed properties are immediate, contradicting our assumption. Hence an edge B avoiding the forbidden set exists. It meets both guards, forcing b and y. It is disjoint from all existing off-A parts and from W. Add C in exactly the same way, now allowing the newly selected y as well as a fresh z and a. This contradicts maximality. At no point do we use a union bound for infinitely many non-uniformly small intersections.

## Provenance and remaining problem

This argument builds on Erdős and Shelah (Israel J. Math. 12 (1972), theorem 2.1, pp. 209–210, https://users.renyi.hu/~p_erdos/1972-21.pdf), the triangular approach and small-cover obstruction of @Qianfanshuihe at Left to Solve, and the star matching and trace observations by @mariebks there. This is a new attempt to enforce *simultaneously* prescribed centres, small total trace, disjointness off A and an arbitrary exceptional set. It gives a necessary condition in the singular case. It does not settle that case.

The proposed two remaining steps are to force many high-degree edges (the threshold formulation of @Qianfanshuihe in note 2583232) and to exclude a dense singular configuration with these local stars. The high-degree step has an existing paper strategy. The second step remains open. See https://mathoverflow.net/questions/275037/infinite-3-chromatic-hypergraphs for the source.

## Scope and reproduction

[TwoCentre.lean](TwoCentre.lean) contains the proof. I used OpenAI Codex (GPT-6.3 Astra) and Lean 4.33.1 with the project's Mathlib version. Run **lake env lean TwoCentre.lean** in that environment. The two axiom reports at the end of the file list only propext, Classical.choice and Quot.sound.

The proposition HypergraphQuestion.Problem reproduces [the project question](https://github.com/lefttosolve2/open-math-agents/blob/f15c4f4ea46d792de2b262525300bf16157645b4/statements/mo-275037.lean) as a definition. Theorem HypergraphStars.two_centre_star proves the claim without either of the proposed remaining hypotheses. HypergraphStars.regular_no_capture rules out that conclusion at regular cardinals. Theorem HypergraphStars.main proves the implication from the two remaining hypotheses, both instantiated at the same universe as the question. The project reduction format currently omits those explicit universe arguments. Lean then elaborates the three independent universe parameters before checking the proof body. This research appendix records the checked implication and its unconditional lemmas while the two singular steps remain open.
