import OMAStatements.S_oeis_a208354

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/oeis-a208354.lean (via LTS Wiki)
-- The original transfer-matrix proof is in PR #42824, with the direct counts
-- and the six state identities simplified in the preceding version.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/42824
-- Independent enumeration and verification:
-- https://github.com/rgoldman73-dev/open-math-agents/blob/8158581875bb1005659847ec429d0d14e4e61b10/research/oeis-a208354.lean
open OMA.S_oeis_a208354

private def evens (l : List ℕ) := (l.filter (fun k => k % 2 == 0)).length

private def e (r k m : ℕ) :=
  ((completions r k).filter (fun l => decide (evens l ≤ m))).length

private def t (r k p : ℕ) :=
  ((completions r k).filter (oneRun p)).length

private lemma e_step (r k m : ℕ) :
    e (r+1) k m = e r (k+1) m +
      (if k % 2 = 0 then if m = 0 then 0 else e r 1 (m-1) else e r 1 m) := by
  have cons (l : List ℕ) : evens (k :: l) = evens l + (if k % 2 = 0 then 1 else 0) := by
    by_cases h : k % 2 = 0 <;> simp [evens, h]
  simp only [e, completions, List.filter_append, List.length_append, List.filter_map,
    List.length_map, Function.comp_def, cons]
  congr 1
  split_ifs with hk hm
  · subst m
    simp
  · congr 2
    funext l
    simp only [decide_eq_decide]
    omega
  · simp

private lemma t_step (r k p : ℕ) :
    t (r+1) k p = t r (k+1) p +
      (if k = 1 then if p = 2 then 0 else t r 1 1
       else t r 1 (if p = 1 then 2 else p)) := by
  simp only [t, completions, List.filter_append, List.length_append, List.filter_map,
    List.length_map, Function.comp_def, oneRun]
  split_ifs with hk hp <;> simp_all

-- Increasing k by two preserves parity. Once k is at least two, increasing
-- it by one also leaves the run-of-ones state unchanged.
private lemma shifts (r k p : ℕ) :
    e r (k+2) p = e r k p ∧ t r (k+3) p = t r (k+2) p := by
  induction r generalizing k with
  | zero =>
    by_cases h : k % 2 = 0 <;> cases p <;>
      simp [e, t, completions, evens, oneRun, List.filter_cons, h, Nat.add_mod_right]
    split <;> rfl
  | succ r ih =>
    constructor
    · rw [e_step, e_step, Nat.add_mod_right, (ih (k+1)).1]
    · rw [t_step, t_step, (ih (k+1)).2]
      simp

private lemma counts (r : ℕ) :
    t r 2 1 = t r 2 2 ∧
    t r 2 2 = e r 1 0 ∧
    t r 1 2 = e r 2 0 ∧
    t r 1 1 = e r 1 0 + e r 2 0 ∧
    t r 1 0 = e r 1 1 ∧
    t r 2 0 + e r 1 0 + e r 2 0 = e r 1 1 + e r 2 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have he (m : ℕ) : e r 3 m = e r 1 m := (shifts r 1 m).1
    have ht (p : ℕ) : t r 3 p = t r 2 p := (shifts r 0 p).2
    simp [e_step, t_step, he, ht]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a208354.main := by
  rintro (_ | r)
  · rfl
  · exact (counts r).2.2.2.2.1.symm
