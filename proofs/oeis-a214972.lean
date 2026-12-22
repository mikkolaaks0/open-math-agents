import OMAStatements.S_oeis_a214972

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a214972.lean (via LTS Wiki)
-- Credit: @mikkolaaks0

/-!
Earlier solutions: @esracummings31-blip (PR 24410) and @SarelBeets (PR 28866). We keep the survivor
enumeration from the linked proof. The threshold at zero supplies positivity for each step.
Comparing the thresholds on either side of n directly determines whether the value changes.
-/

open OMA.S_oeis_a214972

namespace OMA.Sieve214972

def survivor (i : ℕ) := i + i / 2 + 1

lemma kept_iff (j : ℕ) : kept j ↔ j % 3 ≠ 0 := by
  unfold kept A016777
  exact ⟨fun h hj => h ⟨j / 3 + 1, by omega, by omega⟩, fun h ⟨m, hm, he⟩ => by omega⟩

lemma nth_kept (i : ℕ) : Nat.nth kept i = survivor i := by
  have hm : StrictMono survivor := fun x y h => by unfold survivor; omega
  have k x : kept (survivor x) := by rw [kept_iff]; unfold survivor; omega
  rw [← Nat.nth_comp_of_strictMono hm, Nat.nth_of_forall (p := fun x => kept (survivor x)) fun n _ => k n]
  · intro j h
    rw [kept_iff] at h
    exact ⟨2 * (j / 3) + (j % 3 - 1), by unfold survivor; omega⟩
  · exact fun hf => ((Set.infinite_range_of_injective hm.injective).mono (by rintro _ ⟨x, rfl⟩; exact k x) hf).elim

lemma stage_step (k i : ℕ) :
    stage (k+1) i = stage k i + (stage k i - 1) / 2 + 2 := by
  induction k generalizing i with
  | zero => simp [stage, nth_kept, survivor]; omega
  | succ k ih => exact ih (Nat.nth kept i + 1)

lemma threshold (k n : ℕ) : stage k 0 ≤ n ↔ k + 1 ≤ a n := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp [stage, a]
    | succ n => rw [a]; change 1 ≤ n+1 ↔ 1 ≤ _; omega
  | succ k ih =>
    have hp := ih 0
    rw [a] at hp
    rw [stage_step]
    cases n with
    | zero => rw [a]; omega
    | succ n =>
      rw [a]
      have h := ih (2*n/3)
      omega

end OMA.Sieve214972

open OMA.Sieve214972 in
theorem OMA.solution : type_of% @OMA.S_oeis_a214972.main := by
  intro n hn
  constructor
  · rintro ⟨m, hm, h⟩
    obtain _ | k := m
    · omega
    change stage k 0 = n at h
    have lo := threshold k (n-1)
    have hi := threshold k n
    have nextStage := threshold (k+1) n
    rw [stage_step, h] at nextStage
    cases k with
    | zero => omega
    | succ j =>
      have prev := threshold j (n-1)
      rw [stage_step] at h lo hi
      omega
  · intro h
    have ne : stage (a (n-1)) 0 ≠ n := fun e => h ⟨a (n-1)+1, Nat.succ_pos _, e⟩
    have lo := threshold (a n) (n-1)
    have hi := threshold (a n) n
    have u := threshold (a (n-1)) (n-1)
    have v := threshold (a (n-1)) n
    omega
