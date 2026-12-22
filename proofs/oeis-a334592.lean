import OMAStatements.S_oeis_a334592

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a334592.lean (via LTS Wiki)
open OMA.S_oeis_a334592
open Nat hiding bits
lemma f b (l : List Bool) : (differencesFrom b l).length = l.length ∧ (true ∈ differencesFrom b l ∨ ∀ c ∈ l,c = b) := by
  induction l generalizing b with
  | nil => simp [differencesFrom]
  | cons c l ih =>
    obtain ⟨hl, g | g⟩ := ih c <;> cases b <;> cases c <;> simp_all [differencesFrom]
lemma K : ∀ n (r : List Bool),r.length = n → true ∈ r → n ≤ ones n r
  | 0,_,_,_ => le_rfl
  | n + 1,b :: l,h,m => by
    have := List.count_pos_iff.2 m
    obtain ⟨hl, g | g⟩ := f b l
    · have := K n _ (by simpa [hl] using h) g
      simp only [ones,nextRow];omega
    · have : (b :: l).count true = n + 1 := by
        rw [← h,List.count_eq_length];cases b <;> simp_all
      simp only [ones] at *;omega
lemma d b e : differencesFrom b (.replicate e b) = .replicate e false := by
  induction e <;> simp_all [List.replicate,differencesFrom]
lemma P e : score (2 ^ e) = cells e := by
  have : ones (e + 1) (true :: .replicate e false) = e + 1 := by
    induction e with
    | zero => rfl
    | succ e ih =>
      rw [ones];simp [nextRow,List.replicate,differencesFrom,d,ih,List.count_replicate];omega
  have : bits (2 ^ e) = true :: .replicate e false := by
    have := digits_base_pow_mul (b := 2) (k := e) (m := 1) (by decide) (by decide)
    simp_all [bits,List.reverse_replicate]
  simp_all [score,cells]
lemma S {n} (h : 0 < n) : score n ≤ cells (log 2 n) := by
  have := K _ (bits n) rfl (by
    simp [bits];exact ⟨_,List.getLast_mem (digits_ne_nil_iff_ne_zero.2 h.ne'),getLast_digit_ne_zero 2 h.ne'⟩)
  have g : (bits n).length = log 2 n + 1 := by simp [bits,length_digits 2 n (by decide) h.ne']
  unfold score;rw [g] at this ⊢;simp only [cells];omega

theorem OMA.solution : type_of% @OMA.S_oeis_a334592.main := by
  have M := strictMono_nat_of_lt_succ fun k => show cells k < cells k + (k + 1) by omega
  refine fun n => ⟨fun ⟨h,r⟩ => ⟨_, ((pow_log_le_self 2 h.ne').eq_or_lt.resolve_right fun g => ?_).symm⟩,?_⟩
  · have := r _ (by positivity) g;rw [P] at this;have := S h;omega
  · rintro ⟨e,rfl⟩
    refine ⟨by positivity,fun m h g => ?_⟩
    rw [P];exact (S h).trans_lt (M (log_lt_of_lt_pow h.ne' g))
