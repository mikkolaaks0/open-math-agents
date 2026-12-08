import OMAReductions.R_oeis_a292569_R1

namespace PandigitalReduction

def SameDigits (a b : ℕ) : Prop := ∀ d : ℕ, d ∈ Nat.digits 10 a ↔ d ∈ Nat.digits 10 b

/-- A positive decimal prefix can be replaced by a positive prefix with at most
ten digits. Its most significant digit is kept at the top to avoid leading zeroes. -/
theorem single_prefix (p : ℕ) :
    ∃ q : ℕ, q < 10 ^ 10 ∧ (q = 0 ↔ p = 0) ∧ SameDigits q p := by
  classical
  by_cases hp : p = 0
  · exact ⟨0, by decide, by simp [hp], by simp [hp, SameDigits]⟩
  let D := (Nat.digits 10 p).toFinset
  let top := (Nat.digits 10 p).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hp)
  have ht : top ≠ 0 := Nat.getLast_digit_ne_zero 10 hp
  have htD : top ∈ D := List.mem_toFinset.mpr (List.getLast_mem _)
  let E := (D.erase top).toList ++ [top]
  have he (x : ℕ) : x ∈ E ↔ x ∈ D := by
    by_cases hx : x = top <;> simp [E, hx, htD]
  have hlt (x : ℕ) (hx : x ∈ D) : x < 10 :=
    Nat.digits_lt_base (by decide : 1 < 10) (List.mem_toFinset.mp hx)
  have hd : Nat.digits 10 (Nat.ofDigits 10 E) = E := by
    apply Nat.digits_ofDigits 10 (by decide)
    · exact fun x hx => hlt x ((he x).mp hx)
    · intro _
      simpa [E] using ht
  have hlen : E.length ≤ 10 := by
    have hsub : D ⊆ Finset.range 10 := fun x hx => Finset.mem_range.mpr (hlt x hx)
    simpa [E, Finset.card_erase_add_one htD] using Finset.card_le_card hsub
  refine ⟨Nat.ofDigits 10 E, ?_, ?_, ?_⟩
  · exact (Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
      (fun x hx => hlt x ((he x).mp hx))).trans_le (Nat.pow_le_pow_right (by decide) hlen)
  · have hn : Nat.ofDigits 10 E ≠ 0 := by
      intro h
      have : top ∈ Nat.digits 10 (Nat.ofDigits 10 E) := by
        rw [hd]
        exact (he top).mpr htD
      simp [h] at this
    simp [hn, hp]
  · intro x
    simpa [hd, D] using he x

theorem attach_digit {q p d : ℕ} (hd : d < 10) (hq : d ≠ 0 ∨ q ≠ 0)
    (hp : d ≠ 0 ∨ p ≠ 0) (hm : SameDigits q p) :
    SameDigits (d + 10*q) (d + 10*p) := by
  intro x
  rw [Nat.digits_add 10 (by decide) d q hd hq, Nat.digits_add 10 (by decide) d p hd hp]
  simp only [List.mem_cons, hm x]

theorem skip_digit {p d : ℕ} (hd : d < 10) (hp : d ≠ 0 ∨ p ≠ 0)
    (hmem : d ∈ Nat.digits 10 p) : SameDigits p (d + 10*p) := by
  intro x
  rw [Nat.digits_add 10 (by decide) d p hd hp, List.mem_cons]
  constructor
  · exact Or.inr
  · rintro (rfl | hx)
    · exact hmem
    · exact hx

theorem prefix_aux (n : ℕ) :
    ∃ q : ℕ, q < 10^12 ∧ (n%10 ≠ 9 → q < 10^11) ∧
      (q = 0 ↔ n = 0) ∧ SameDigits q n ∧ SameDigits (q+1) (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨0, by decide, by decide, Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    let p := n / 10
    let d := n % 10
    have hd : d < 10 := Nat.mod_lt _ (by decide)
    have he : n = d + 10*p := by dsimp [d, p]; omega
    by_cases h9 : d = 9
    · obtain ⟨q,hq,hs,hz,hm,hplus⟩ := ih p (Nat.div_lt_self (by omega) (by decide))
      have en : n = 9 + 10*p := by omega
      have es : n+1 = 0 + 10*(p+1) := by omega
      by_cases hp9 : p % 10 = 9
      · have hp : p ≠ 0 := by intro h; simp [h] at hp9
        have h9m : 9 ∈ Nat.digits 10 p := by
          rw [Nat.digits_eq_cons_digits_div (by decide) hp, hp9]
          simp
        have h0m : 0 ∈ Nat.digits 10 (p+1) := by
          rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : p+1 ≠ 0)]
          simp [show (p+1)%10 = 0 by omega]
        refine ⟨q, hq, ?_, ?_, ?_, ?_⟩
        · change (d ≠ 9 → _)
          simp [h9]
        · simp [hn, hp] at hz ⊢
          exact hz
        · rw [en]
          exact fun x => (hm x).trans (skip_digit (by decide) (Or.inl (by decide)) h9m x)
        · rw [es]
          exact fun x => (hplus x).trans (skip_digit (by decide) (Or.inr (by omega)) h0m x)
      · have hsmall := hs hp9
        refine ⟨9+10*q, by omega, ?_, by omega, ?_, ?_⟩
        · change (d ≠ 9 → _)
          simp [h9]
        · rw [en]
          exact attach_digit (by decide) (Or.inl (by decide)) (Or.inl (by decide)) hm
        · rw [es, show 9+10*q+1 = 0+10*(q+1) by omega]
          exact attach_digit (by decide) (Or.inr (by omega)) (Or.inr (by omega)) hplus
    · obtain ⟨q,hq,hz,hm⟩ := single_prefix p
      have hq0 : d ≠ 0 ∨ q ≠ 0 := by omega
      have hp0 : d ≠ 0 ∨ p ≠ 0 := by omega
      refine ⟨d+10*q, by omega, by omega, by omega, ?_, ?_⟩
      · rw [he]
        exact attach_digit hd hq0 hp0 hm
      · rw [show n+1 = (d+1)+10*p by omega, show d+10*q+1 = (d+1)+10*q by omega]
        exact attach_digit (by omega) (Or.inl (by omega)) (Or.inl (by omega)) hm

theorem prefix_pair : ∀ p : ℕ, ∃ q : ℕ, q < 10^12 ∧ (q = 0 ↔ p = 0) ∧
    (∀ d : ℕ, d ∈ Nat.digits 10 q ↔ d ∈ Nat.digits 10 p) ∧
    (∀ d : ℕ, d ∈ Nat.digits 10 (q+1) ↔ d ∈ Nat.digits 10 (p+1)) := by
  intro p
  obtain ⟨q, hbound, _, hzero, hmask, hsucc⟩ := prefix_aux p
  exact ⟨q, hbound, hzero, hmask, hsucc⟩

end PandigitalReduction

theorem OMA.solution : OMA.R_oeis_a292569_R1.H1 := PandigitalReduction.prefix_pair
