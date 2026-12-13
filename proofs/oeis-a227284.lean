import OMAStatements.S_oeis_a227284

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/655be299b587d44ecfbdf8ff4c8cf5b1a047daac/proofs/oeis-a227284.lean#L9-L37 (via LTS Wiki)
-- Index p would give p(1+d). Thus the first term exceeds every prime q ≤ 7,
-- and a complete set of residues modulo any such q would contain a composite.
theorem OMA.solution : type_of% @OMA.S_oeis_a227284.main := by
  refine ⟨⟨by decide, 199, fun i hi => by interval_cases i <;> norm_num⟩, ?_⟩
  rintro d ⟨hd, p, hp⟩
  have h9 : 9 ≤ p := by
    by_contra! h
    have h0 : p.Prime := by simpa using hp 0 (by decide)
    exact Nat.not_prime_of_mul_eq (mul_one_add p d) h0.ne_one (by omega) (hp p h)
  have key : ∀ q, q.Prime ∧ q < 9 → q ∣ d := fun q ⟨hq, hq'⟩ => by
    have := Fact.mk hq
    by_contra h
    have e : (d : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have : q ∣ p + (-(p : ZMod q) / d).val * d := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ e, add_neg_cancel]
    have := (Nat.prime_dvd_prime_iff_eq hq (hp _ ((ZMod.val_lt _).trans hq'))).1 this
    omega
  have := key 2 (by decide)
  have := key 3 (by decide)
  have := key 5 (by decide)
  have := key 7 (by decide)
  omega
