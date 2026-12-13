import OMAStatements.S_oeis_a224929

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/oeis-a224929.lean#L5-L19 (via LTS Wiki)
-- Whatever the preceding term, the final two digits of 199 give the composite block 99.
open OMA.S_oeis_a224929

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a224929.main) := by
  intro h
  have hd : Nat.digits 10 199 = [9, 9, 1] := by decide
  obtain ⟨l, hl⟩ := h 199 (by norm_num) (by decide) (by rw [hd]; simp [allowedDigit])
  rcases l with _ | ⟨p, _ | ⟨r, t⟩⟩
  · exact (by decide : (199 : ℕ) ≠ 2) hl
  · exact (by decide : (199 : ℕ) ≠ 3) hl.1
  have hf : follows p 199 := hl.2.1.2
  have hs := hf.2.2.2.right_of_append
  rw [hd] at hs
  norm_num [List.isChain_cons_cons] at hs
