import OMAStatements.S_oeis_a261951

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a261951.lean#L4-L20 (via LTS Wiki)
-- The increment after two generations repeats every eight generations.
open OMA.S_oeis_a261951 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a261951.main := by
  have h (n : ℕ) : (a (n + 11) : ℤ) = a (n + 9) + a (n + 3) - a (n + 1) := by
    simp only [a, inc, show (n + 11) % 8 = (n + 3) % 8 by omega,
      show (n + 11) % 2 = (n + 3) % 2 by omega]
    omega
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h k
  · rw [show ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1) : ℤ⟦X⟧) =
      X ^ 10 - X ^ 8 - X ^ 2 + 1 by ring]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
      simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
        ← map_ofNat (C : ℤ →+* _), -eq_intCast] <;>
      first | linarith [h n] | simp [a, inc]
