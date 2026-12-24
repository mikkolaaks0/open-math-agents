import OMAStatements.S_oeis_a236383
import Mathlib

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a236383.lean (via LTS Wiki)

theorem OMA.solution : type_of% @OMA.S_oeis_a236383.main := by
  rintro n -
  have ⟨c, h, h'⟩ : ∃ c, 121*c+22*n = 10^(2*n+10+1)+1 ∧ n^2 < c := by
    induction' n with n ih
    · exact ⟨826446281, by norm_num⟩
    obtain ⟨c, h, h'⟩ := ih
    refine ⟨100*c+18*n-1, ?_, ?_⟩
    · rw [show 2*(n+1)+10+1 = 2*n+10+1+2 by omega, pow_add]
      omega
    · rw [add_sq]; omega
  refine ⟨2*n+10, 110*c+21*n, 100*c+20*n, _, ?_, by omega, by omega, rfl, ?_⟩
  · rw [pow_succ 10 (2*n+10)] at h
    omega
  · linear_combination (100*c+20*n) * h
