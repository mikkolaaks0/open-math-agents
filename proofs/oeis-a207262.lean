import OMAStatements.S_oeis_a207262
import Mathlib

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c6217668b3199e3338b9f0501f2c25b9bcae8c2/proofs/oeis-a207262.lean (via LTS Wiki)

open ArithmeticFunction Nat Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a207262.main := by
  intro t
  dsimp
  rw [show 4*t+2 = 2*(2*t+1) by omega]
  generalize h : 2*t+1 = n
  have hn : ¬2 ∣ n := by omega
  have f : (2*n).divisors.filter (fun d => ¬2 ∣ d) = n.divisors := by
    ext d
    simp only [mem_filter, mem_divisors]
    exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨(prime_two.coprime_iff_not_dvd.2 b).symm.dvd_of_dvd_mul_left a,by omega⟩,
      fun ⟨a,b⟩ => ⟨⟨a.trans (dvd_mul_left ..),by omega⟩,mt (·.trans a) hn⟩⟩
  rw [f, ← sigma_apply, ← sigma_apply,
    isMultiplicative_sigma.map_mul_of_coprime (prime_two.coprime_iff_not_dvd.2 hn),
    sigma_apply (n := 2), prime_two.divisors]
  simp [add_comm]
