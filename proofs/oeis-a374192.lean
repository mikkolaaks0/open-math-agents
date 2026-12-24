import OMAStatements.S_oeis_a374192

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c6217668b3199e3338b9f0501f2c25b9bcae8c2/proofs/oeis-a374192.lean (via LTS Wiki)

open OMA.S_oeis_a374192

theorem OMA.solution : type_of% @OMA.S_oeis_a374192.main := fun n => n.strongRecOn fun n ih hn => by
  have b {n} : ReachesCycle (step n) → ReachesCycle n | ⟨k,h⟩ => ⟨k+1,h⟩
  by_cases n < 4
  · exact ⟨n / 2, by interval_cases n <;> decide⟩
  · repeat' first
    | apply ih <;> omega
    | apply b; unfold step; split_ifs
