import OMAStatements.S_oeis_a255972

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a255972.lean (via LTS Wiki)

open OMA.S_oeis_a255972

theorem OMA.solution : type_of% @OMA.S_oeis_a255972.main := by
  intro h n hn
  have least {k : ℕ} (hk : 0 < k) : 0 < a255972 k ∧ a251604 (a255972 k) = k :=
    Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ a251604 m = k}) (h.surjOn hk)
  have e := least (h.mapsTo hn)
  exact ⟨(least hn).1, (least hn).2, h.injOn e.1 hn e.2⟩
