import OMAStatements.S_oeis_a147801

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a147801.lean (via LTS Wiki)

open OMA.S_oeis_a147801

theorem OMA.solution : type_of% @OMA.S_oeis_a147801.main := by
  intro n hn
  have h : (splits n).Nonempty := ⟨1, by decide, by grind, by decide⟩
  obtain ⟨i,hi,e⟩ := Nat.sInf_mem (h.image (kernelValue n))
  have m := Nat.sInf_mem (s := {m ∈ splits n | ∀ j ∈ splits n,
    kernelValue n m ≤ kernelValue n j})
    ⟨i,hi,fun j hj => e.le.trans (Nat.sInf_le ⟨j,hj,rfl⟩)⟩
  exact le_antisymm ((m.2 i hi).trans e.le) (Nat.sInf_le ⟨_,m.1,rfl⟩)
