import OMAStatements.S_oeis_a345754

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25156385657de2d5e8142a0fcb4236abd67dd814/proofs/oeis-a345754.lean (via LTS Wiki)
/- Separate the two free diagonal entries. The off-diagonal count is a sum
of kernel sizes over the canonical representatives of ZMod n. -/

open OMA.S_oeis_a345754 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a345754.main := by
  intro n hn
  let P := {p : ZMod n × ZMod n // 2 * p.1 * p.2 = 0}
  let e : {M : Matrix (Fin 2) (Fin 2) (ZMod n) // 2 * M 0 1 * M 1 0 = 0} ≃
      P × (ZMod n × ZMod n) := {
    toFun M := (⟨(M.1 0 1, M.1 1 0), M.2⟩, M.1 0 0, M.1 1 1)
    invFun x := ⟨!![x.2.1, x.1.1.1; x.1.1.2, x.2.2], by simpa using x.1.2⟩
    left_inv M := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    right_inv x := rfl }
  have diag : a n = Fintype.card P * n ^ 2 := by
    have ec := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card] at ec
    rw [sq, ← ec, Fintype.card_subtype, a]
    congr 1
    apply filter_congr
    intro M _
    rw [Matrix.permanent, Matrix.det_fin_two, show (univ : Finset (Equiv.Perm (Fin 2))) =
      {1, Equiv.swap 0 1} by decide, sum_pair (by decide)]
    simp only [Fin.prod_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    constructor <;> intro h <;> linear_combination h
  rw [diag]
  congr 1
  unfold P
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type, A344372]
  have h : ∑ b : ZMod n, Nat.gcd (2 * b.val) n = ∑ i ∈ range n, Nat.gcd (2 * i) n := by
    cases n with
    | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
    | succ n => rw [← Fin.sum_univ_eq_sum_range]; rfl
  have move : ∑ b : ZMod n, Nat.gcd (2 * b.val) n = ∑ i ∈ Icc 1 n, Nat.gcd (2 * i) n := by
    rw [h, range_eq_Ico, sum_eq_sum_Ico_succ_bot (NeZero.pos n),
      ← Ico_insert_right (NeZero.pos n), sum_insert (by simp)]
    simp
  rw [← move]
  apply sum_congr rfl
  intro b _
  have ker := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod n) (2 * b.val)
  rw [Nat.card_zmod] at ker
  rw [← card_filter, Nat.gcd_comm, ← ker, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun c => by simp [nsmul_eq_mul])
