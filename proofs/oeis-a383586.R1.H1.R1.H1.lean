import OMAReductions.R_oeis_a383586_R1_H1_R1

-- Credit: @mikkolaaks0
-- Credit: @Interne52105110 (move checker and sorting for total 39)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f85c8b6cac57238f56ba6817aceaffa91e0d5897/proofs/oeis-a383586.R1.H1.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea5f64fa08fee55fdb19ccd65c2233c7931f5453/reductions/oeis-a383586.R1.lean (permutation and smaller lower bounds by @survexman)

-- Exact diameter at total 39, the finite case in the A383586 comment.
-- Jäger and Lehtilä, arXiv:2504.03039, Table 2, give numerical evidence.
-- Independent certificates below verify all 441 sorted positive states.
-- For each (w,x), 12-bit block j corresponds to y = x+j, with the
-- last component forced by the sum. The two indices of move t have code
-- 4*i+j in digit t of the base-16 integer. No external oracle is used.


open OMA.S_oeis_a383586 OMA.R_oeis_a383586_R1

private def zeroFlag (a : State) : Bool := decide (∃ i : Fin 4, a i = 0)

private theorem zero_sound (a : State) (h : zeroFlag a = true) : hasZero a := by
  change ∃ i : Fin 4, a i = 0
  exact of_decide_eq_true h

private def next (a : State) (i j : Fin 4) : State :=
  Function.update (Function.update a i (2 * a i)) j (a j - a i)

private def readI (code : ℕ) : Fin 4 := ⟨code / 4 % 4, Nat.mod_lt _ (by decide)⟩

private def readJ (code : ℕ) : Fin 4 := ⟨code % 4, Nat.mod_lt _ (by decide)⟩

/-- Check an encoded sequence of moves, starting with the low nibble. -/
private def run : ℕ → ℕ → State → Bool
  | 0, _, a => zeroFlag a
  | k + 1, code, a =>
    if zeroFlag a = true then true
    else
      let i := readI code
      let j := readJ code
      if i ≠ j ∧ a i ≤ a j then run k (code / 16) (next a i j) else false

private theorem run_sound (k code : ℕ) (a : State) (h : run k code a = true) :
    canEmptyWithin k a := by
  induction k generalizing code a with
  | zero => exact zero_sound a h
  | succ k ih =>
    by_cases hz : zeroFlag a = true
    · exact Or.inl (zero_sound a hz)
    · let i := readI code
      let j := readJ code
      change (if zeroFlag a = true then true else
        if i ≠ j ∧ a i ≤ a j then run k (code / 16) (next a i j) else false) = true at h
      by_cases hl : i ≠ j ∧ a i ≤ a j
      · rw [if_neg hz, if_pos hl] at h
        exact Or.inr ⟨next a i j, ⟨i, j, hl.1, hl.2, rfl⟩, ih _ _ h⟩
      · rw [if_neg hz, if_neg hl] at h
        cases h

private theorem diameterOfSorted (S k : ℕ)
    (h : ∀ w x y : ℕ, 0 < w → w ≤ x → x ≤ y → w + x + y + y ≤ S →
      canEmptyWithin k ![w, x, y, S - w - x - y]) :
    diameterAtMost S k := by
  intro a ha
  let c := a ∘ Tuple.sort a
  have hm : Monotone c := Tuple.monotone_sort a
  have ht : total c = S := (Equiv.sum_comp (Tuple.sort a) a).trans ha
  rw [total_eq] at ht
  have h01 := hm (show (0 : Fin 4) ≤ 1 by decide)
  have h12 := hm (show (1 : Fin 4) ≤ 2 by decide)
  have h23 := hm (show (2 : Fin 4) ≤ 3 by decide)
  have hc : canEmptyWithin k c := by
    by_cases h0 : c 0 = 0
    · cases k with
      | zero => exact ⟨0, h0⟩
      | succ k => exact Or.inl ⟨0, h0⟩
    · have h3 : c 3 = S - c 0 - c 1 - c 2 := by omega
      have he : c = ![c 0, c 1, c 2, S - c 0 - c 1 - c 2] := by
        rw [← h3]
        ext i
        fin_cases i <;> rfl
      have hsorted := h (c 0) (c 1) (c 2) (by omega) h01 h12 (by omega)
      rwa [← he] at hsorted
  have result := perm_ce k c (Tuple.sort a)⁻¹ hc
  simpa [c, Function.comp_assoc] using result


-- Pack each row as a natural number in base 4096, least block first.
-- Each block holds three moves. The two bounded indices run through
-- x = w+i and y = x+j exactly when w ≤ x ≤ y ≤ 39-w-x-y.
private def valid (w : ℕ) (rows : Array ℕ) : Prop :=
  ∀ i : Fin ((39-w)/3+1-w), ∀ j : Fin ((39-w-3*(w+i.val))/2+1),
    run 3 ((rows.getD i.val 0 / 4096^j.val) % 4096)
      ![w, w+i.val, w+i.val+j.val, 39-w-(w+i.val)-(w+i.val+j.val)] = true

private instance decValid (w : ℕ) (rows : Array ℕ) : Decidable (valid w rows) := by
  unfold valid
  infer_instance

private theorem covers (w : ℕ) (rows : Array ℕ) (h : valid w rows)
    (x y : ℕ) (hwx : w ≤ x) (hxy : x ≤ y) (hs : w+x+y+y ≤ 39) :
    canEmptyWithin 3 ![w,x,y,39-w-x-y] := by
  let i : Fin ((39-w)/3+1-w) := ⟨x-w, by omega⟩
  have hi : w+i.val = x := Nat.add_sub_of_le hwx
  let j : Fin ((39-w-3*(w+i.val))/2+1) := ⟨y-x, by rw [hi]; omega⟩
  have a := run_sound _ _ _ (h i j)
  change canEmptyWithin 3 ![w, w+i.val, w+i.val+(y-x), 39-w-(w+i.val)-(w+i.val+(y-x))] at a
  rwa [hi,Nat.add_sub_of_le hxy] at a

private def table1 : Array ℕ := #[
  0x1001001001001001001001001001001001001001001001001001,
  0xb012012012012012012012012012012012012012012012006,
  0x11011011011011011011011011011011011011011006,
  0xbb310b7122122066122122661067122221062006,
  0xb30660b7121121121067121121121062006,
  0xbb310770b70671126711120bb062006,
  0xb30671110b7111077111062006,
  0xb07676366b0b7623062006,
  0xb3761622076062006,
  0xbb31623062006,
  0xb3062006,
  0xb006]
private theorem ok1 : valid 1 table1 := by
  decide +kernel

private def table2 : Array ℕ := #[
  0x1001001001001001001001001001001001001001001001,
  0xb0b3b31222116221662232066231623022062021006,
  0x12012012012012012012012012012012012006,
  0xb0b3b31b332216220676610bb062022006,
  0x11011011011011011011011011006,
  0xb0b3b31221623671062211006,
  0x122076221771062122006,
  0xb0b3221062076006,
  0x121062121006,
  0xb0b3006,
  0x6]
private theorem ok2 : valid 2 table2 := by
  decide +kernel

private def table3 : Array ℕ := #[
  0x1001001001001001001001001001001001001001,
  0xb2320b7b31066642623022067062021241006,
  0x660b30b7231141067022062141021006,
  0xb012012012012012012012012006,
  0x670b32310b7062022077006,
  0xb7710760620b7022006,
  0x11011011011006,
  0xb211313006,
  0x211006,
  0x6]
private theorem ok3 : valid 3 table3 := by
  decide +kernel

private def table4 : Array ℕ := #[
  0x1001001001001001001001001001001001,
  0xb3210b3022b31067062021241331006,
  0x623321022077062323021682006,
  0xb732022062b31661021006,
  0x12012012012012006,
  0xb0220b3321006,
  0x22073006,
  0xb006]
private theorem ok4 : valid 4 table4 := by
  decide +kernel

private def table5 : Array ℕ := #[
  0x1001001001001001001001001001,
  0xb033067062021b316820bb006,
  0x760620b3021b81241006,
  0xbb820330210b7006,
  0x661073021006,
  0xb012006,
  0x6]
private theorem ok5 : valid 5 table5 := by
  decide +kernel

private def table6 : Array ℕ := #[
  0x1001001001001001001001,
  0xb0212410b3286033006,
  0x21073241076006,
  0xb116282006,
  0x31006,
  0x6]
private theorem ok6 : valid 6 table6 := by
  decide +kernel

private def table7 : Array ℕ := #[
  0x1001001001001001,
  0xb341031073006,
  0x341692006,
  0xb006]
private theorem ok7 : valid 7 table7 := by
  decide +kernel

private def table8 : Array ℕ := #[
  0x1001001001,
  0xb617006,
  0x6]
private theorem ok8 : valid 8 table8 := by
  decide +kernel

private def table9 : Array ℕ := #[
  0x1001,
  0x6]
private theorem ok9 : valid 9 table9 := by
  decide +kernel

private theorem diameter39 : diameterAtMost 39 3 := by
  apply diameterOfSorted
  intro w x y hw hwx hxy hs
  have hmax : w ≤ 9 := by omega
  interval_cases w
  · exact covers 1 table1 ok1 x y hwx hxy hs
  · exact covers 2 table2 ok2 x y hwx hxy hs
  · exact covers 3 table3 ok3 x y hwx hxy hs
  · exact covers 4 table4 ok4 x y hwx hxy hs
  · exact covers 5 table5 ok5 x y hwx hxy hs
  · exact covers 6 table6 ok6 x y hwx hxy hs
  · exact covers 7 table7 ok7 x y hwx hxy hs
  · exact covers 8 table8 ok8 x y hwx hxy hs
  · exact covers 9 table9 ok9 x y hwx hxy hs

theorem OMA.solution : OMA.R_oeis_a383586_R1_H1_R1.H1 := by
  refine ⟨diameter39, ?_⟩
  intro e he
  interval_cases e
  · exact not_d0 39 (by decide)
  · exact not_d1 39 (by decide)
  · exact not_d2 39 (by decide)
