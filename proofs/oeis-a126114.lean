import OMAStatements.S_oeis_a126114

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a126114.lean (via LTS Wiki)

open OMA.S_oeis_a126114

open Function

lemma dropRoot {n q r y : ℕ} (hr : 0 < r) (hb : r ≤ q + q)
    (hn : n = q ^ 2 + r := by nlinarith) (hy : n = y + q := by nlinarith) : f n = y := by
  subst n
  have e := Nat.sqrt_add_eq' q hb
  rw [f, if_neg ?_, e]
  · omega
  · rintro ⟨w, hw⟩
    rw [hw, Nat.sqrt_eq] at e
    subst w
    rw [Nat.pow_two] at hw
    omega

lemma stabilize {n k j : ℕ} (h : f^[k] n = j ^ 2) :
    ∃ b, ∀ i ≥ b, f^[i] n = j ^ 2 := by
  refine ⟨k, fun i hi => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm, iterate_add_apply, h]
  apply iterate_fixed
  rw [f, if_pos (show IsSquare (j^2) from ⟨j, sq j⟩)]

-- Two steps descend from row j+d+1 to row j+d with the same offset j.
theorem row (j q : ℕ) (hj : 0 < j) (h : j ≤ q) : f^[2 * (q - j) + 1] (q ^ 2 + j) = j ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => exact dropRoot (q := j) hj (by omega)
  | succ d ih =>
    let q := j + d
    have first : f ((q + 1) ^ 2 + j) = q ^ 2 + q + j :=
      dropRoot (q := q + 1) hj (by omega)
    have second : f (q ^ 2 + q + j) = q ^ 2 + j :=
      dropRoot (q := q) (r := q + j) (by omega) (by dsimp [q]; omega)
    change f^[2 * d + 1] (f (f ((q + 1) ^ 2 + j))) = j ^ 2
    rw [first, second]
    exact ih

theorem OMA.solution : type_of% @OMA.S_oeis_a126114.main := by
  intro n k _ hlo hhi
  have ht (v : ℕ) : 2 * t v = v * (v + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self v)
  simp only [ht] at hlo hhi ⊢
  generalize hx : n - k * (k + 1) = x
  have base : n = k * (k + 1) + x := by omega
  -- At the boundary the starting value is already square.
  by_cases hs : x = k + 1
  · rw [hs, if_pos le_rfl]
    exact stabilize (k := 0) (by simp; nlinarith)
  by_cases h : x ≤ k + 1
  · have he : f n = k ^ 2 + x :=
      dropRoot (q := k) (r := k + x) (by omega) (by omega)
    rw [if_pos h]
    apply stabilize (k := 2 * (k - x) + 1 + 1)
    rw [iterate_succ_apply, he]
    exact row x k (by omega) (by omega)
  · have hy : x = k + 1 + (x-k-1) := by omega
    rw [if_neg h, show n = (k+1)^2 + (x-k-1) by nlinarith]
    exact stabilize (row _ (k+1) (by omega) (by nlinarith))
