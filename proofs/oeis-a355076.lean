import OMAStatements.S_oeis_a355076

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25156385657de2d5e8142a0fcb4236abd67dd814/proofs/oeis-a355076.lean (via LTS Wiki)

open OMA.S_oeis_a355076 Finset

theorem fe (m : ℕ) : fusc (2 * m) = fusc m := by
  rcases m with _ | m
  · simp
  · rw [mul_add_one, fusc]; simp

theorem fo (m : ℕ) : fusc (2 * m + 1) = fusc m + fusc (m + 1) := by
  rcases m with _ | m
  · simp [fusc]
  · rw [mul_add_one, add_right_comm, fusc]; grind

theorem fp : ∀ n, 0 < fusc (n + 1)
  | 0 => by simp [fusc]
  | n + 1 => by have := fp (n / 2); rw [fusc]; grind

theorem fw (m : ℕ) : fusc (2 ^ m) = 1 := by
  induction m <;> simp_all [pow_succ', fe, fusc]

def S (m : ℕ) (f : ℕ → ℕ → ℚ) := ∑ i ∈ range (2 ^ m), f (fusc i) (fusc (i+1))

theorem splitRow (m : ℕ) (f : ℕ → ℕ → ℚ) :
    S (m+1) f = S m (fun a b => f a (a+b) + f (a+b) b) := by
  unfold S
  rw [pow_succ']
  generalize 2 ^ m = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add_one, sum_range_succ, sum_range_succ, sum_range_succ, ih, fe, fo,
      show 2*n+1+1 = 2*(n+1) from rfl, fe, add_assoc]

-- The swapped pairs have the same distribution after exchanging the two endpoints.
theorem mirror (m : ℕ) (f : ℕ → ℕ → ℚ) :
    S m f + f 1 0 = S m (fun a b => f b a) + f 0 1 := by
  induction m generalizing f with
  | zero => simp [S, fusc, add_comm]
  | succ m ih =>
    have h := ih (fun a b => f a (a+b) + f (a+b) b)
    rw [splitRow, splitRow]
    simp only [zero_add, add_comm, add_assoc] at h ⊢
    linarith

def r (a b : ℕ) : ℚ := a / b

theorem rp (m : ℕ) : 2 * S m r = 3 * (2 : ℚ) ^ m - 3 - m := by
  induction m with
  | zero => norm_num [S, r, fusc]
  | succ m ih =>
    let q (a b : ℕ) := r a (a+b)
    have h := mirror m q
    have eq : S (m+1) r = S m q + S m r + 2 ^ m := by
      rw [splitRow]
      unfold S
      rw [← sum_add_distrib, show (2:ℚ)^m = ∑ _ ∈ range (2^m), (1:ℚ) by simp, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have := fp i
      simp [q, r, add_div, ne_of_gt this, add_assoc]
    have tot : S m q + S m (fun a b => q b a) = 2 ^ m := by
      unfold S
      rw [← sum_add_distrib, show (2:ℚ)^m = ∑ _ ∈ range (2^m), (1:ℚ) by simp]
      apply sum_congr rfl
      intro i _
      have := fp i
      simp only [q, r, Nat.cast_add]
      rw [add_comm (fusc (i+1) : ℚ), ← add_div, div_self (by positivity)]
    norm_num [q, r] at h
    simp only [q, r, Nat.cast_add] at eq tot
    rw [pow_succ, Nat.cast_succ]
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a355076.main := by
  intro k
  have h := rp (2 * k + 1)
  unfold S at h
  have e : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ', pow_mul]; rfl
  obtain ⟨N, hN⟩ : ∃ N, 2 * 4 ^ k = N + 2 := ⟨2 * 4 ^ k - 2, by have := Nat.one_le_pow k 4 (by simp); omega⟩
  let t (i : ℕ) := r (fusc i) (fusc (i + 1))
  have hc : ∑ i ∈ range (N + 2), t i = ((3 * 4 ^ k - k - 2 : ℤ) : ℚ) := by
    have : (2 : ℚ) ^ (2 * k + 1) = 2 * 4 ^ k := mod_cast e
    rw [e, hN, this] at h
    push_cast at h ⊢
    linarith
  have hs := sum_range_succ t (N + 1)
  rw [hc] at hs
  simp only [t, r, ← hN, ← e, fw, Nat.cast_one, div_one] at hs
  rw [hN]
  constructor
  · show (∑ i ∈ range (N + 2), t i).den = 1
    rw [hc]; rfl
  · show (∑ i ∈ range (N + 1), t i).den = 1
    unfold t r
    rw [eq_sub_of_add_eq hs.symm]
    norm_cast
