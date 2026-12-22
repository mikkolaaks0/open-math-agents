import OMAStatements.S_oeis_a288736

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a288736.lean (via LTS Wiki)

open OMA.S_oeis_a288736

def B : ℕ → List Bool
  | 0 => [false, false]
  | m + 1 => true :: true :: false :: B m

theorem k0 : ∀ m r, step (B m ++ r) = true :: false :: (B m ++ step r)
  | 0, _ => rfl
  | m + 1, r => congrArg (true :: false :: true :: ·) (k0 m r)

/-- Four passes split each block into two and add two letters per old
block at each pass. Keeping all four lengths together needs only one induction. -/
lemma four (L : List ℕ) :
    let a := L.flatMap B
    let b := step a
    let c := step b
    let d := step c
    let r := 2 * L.length
    step d = (L.flatMap fun i => [0, i+2]).flatMap B ∧
    b.length = a.length + r ∧ c.length = b.length + r ∧
    d.length = c.length + r ∧ (step d).length = d.length + r := by
  induction L with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons m L ih =>
    obtain ⟨h,h₁,h₂,h₃,h₄⟩ := ih
    simp only [List.flatMap_cons, k0, step, B,
      List.cons_append, List.nil_append, List.length_append, List.length_cons]
    exact ⟨by rw [h], by omega, by omega, by omega, by omega⟩

lemma D (k) : ∀ i < 4, (w (4 * k + i + 1)).length = (w (4 * k + i)).length + 2 * 2 ^ k := by
  obtain ⟨L, hL, hw⟩ : ∃ L : List ℕ, L.length = 2 ^ k ∧ w (4 * k) = L.flatMap B := by
    induction k with
    | zero => exact ⟨[0], rfl, rfl⟩
    | succ k ih =>
      obtain ⟨L, hL, hw⟩ := ih
      refine ⟨L.flatMap fun m => [0, m + 2], by simp [hL, pow_succ], ?_⟩
      rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by ring]
      simp only [w, hw]
      exact (four L).1
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := four L
  intro i hi
  interval_cases i <;> simp only [w, hw, Nat.add_zero, ← hL] <;> assumption

theorem S : ∀ n, ((w n).length : ℤ) = A288732 n
  | 0 | 1 | 2 | 3 | 4 => by decide
  | n + 5 => by
    show ((w (n + 4 + 1)).length : ℤ) = _
    have := S n; have := S (n + 1); have := S (n + 4)
    have := D (n / 4) (n % 4) (by omega)
    have := D (n / 4 + 1) (n % 4) (by omega)
    rw [show 4 * (n / 4) + n % 4 = n by omega] at *
    rw [show 4 * (n / 4 + 1) + n % 4 = n + 4 by omega, pow_succ] at *
    rw [A288732]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288736.main := S
