import OMAStatements.S_oeis_a195915

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25156385657de2d5e8142a0fcb4236abd67dd814/proofs/oeis-a195915.lean (via LTS Wiki)

/-!
The power-of-two c for A195915. The recurrence and cancellation
argument follow the earlier proofs by @dwilfand-sys and @Ksungwon09.
The triangle was formalized by @senamakel. Source: https://oeis.org/A195915
-/

open OMA.S_oeis_a195915

private lemma a : ∀ n k : ℕ, n ≤ k → entry n k = 0
  | 0, _, _ => rfl
  | n+1, 0, h => by omega
  | n+1, k+1, h => by
    simp [entry, a n k (by omega), a n (k+1) (by omega)]

private lemma c (j n k : ℕ) :
    entry (n+2^j) (k+2^j) = entry n k ^^^ entry n (k+2^j) := by
  induction j generalizing n k with
  | zero => rfl
  | succ j ih =>
    simp only [pow_succ, Nat.mul_two, ← Nat.add_assoc]
    rw [ih, ih, ih, Nat.xor_assoc, Nat.xor_xor_cancel_left]

theorem OMA.solution : type_of% @OMA.S_oeis_a195915.main := by
  intro j n k _ hn
  simpa [add_comm, a n (k+2^j) (by omega)] using c j n k
