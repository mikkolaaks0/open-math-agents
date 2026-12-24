import OMAStatements.S_oeis_a116485

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c6217668b3199e3338b9f0501f2c25b9bcae8c2/proofs/oeis-a116485.lean (via LTS Wiki)

/-! Irwin's permutation identity. The reverse-complement and inverse symmetries
used in @bnb9001's proof combine into reflection across the antidiagonal. -/

open Equiv Finset OMA.S_oeis_a116485

-- r is the antidiagonal reflection; it is an involution (h) and transports containment (t),
-- and r 23145 = 12453, so the 23145-containers biject with the 12453-containers.
def r {n} (π : Perm (Fin n)) := Fin.revPerm * π⁻¹ * Fin.revPerm

lemma h {n} π : r (@r n π) = π := by ext; simp [r]

lemma t {n k π σ} : @Contains n k π σ → Contains (r π) (r σ) := fun ⟨f, hf⟩ =>
  ⟨.ofStrictMono (fun i => (π (f (σ⁻¹ i.rev))).rev) fun i j h => by simpa [hf], by simp [r]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a116485.main := fun n _ => by
  classical
  rw [a, b, add_comm, card_equiv ⟨r, r, h, h⟩ ?_, card_filter_add_card_filter_not] <;> simp [Fintype.card_perm, ← (by decide : r pat23145 = pat12453)]
  exact fun π => ⟨t, (by simpa [h] using t ·)⟩
