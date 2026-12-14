import OMAReductions.R_oeis_a230516_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b1bd83fcfcf3fc6d38b3858ffcad5913362623/proofs/oeis-a230516.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/190521
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b1bd83fcfcf3fc6d38b3858ffcad5913362623/proofs/OeisA262824.conjecture_2.R1.H1.lean
-- Adapt the bitset sumset idea to three copies of the same list. Only the
-- first 43 twin-pair indices are needed to cover the full interval.
-- A factorial gcd tests all potential prime divisors up to the square root.

open Nat

private def Q (p : ℕ) : Bool :=
  Nat.blt 1 p && Nat.blt p 207936 && Nat.beq (p.gcd (min 455 (p-1))!) 1

private theorem sound {p : ℕ} (h : Q p) : p.Prime := by
  simp [Q] at h
  by_contra hp
  have v := (coprime_factorial_iff (m := p) (n := min 455 (p-1)) (by omega)).1 h.2
  have w := le_sqrt'.2 (minFac_sq_le_self (by omega) hp)
  have : p.sqrt < 456 := sqrt_lt'.2 h.1.2
  have := sqrt_lt_self h.1.1
  omega

open OMA.S_oeis_a230516

private def xs : List ℕ :=
  [2,3,5,6,8,15,20,21,24,38,41,50,54,59,66,89,101,131,138,141,153,155,
   164,176,188,203,206,209,215,218,231,236,246,288,290,309,314,351,378,
   395,405,453,455]

private def ok (a : ℕ) :=
  Nat.blt 0 a && Q (a^2+a-1) && Q (a^2+a+1)

private def shifts (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: t => (B <<< a) ||| shifts B t

private theorem unpack {i B : ℕ} : ∀ {l : List ℕ},
    (shifts B l).testBit i → ∃ a ∈ l, a ≤ i ∧ B.testBit (i-a)
  | [], h => by simp [shifts] at h
  | a :: t, h => by
    simp only [shifts, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ha | ht
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨b, hb, v⟩ := unpack ht
      exact ⟨b, List.mem_cons_of_mem _ hb, v⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a230516_R1.H1 := by
  intro n h5 hn
  have good : ∀ a ∈ xs, 0 < a ∧ IsTwinPair a := by
    intro a ha
    have h := List.all_eq_true.mp (show xs.all ok by decide +kernel) a ha
    simp only [ok, Bool.and_eq_true, Nat.blt_eq] at h
    exact ⟨h.1.1, sound h.1.2, sound h.2⟩
  have cover : ∀ j ≤ 1000, 5 < j →
      (shifts (shifts (shifts 1 xs) xs) xs).testBit j := by decide +kernel
  obtain ⟨a, ha, la, h⟩ := unpack (cover n hn h5)
  obtain ⟨b, hb, lb, h⟩ := unpack h
  obtain ⟨c, hc, lc, h⟩ := unpack h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  have order (x y z : ℕ) (u : x ∈ xs) (v : y ∈ xs) (w : z ∈ xs) (e : x+y+z = n)
      (xy : x ≤ y) (yz : y ≤ z) :
      ∃ i j k, 0 < i ∧ i ≤ j ∧ j ≤ k ∧ i+j+k = n ∧ IsTwinPair i ∧ IsTwinPair j ∧ IsTwinPair k :=
    ⟨x, y, z, (good x u).1, xy, yz, e, (good x u).2, (good y v).2, (good z w).2⟩
  rcases le_total a b with ab | ba
  · rcases le_total b c with bc | cb
    · exact order a b c ha hb hc (by omega) ab bc
    rcases le_total a c with ac | ca
    · exact order a c b ha hc hb (by omega) ac cb
    · exact order c a b hc ha hb (by omega) ca ab
  · rcases le_total a c with ac | ca
    · exact order b a c hb ha hc (by omega) ba ac
    rcases le_total b c with bc | cb
    · exact order b c a hb hc ha (by omega) bc ca
    · exact order c b a hc hb ha (by omega) cb ba
