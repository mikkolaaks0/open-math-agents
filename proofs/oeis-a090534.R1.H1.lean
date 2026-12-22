import OMAReductions.R_oeis_a090534_R1

-- Step oeis-a090534.R1.H1: count admissible decimal strings.
-- Credit: @mikkolaaks0
namespace PrimeBlocks

private def lead (n : ℕ) : Prop := n = 1 ∨ n = 3 ∨ n = 7

private instance (n : ℕ) : Decidable (lead n) := by unfold lead; infer_instance

/-- Prepending a triple preserves a leading digit in {1,3,7}. Each of the
three possible junctions allows at least fourteen distinct triples. -/
private def choices : ℕ → Finset (ℕ × ℕ × ℕ)
  | 1 =>
    {(1, 1, 1), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 7),
     (1, 7, 1), (1, 7, 3), (1, 9, 7), (3, 1, 1), (3, 1, 3),
     (3, 1, 7), (3, 7, 1), (3, 7, 3), (7, 1, 1)}
  | 3 =>
    {(1, 1, 1), (1, 1, 7), (1, 3, 1), (1, 3, 7), (1, 7, 1),
     (1, 9, 7), (3, 1, 1), (3, 1, 7), (3, 7, 1), (7, 1, 1),
     (7, 1, 7), (7, 3, 1), (7, 3, 7), (7, 9, 7)}
  | _ =>
    {(1, 1, 1), (1, 1, 3), (1, 1, 9), (1, 3, 1), (1, 7, 1),
     (1, 7, 3), (1, 7, 9), (3, 1, 1), (3, 1, 3), (3, 1, 9),
     (3, 7, 1), (3, 7, 3), (3, 7, 9), (7, 1, 1)}

set_option maxHeartbeats 800000 in
private lemma certificate {d : ℕ} (hd : lead d) :
    (choices d).card = 14 ∧ ∀ t ∈ choices d,
      lead t.1 ∧ t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2 < 10 ∧
        Nat.Prime (10 * t.1 + t.2.1) ∧ Nat.Prime (10 * t.2.1 + t.2.2) ∧
        Nat.Prime (10 * t.2.2 + d) := by
  rcases hd with rfl | rfl | rfl <;> decide +kernel

private def Good (n : ℕ) (l : List ℕ) : Prop :=
  l.length = n ∧ lead (l.getD 0 0) ∧ (∀ a ∈ l, a < 10) ∧
  (∃ r, l.reverse = 1 :: 1 :: r) ∧
  ∀ i : ℕ, i + 1 < n → Nat.Prime (10 * l.getD i 0 + l.getD (i+1) 0)

private lemma extend {n : ℕ} {l : List ℕ} (hl : Good n l) {a b c : ℕ}
    (ht : (a,b,c) ∈ choices (l.getD 0 0)) : Good (n+3) (a :: b :: c :: l) := by
  obtain ⟨len, h, bd, ⟨r, hr⟩, edges⟩ := hl
  obtain ⟨ha, la, lb, lc, ab, bc, cd⟩ := (certificate h).2 _ ht
  refine ⟨by simp [len], ha, ?_, ⟨r ++ [c,b,a], ?_⟩, ?_⟩
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact la
    · exact lb
    · exact lc
    · exact bd x hx
  · simp [hr]
  · rintro (_|_|_|i) hi
    · exact ab
    · exact bc
    · exact cd
    · exact edges i (by omega)

private def prependBlock (x : Σ _ : List ℕ, ℕ × ℕ × ℕ) :=
  x.2.1 :: x.2.2.1 :: x.2.2.2 :: x.1

private lemma unique : Function.Injective prependBlock := by
  rintro ⟨l,a,b,c⟩ ⟨r,e,f,g⟩ h
  simp only [prependBlock, List.cons.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

private lemma words (k : ℕ) : ∃ S : Finset (List ℕ),
    S.card = 14^k ∧ ∀ l ∈ S, Good (3*(k+1)) l := by
  induction k with
  | zero =>
    refine ⟨{[1,1,1]}, by simp, ?_⟩
    intro l hl
    obtain rfl := Finset.mem_singleton.mp hl
    refine ⟨rfl, Or.inl rfl, by simp, ⟨[1], rfl⟩, ?_⟩
    intro i hi
    have : i < 2 := by omega
    interval_cases i <;> decide
  | succ k ih =>
    obtain ⟨S, size, good⟩ := ih
    refine ⟨(S.sigma fun l => choices (l.getD 0 0)).image prependBlock, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ unique, Finset.card_sigma]
      calc
        _ = ∑ _l ∈ S, (14 : ℕ) :=
          Finset.sum_congr rfl fun l hl => (certificate (good l hl).2.1).1
        _ = _ := by simp [size, pow_succ]
    · intro l hl
      obtain ⟨⟨r,a,b,c⟩, hx, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨hr, ht⟩ := Finset.mem_sigma.mp hx
      rw [Nat.mul_succ 3 (k+1)]
      exact extend (good r hr) ht

private def num (l : List ℕ) := Nat.ofDigits 10 l.reverse

private lemma recover {n : ℕ} {l : List ℕ} (h : Good n l) :
    (Nat.digits 10 (num l)).reverse = l := by
  have b : ∀ x ∈ l.reverse, x < 10 := fun x hx => h.2.2.1 x (List.mem_reverse.mp hx)
  have last : ∀ e : l.reverse ≠ [], l.reverse.getLast e ≠ 0 := by
    intro e
    rcases l with _ | ⟨a,l⟩
    · simp at e
    have ha : lead a := h.2.1
    rw [List.getLast_reverse]
    change a ≠ 0
    unfold lead at ha
    omega
  rw [num, Nat.digits_ofDigits 10 (by decide) _ b last, List.reverse_reverse]

private lemma enough (k : ℕ) (hk : 50 ≤ k) :
    (k+1)^2 * (10^(k+1) * (12*(k+1))) < 14^k := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    have h : 10*(k+2)^3 ≤ 14*(k+1)^3 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      nlinarith [Nat.zero_le (j^3)]
    rw [pow_succ 14 k, pow_succ 10 (k+1)]
    nlinarith only [Nat.mul_le_mul_right (12 * 10^(k+1)) h, ih]

theorem build : OMA.R_oeis_a090534_R1.H1 := by
  refine ⟨51, ?_⟩
  rintro (_|k) hk
  · omega
  obtain ⟨S, size, good⟩ := words k
  refine ⟨S.image num, ?_, ?_⟩
  · intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
    have h := good l hl
    rw [recover h]
    refine ⟨?_, ?_, h.1, h.2.2.2.2⟩
    · have b : ∀ x ∈ l.reverse, x < 10 := fun x hx => h.2.2.1 x (List.mem_reverse.mp hx)
      simpa only [num, List.length_reverse, h.1] using
        Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) b
    · obtain ⟨r,hr⟩ := h.2.2.2.1
      rw [num, hr, Nat.ofDigits_cons, Nat.ofDigits_cons]
      omega
  · have inj : Set.InjOn num S := by
      intro l hl r hr e
      exact (recover (good l hl)).symm.trans
        ((congrArg (fun x => (Nat.digits 10 x).reverse) e).trans (recover (good r hr)))
    rw [Finset.card_image_iff.mpr inj, size]
    exact enough k (by omega)

end PrimeBlocks

theorem OMA.solution : OMA.R_oeis_a090534_R1.H1 := PrimeBlocks.build
