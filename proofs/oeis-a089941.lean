import OMAStatements.S_oeis_a089941

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25156385657de2d5e8142a0fcb4236abd67dd814/proofs/oeis-a089941.lean (via LTS Wiki)
/- Apply Pascal twice at the shifted midpoint and sum along the row.
The boundary term B obeys a separate two-step recurrence. -/
open OMA.S_oeis_a089941 Finset

def C (n:ℕ) (j:ℤ) : ℤ := if 0≤j then n.choose j.toNat else 0
lemma P (n:ℕ) (j:ℤ) : C (n+1) j = C n j + C n (j-1) := by
  rcases j with (_|k)|k <;> simp [C,Nat.choose_succ_succ,add_comm,show ∀ k:ℕ, (0:ℤ) ≤ k+1 by omega]
lemma Q (n:ℕ) (j:ℤ) : C (n+2) j = C n j + 2*C n (j-1) + C n (j-1-1) := by
  linear_combination P (n+1) j + P n j + P n (j-1)
lemma CN (n k:ℕ) : C n k = n.choose k := by simp [C]
def U (n k:ℕ) : ℤ := C (n+k) ((n-k:ℤ)/2)
lemma S (n m:ℕ) (h : n < m) : a n = ∑ k ∈ range m,U n k := by
  apply sum_subset_zero_on_sdiff (range_mono h) <;> simp [U,C] <;> intro k _ <;> try omega
  rw [show ((n:ℤ)-k)/2 = ((n-k)/2:ℕ) by omega,if_pos (by omega),Int.toNat_natCast]
lemma V (n k:ℕ) : U (n+3) (k+1) = U (n+2) k + 2*U (n+1) (k+1) + U n (k+1+1) := by
  unfold U
  convert Q (n+2+k) (((n:ℤ)+2-k)/2) using 1 <;> repeat' first | omega | congr 1
def B (n:ℕ) : ℤ := n.choose ((n+3)/2)
lemma R (n:ℕ) : a (n+3) = a (n+2)+2*a (n+1)+a n+B n := by
  rw [S (n+3) (n+4+1) (by omega),S (n+2) (n+4) (by omega),S (n+1) (n+4+1) (by omega),S n (n+4+1+1) (by omega)]
  simp only [sum_range_succ' _ (n+4),sum_range_succ' _ (n+4+1),V,sum_add_distrib,← mul_sum]
  have := Nat.choose_symm_of_eq_add (show n = (n+1)/2 + n/2 by omega)
  simp [U,B,show (n+3)/2 = (n+1)/2+1 by omega]
  rw [show ((n:ℤ)+3)/2 = ((n+1)/2:ℕ)+1 by omega,show ((n:ℤ)+1)/2 = ((n+1)/2:ℕ) by omega,show ((n:ℤ)-1)/2 = ((n+1)/2:ℕ)-1 by omega,show (n:ℤ)/2 = (n/2:ℕ) by omega,Q,add_sub_cancel_right,P n,add_sub_cancel_right]
  simp only [← Nat.cast_succ,CN,this]
  ring
lemma BR (n:ℕ) : (n+5:ℤ)*n*B (n+2) = 2*(n+2)*B (n+1)+4*(n+2)*(n+1)*B n := by
  obtain ⟨r,rfl|rfl⟩ := n.even_or_odd' <;>
  have h1 := Nat.add_one_mul_choose_eq (2*r) (r+1) <;>
  have h2 := Nat.add_one_mul_choose_eq (2*r+1) (r+1) <;>
  have h3 := Nat.choose_succ_succ' (2*r+1) (r+1) <;>
  have g1 := Nat.add_one_mul_choose_eq (2*r+2) (r+2) <;>
  simp only [B,Nat.add_assoc,Nat.reduceAdd,Nat.mul_add_div two_pos,Nat.reduceDiv] at * <;>
  zify at * <;> ring_nf at *
  · linear_combination 2*(2*(r:ℤ)+5)*((2*r+2)*h3 + h2) - 4*(2*r+2)*h1
  · linear_combination -2*(2*(r:ℤ)+1)*g1 + 4*(2*r+3)*(h2 + (2*r+2)*h3)
theorem OMA.solution : type_of% @OMA.S_oeis_a089941.main := by
  intro n h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
  have h0 := R m
  have h1 := R (m+1)
  have h2 := R (m+2)
  have hb := BR m
  push_cast [Nat.add_assoc] at *
  linear_combination ((m:ℤ)+11)*(((m+5)*m)*h2-2*(m+2)*h1-4*(m+2)*(m+1)*h0+hb)
