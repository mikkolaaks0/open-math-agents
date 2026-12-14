import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1_H1_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H2.R1.H1.R3.H1.lean (via LTS Wiki)
-- Count powers of two by divisibility alone. Each new odd prime
-- contributes a factor two on the left but none on the right.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1_H1_R3.H1 := by
  intro c hc _ a S
  dsimp only
  intro ha hP heq
  have odd (p : ℕ) (hp : p ∈ S) : Odd p :=
    (hP p hp).1.odd_of_ne_two fun h => (hP p hp).2 (by
      rw [h]
      exact (dvd_pow_self 2 (by omega : a ≠ 0)).mul_right c)
  have div : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    simpa using Finset.prod_dvd_prod_of_dvd (s := S) (fun _ => 2) (fun p => 1 + p)
      (fun p hp => even_iff_two_dvd.mp (odd p hp).one_add)
  by_contra! h
  have small : 2 ^ (a+1) * 2 ∣ 2 ^ (a+1) * (c * ∏ p ∈ S, p) := by
    rw [← pow_succ, show 2 ^ (a+1) * (c * ∏ p ∈ S, p) =
        2 * (2 ^ a * c) * ∏ p ∈ S, p by ring, ← heq]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow 2 h).trans div) _
  have bad := Nat.dvd_of_mul_dvd_mul_left (by positivity) small
  rcases Nat.prime_two.dvd_mul.mp bad with d | d
  · exact hc.not_two_dvd_nat d
  obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp d
  exact (odd p hp).not_two_dvd_nat hd
