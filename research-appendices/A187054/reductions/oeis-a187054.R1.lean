import OMAStatements.S_oeis_a187054

namespace OMA.R_oeis_a187054_R1

open OMA.S_oeis_a187054

/-- The squarefree integers above the last listed exception. -/
def H1 : Prop := ∀ n : ℕ, 119 < n → Squarefree n →
  ∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ n = a + b + c

/-- Multiples of a prime square with an exceptional positive cofactor. -/
def H2 : Prop := ∀ p e : ℕ, p.Prime →
  e ∈ ([1, 2, 4, 5, 7, 8, 15, 23, 31, 87, 111, 119] : List ℕ) → 119 < p ^ 2 * e →
  ∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ p ^ 2 * e = a + b + c

section

private def exceptions : List ℕ := [1, 2, 4, 5, 7, 8, 15, 23, 31, 87, 111, 119]
private def smallPowerful : Fin 15 → ℕ :=
  ![1, 4, 8, 9, 16, 25, 27, 32, 36, 49, 64, 72, 81, 100, 108]

private theorem small_powerful_iff (m : ℕ) (hm : m ≤ 119) :
    IsPowerful m ↔ ∃ i : Fin 15, smallPowerful i = m := by
  have tab : ∀ x : Fin 120,
      (0 < x.val ∧ ∀ p : Fin 120, p.val.Prime → p.val ∣ x.val → p.val ^ 2 ∣ x.val) ↔
      ∃ i : Fin 15, smallPowerful i = x.val := by decide +kernel
  rw [← tab ⟨m, by omega⟩]
  constructor
  · exact fun h => ⟨h.1, fun p => h.2 p⟩
  · intro ⟨hpos, H⟩
    refine ⟨hpos, fun p hp hd => ?_⟩
    have hle := Nat.le_of_dvd hpos hd
    exact H ⟨p, by omega⟩ hp hd

private theorem small_sum_iff (n : ℕ) (hpos : 0 < n) (hn : n ≤ 119) :
    (∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ n = a + b + c) ↔
      n ∉ exceptions := by
  have tab : ∀ x : Fin 120, 0 < x.val →
      ((∃ i j k : Fin 15, x.val = smallPowerful i + smallPowerful j + smallPowerful k) ↔
      x.val ∉ exceptions) := by decide +kernel
  rw [← tab ⟨n, by omega⟩ hpos]
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,hs⟩
    obtain ⟨i,hi⟩ := (small_powerful_iff a (by omega)).1 ha
    obtain ⟨j,hj⟩ := (small_powerful_iff b (by omega)).1 hb
    obtain ⟨k,hk⟩ := (small_powerful_iff c (by omega)).1 hc
    exact ⟨i,j,k,by simpa only [hi,hj,hk] using hs⟩
  · rintro ⟨i,j,k,hs⟩
    have bound : ∀ t : Fin 15, smallPowerful t ≤ 119 := by decide +kernel
    have h (t : Fin 15) : IsPowerful (smallPowerful t) :=
      (small_powerful_iff _ (bound t)).2 ⟨t,rfl⟩
    exact ⟨_,_,_,h i,h j,h k,hs⟩

private theorem powerful_square_mul (p a : ℕ) (hp : 0 < p) (ha : IsPowerful a) :
    IsPowerful (p ^ 2 * a) := by
  obtain ⟨hpos, h⟩ := ha
  refine ⟨by positivity, fun q hq hd => ?_⟩
  rcases hq.dvd_mul.mp hd with hqp | hqa
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hqp) 2) _
  · exact dvd_mul_of_dvd_right (h q hq hqa) _

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a187054.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsf : Squarefree n
    · exact h1 n hn hsf
    rw [Nat.squarefree_iff_prime_squarefree] at hsf
    push Not at hsf
    obtain ⟨p,hp,hd⟩ := hsf
    rw [← sq] at hd
    obtain ⟨e,he⟩ := hd
    have hepos : 0 < e := by
      by_contra! hz
      have : e = 0 := by omega
      simp [this] at he
      omega
    have he_lt : e < n := by
      rw [he]
      exact lt_mul_of_one_lt_left hepos (by nlinarith [hp.two_le])
    by_cases hsmall : e ≤ 119
    · by_cases hex : e ∈ ([1, 2, 4, 5, 7, 8, 15, 23, 31, 87, 111, 119] : List ℕ)
      · rw [he] at hn ⊢
        exact h2 p e hp hex hn
      · obtain ⟨a,b,c,ha,hb,hc,hs⟩ := (small_sum_iff e hepos hsmall).2 hex
        exact ⟨_,_,_, powerful_square_mul p a hp.pos ha, powerful_square_mul p b hp.pos hb,
          powerful_square_mul p c hp.pos hc, by rw [he,hs]; ring⟩
    · obtain ⟨a,b,c,ha,hb,hc,hs⟩ := ih e he_lt (by omega)
      exact ⟨_,_,_, powerful_square_mul p a hp.pos ha, powerful_square_mul p b hp.pos hb,
        powerful_square_mul p c hp.pos hc, by rw [he,hs]; ring⟩

end OMA.R_oeis_a187054_R1
