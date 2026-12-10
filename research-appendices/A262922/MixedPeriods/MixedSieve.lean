import TerminalBound
import OMAReductions.R_oeis_a262922_R2

/-!
A262922. A quantitative restriction on every eventually affine trajectory
with at least one constant phase. The lower bound is uniform in the initial
value, the position of the constant phase and the length of the initial segment.
-/

open A262922 OMA.S_oeis_a262922

namespace A262922Sieve

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2833412018b05ee918168e6fb62de938663c18a3/reductions/oeis-a262922.R2.lean#L905-L1006 (via LTS Wiki)
-- Growth estimates from the merged R2 reduction by @Takagi-Masao, based on R1.
private theorem odd_before {a m : ℕ} (h : a.gcd m = 1) (hm : 2 ∣ m) : ¬ 2 ∣ a := by
  intro ha
  have h2 := Nat.dvd_gcd ha hm
  rw [h] at h2
  omega

private theorem one_step (R u n : ℕ) :
    sequence R u (n+1) ≤ sequence R u n + (n+2) + R := by
  rw [OMA.S_oeis_a262922.sequence]
  split
  · exact le_rfl
  · exact (Nat.div_le_self _ _).trans (by omega)

private theorem contraction {R u n : ℕ} (h : (sequence R u n).gcd (n+2) ≠ 1) :
    2 * sequence R u (n+1) ≤ sequence R u n := by
  rw [OMA.S_oeis_a262922.sequence, if_neg h]
  let g := (sequence R u n).gcd (n+2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have h2 : 2 ≤ g := by dsimp [g] at *; omega
  have hle := Nat.mul_le_mul_right (sequence R u n / g) h2
  exact hle.trans (by simpa only [Nat.mul_comm g] using Nat.div_mul_le_self (sequence R u n) g)

private theorem hit_even {R u n : ℕ} (he : 2 ∣ n) :
    ¬ ((sequence R u n).gcd (n+2) = 1 ∧
       (sequence R u (n+1)).gcd (n+3) = 1 ∧
       (sequence R u (n+2)).gcd (n+4) = 1) := by
  rintro ⟨h0,h1,h2⟩
  have ha := odd_before h0 (by omega)
  have hc := odd_before h2 (by omega)
  have b : sequence R u (n+1) = sequence R u n + (n+2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h0]
  have c : sequence R u (n+2) = sequence R u (n+1) + (n+3) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h1]
  omega

private theorem four_step (R u n : ℕ) :
    2 * sequence R u (n+4) ≤ sequence R u n + 6*(n+R+5) := by
  have b0 := one_step R u n
  have b1 := one_step R u (n+1)
  have b2 := one_step R u (n+2)
  have b3 := one_step R u (n+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at b0 b1 b2 b3
  by_cases h0 : (sequence R u n).gcd (n+2) = 1
  · by_cases h1 : (sequence R u (n+1)).gcd (n+3) = 1
    · by_cases h2 : (sequence R u (n+2)).gcd (n+4) = 1
      · have he : ¬ 2 ∣ n := fun he => hit_even he ⟨h0,h1,h2⟩
        have h3 : (sequence R u (n+3)).gcd (n+5) ≠ 1 :=
          fun h3 => hit_even (n:=n+1) (by omega) ⟨h1,h2,h3⟩
        have hc := contraction (n:=n+3) h3
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
      · have hc := contraction (n:=n+2) h2
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
    · have hc := contraction (n:=n+1) h1
      simp only [Nat.add_assoc, Nat.reduceAdd] at hc
      omega
  · have hc := contraction (n:=n) h0
    omega

private theorem growth (R u n : ℕ) : sequence R u n ≤ u + 6*(n+R+6) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 4 ≤ n
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
      have h0 := ih k (by omega)
      have h4 := four_step R u k
      omega
    · have h0 : sequence R u 0 = u := rfl
      have h1 := one_step R u 0
      have h2 := one_step R u 1
      have h3 := one_step R u 2
      norm_num only [Nat.reduceAdd] at h1 h2 h3
      have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hn' with rfl | rfl | rfl | rfl <;> omega


private theorem progression_slope_bound {R u T N z : ℕ} (hz : N ≤ z)
    (hqp : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T)) :
    sequence R u (z + T) - sequence R u z ≤ 6 * T := by
  let s := sequence R u (z + T) - sequence R u z
  change s ≤ 6 * T
  by_contra! hx
  let k := u + 6 * (z + R + 6) + 1
  have hlo := Nat.mul_le_mul_left k (show 6 * T + 1 ≤ s by omega)
  have hup := growth R u (z + k * T)
  rw [affine_of_second_differences hqp hz k] at hup
  change sequence R u z + k * s ≤ _ at hup
  dsimp [k] at hlo hup
  nlinarith only [hlo, hup, Nat.zero_le (sequence R u z)]

private theorem coefficients {R T a b s t m : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hstep : ∀ k : ℕ, b + k * t = if (a + k * s).gcd (m + k * T) = 1
      then a + k * s + (m + k * T) + R else (a + k * s) / (a + k * s).gcd (m + k * T)) :
    (t = s + T ∧ b = a + m + R) ∨
    (2 ≤ a.gcd m ∧ s = a.gcd m * t ∧ a = a.gcd m * b) ∨
    (0 < s ∧ t = 0 ∧ T * a = s * m) := by
  rcases affine_lane_gcd_or_reset hb hm hstep with ⟨g, hg⟩ | hprop
  · have hbase : a.gcd m = g := by simpa using hg 0
    by_cases h : g = 1
    · have h₀ := hstep 0
      have h₁ := hstep 1
      rw [if_pos ((hg 0).trans h)] at h₀
      rw [if_pos ((hg 1).trans h)] at h₁
      simp only [zero_mul, add_zero, one_mul] at h₀ h₁
      exact Or.inl ⟨by omega, h₀⟩
    · have hmul (k : ℕ) : g * (b + k * t) = a + k * s := by
        rw [hstep, if_neg (fun he => h ((hg k).symm.trans he)), ← hg k]
        exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have h₀ := hmul 0
      have h₁ := hmul 1
      simp only [zero_mul, add_zero, one_mul] at h₀ h₁
      rw [Nat.mul_add, h₀] at h₁
      have hpos : 0 < a.gcd m := Nat.gcd_pos_of_pos_right _ hm
      exact Or.inr (Or.inl ⟨by omega, by rw [hbase]; omega, by rw [hbase, h₀]⟩)
  · exact Or.inr (Or.inr hprop)

/-- Every constant phase in an affine tail forces a run of expensive divisions.
The parameter K is arbitrary and can be increased with the offset. -/
theorem period_bound_of_flat {R u T N x : ℕ} (hu : 0 < u) (hT : 0 < T) (hx : N ≤ x)
    (hqp : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T))
    (hzero : sequence R u (x + T) = sequence R u x) (K : ℕ) :
    2 ^ DivisorRun.score K (R - 7) ≤ 6 * T := by
  let a (i : ℕ) := sequence R u (x + i)
  let s (i : ℕ) := a (i + T) - a i
  let m (i : ℕ) := x + 2 + i
  let g (i : ℕ) := (a i).gcd (m i)
  let w (i : ℕ) : ℤ := (s i : ℤ) * ((m i : ℤ) + R - 1) - (T : ℤ) * a i
  have pos (n : ℕ) : 0 < sequence R u n := by
    induction n with
    | zero => exact hu
    | succ n ih =>
      rw [OMA.S_oeis_a262922.sequence]
      split
      · omega
      · exact Nat.div_gcd_pos_of_pos_left _ ih
  have lane (i k : ℕ) : sequence R u (x + i + k * T) = a i + k * s i := by
    simpa only [s, a, Nat.add_assoc] using affine_of_second_differences hqp
      (show N ≤ x + i by omega) k
  have hmax (i : ℕ) : s i ≤ 6 * T := by
    simpa only [s, a, Nat.add_assoc] using progression_slope_bound
      (show N ≤ x + i by omega) hqp
  have rule (i : ℕ) :
      (s (i + 1) = s i + T ∧ a (i + 1) = a i + m i + R) ∨
      (2 ≤ g i ∧ s i = g i * s (i + 1) ∧ a i = g i * a (i + 1)) ∨
      (0 < s i ∧ s (i + 1) = 0 ∧ T * a i = s i * m i) := by
    apply coefficients (by dsimp [m]; omega) (pos _)
    intro k
    have h := OMA.S_oeis_a262922.sequence.eq_2 R u (x + i + k * T)
    simpa only [Nat.succ_eq_add_one,
      show x + i + k * T + 1 = x + (i + 1) + k * T by omega,
      show x + i + k * T + 2 = m i + k * T by dsimp [m]; omega,
      lane (i + 1) k, lane i k, a] using h
  have positive_slope : ∃ i, 0 < s i := by
    by_contra! h
    have descent (i : ℕ) : a (i + 1) < a i := by
      have := h i
      have := h (i + 1)
      rcases rule i with hs | ⟨hg, _, ha⟩ | hr
      · omega
      · have hb := Nat.mul_le_mul_right (a (i + 1)) hg
        have hp : 0 < a (i + 1) := pos _
        omega
      · omega
    have bound (i : ℕ) : a i + i ≤ a 0 := by
      induction i with
      | zero => simp
      | succ i ih => have := descent i; omega
    have := bound (a 0 + 1)
    omega
  have end_weight : ∃ i, 0 < s i ∧ w i = ((R : ℤ) - 1) * s i := by
    obtain ⟨i, hi⟩ := positive_slope
    by_contra! hn
    have growing (j : ℕ) : 0 < s (i + j) := by
      induction j with
      | zero => exact hi
      | succ j ih =>
        rw [← Nat.add_assoc]
        rcases rule (i + j) with hs | ⟨_, hs, _⟩ | ⟨_, _, he⟩
        · omega
        · exact Nat.pos_of_mul_pos_left (hs ▸ ih : 0 < g (i + j) * s (i + j + 1))
        · have hz : (T : ℤ) * a (i + j) = (s (i + j) : ℤ) * m (i + j) := by
            exact_mod_cast he
          exact (hn (i + j) ih (by dsimp only [w]; rw [hz]; ring)).elim
    have sz : s 0 = 0 := by simp [s, a, hzero]
    have flat (k : ℕ) : s (k * T) = 0 := by
      have h (l : ℕ) : a (l * T) = a 0 := by simpa [a, sz] using lane 0 l
      dsimp only [s]
      rw [← Nat.succ_mul, h, h, Nat.sub_self]
    have hlarge := Nat.le_mul_of_pos_right i hT
    have hh := growing (i * T - i)
    rwa [Nat.add_sub_of_le hlarge, flat, lt_self_iff_false] at hh
  apply DivisorRun.terminal_score (Q := x + 2) s g w hmax _ (fun i => Nat.gcd_dvd_right _ _) _
    end_weight K
  · have sz : s 0 = 0 := by simp [s, a, hzero]
    simp only [w, sz, Nat.cast_zero, zero_mul, zero_sub]
    exact neg_nonpos.mpr (by positivity)
  · intro i
    have hm : (m (i + 1) : ℤ) = m i + 1 := by dsimp [m]; push_cast; ring
    rcases rule i with ⟨hs, ha⟩ | ⟨hg, hs, ha⟩ | ⟨_, hz, _⟩
    · left
      refine ⟨hs, ?_⟩
      dsimp only [w]
      rw [hs, ha, hm]
      push_cast
      ring
    · right; left
      refine ⟨hg, hs, ?_⟩
      dsimp only [w]
      rw [hs, ha, hm]
      push_cast
      ring
    · right; right
      simp only [w, hz, Nat.cast_zero, zero_mul, zero_sub]
      exact neg_nonpos.mpr (by positivity)

end A262922Sieve

#print axioms A262922Sieve.period_bound_of_flat
