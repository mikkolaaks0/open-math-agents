import OMAReductions.R_oeis_a262922_R2

/-!
# A lower bound for the denominator at every reset after a flat phase

The constant-slope classification is imported from the merged R2 reduction.
The offset argument producing a terminal run of divisions is due to
@logic233-art on the A262922 board (8 December 2026). The exact minimum product obtained from 11 consecutive
nontrivial divisors improves the reset-free initial range at R ≥ 18.
-/

open Finset A262922 OMA.S_oeis_a262922

namespace A262922Window


private def Tail (D : ℕ → Prop) (T : ℕ) (s g : ℕ → ℕ) (w : ℕ → ℤ) (i : ℕ) : Prop :=
  w i ≤ 5 * (s i : ℤ) + 6 * T ∧
    ∃ b ≤ i, w i ≤ (6 + ((i - b : ℕ) : ℤ)) * s i ∧
      (∀ j < i - b, 2 ≤ g (b + j) ∧ D (b + j)) ∧
      (∏ j ∈ range (i - b), g (b + j)) * s i ≤ 6 * T

private theorem new_tail {D : ℕ → Prop} {T : ℕ} {s g : ℕ → ℕ} {w : ℕ → ℤ} {i : ℕ}
    (hs : s i ≤ 6 * T) (hw : w i ≤ 6 * (s i : ℤ)) : Tail D T s g w i := by
  refine ⟨by omega, i, le_rfl, ?_, ?_, ?_⟩
  · simpa using hw
  · simp
  · simpa using hs

private theorem extend_tail {D : ℕ → Prop} {T : ℕ} {s g : ℕ → ℕ} {w : ℕ → ℤ} {i : ℕ}
    (prev : Tail D T s g w i) (hmax : s i ≤ 6 * T)
    (hg : 2 ≤ g i) (hD : D i) (hs : s i = g i * s (i + 1))
    (hw : (g i : ℤ) * w (i + 1) = w i + s i) : Tail D T s g w (i + 1) := by
  obtain ⟨hcap, b, hb, hprev, hr, hp⟩ := prev
  have hg' : 0 < (g i : ℤ) := by omega
  have hs' : (s i : ℤ) = g i * (s (i + 1) : ℤ) := by exact_mod_cast hs
  have hsmall : s (i + 1) ≤ 3 * T := by
    have h := Nat.mul_le_mul_right (s (i + 1)) hg
    omega
  have hlen : i + 1 - b = (i - b) + 1 := by omega
  refine ⟨?_, b, by omega, ?_, ?_, ?_⟩
  · have h : w (i + 1) ≤ 6 * (s (i + 1) : ℤ) + 3 * T := by
      apply le_of_mul_le_mul_left _ hg'
      rw [hw]
      have htg : 2 * (T : ℤ) ≤ g i * (T : ℤ) := by
        exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
      linarith only [hcap, hs', htg]
    omega
  · rw [hlen, Nat.cast_add, Nat.cast_one]
    apply le_of_mul_le_mul_left _ hg'
    rw [hw]
    rw [hs'] at hprev ⊢
    linarith only [hprev]
  · rw [hlen]
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he | hl
    · simpa only [he, Nat.add_sub_of_le hb] using And.intro hg hD
    · exact hr j hl
  · rw [hlen, prod_range_succ, Nat.add_sub_of_le hb, mul_assoc, ← hs]
    exact hp

private theorem terminal_run {T R : ℕ} (D : ℕ → Prop) (s g : ℕ → ℕ) (w : ℕ → ℤ)
    (hmax : ∀ i, s i ≤ 6 * T) (hw : w 0 ≤ 0)
    (hstep : ∀ i, (s (i + 1) = s i + T ∧ w (i + 1) = w i + s i) ∨
      (2 ≤ g i ∧ D i ∧ s i = g i * s (i + 1) ∧ (g i : ℤ) * w (i + 1) = w i + s i) ∨
      w (i + 1) ≤ 0)
    (i : ℕ) (hi : 0 < s i) (he : w i = ((R : ℤ)-1)*s i) :
    ∃ b, b ≤ i ∧ R-7 ≤ i-b ∧
      (∀ j < i - b, 2 ≤ g (b + j) ∧ D (b + j)) ∧
      (∏ j ∈ range (i-b), g (b+j)) * s i ≤ 6*T := by
  have ht (i : ℕ) : Tail D T s g w i := by
    induction i with
    | zero => exact new_tail (hmax _) (by omega)
    | succ i ih =>
      rcases hstep i with ⟨hs, he⟩ | ⟨hg, hD, hs, he⟩ | hr
      · exact new_tail (hmax _) (by have := ih.1; omega)
      · exact extend_tail ih (hmax _) hg hD hs he
      · exact new_tail (hmax _) (by omega)
  obtain ⟨_, b, hb, hlen, hrun, hprod⟩ := ht i
  rw [he] at hlen
  have hk : R - 7 ≤ i - b := by
    have hi' : 0 < (s i : ℤ) := by omega
    have := le_of_mul_le_mul_right hlen hi'
    omega
  exact ⟨b,hb,hk,hrun,hprod⟩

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
    (2 ≤ a.gcd m ∧ s = a.gcd m * t ∧ a = a.gcd m * b ∧
      ∀ k, (a + k*s).gcd (m + k*T) = a.gcd m) ∨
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
      exact Or.inr (Or.inl ⟨by omega, by rw [hbase]; omega, by rw [hbase, h₀], fun k => (hg k).trans hbase.symm⟩)
  · exact Or.inr (Or.inr hprop)

private def leastCost (m : ℕ) : ℕ :=
  if 2 ∣ m then 2 else if 3 ∣ m then 3 else if 5 ∣ m then 5 else if 7 ∣ m then 7 else 11

private theorem leastCost_le {m d : ℕ} (h : 2 ≤ d) (hd : d ∣ m) : leastCost m ≤ d := by
  obtain ⟨k,rfl⟩ := hd
  unfold leastCost
  split_ifs <;> by_contra! hsmall <;> interval_cases d <;> omega

private theorem leastCost_mod (m : ℕ) : leastCost (m%210) = leastCost m := by
  simp only [leastCost, Nat.dvd_mod_iff (by decide : 2 ∣ 210),
    Nat.dvd_mod_iff (by decide : 3 ∣ 210), Nat.dvd_mod_iff (by decide : 5 ∣ 210),
    Nat.dvd_mod_iff (by decide : 7 ∣ 210)]

private theorem checked_eleven :
    ∀ r : Fin 210, 221760 ≤ ∏ i ∈ range 11, leastCost (r.val+i) := by decide +kernel

/-- The minimum is attained by choosing the smallest prime factor of each
integer from 2 through 12. -/
theorem eleven_divisors (m : ℕ) (d : ℕ → ℕ) (hd : ∀ i < 11, 2 ≤ d i)
    (hm : ∀ i < 11, d i ∣ m+i) : 221760 ≤ ∏ i ∈ range 11, d i := by
  apply (checked_eleven ⟨m%210,Nat.mod_lt _ (by decide)⟩).trans
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i hi
  change leastCost (m%210+i) ≤ d i
  rw [← leastCost_mod (m%210+i), Nat.mod_add_mod, leastCost_mod]
  exact leastCost_le (hd i (mem_range.mp hi)) (hm i (mem_range.mp hi))

theorem eleven_minimum_attained : ∃ d : ℕ → ℕ,
    (∀ i < 11, 2 ≤ d i ∧ d i ∣ 2+i) ∧ (∏ i ∈ range 11, d i) = 221760 := by
  have h : ∀ i : Fin 11, 2 ≤ leastCost (2+i.val) ∧ leastCost (2+i.val) ∣ 2+i.val := by
    decide +kernel
  exact ⟨fun i => leastCost (2+i),fun i hi => h ⟨i,hi⟩,by decide +kernel⟩

/-- At any reset following a flat phase, a positive representative of the
update modulus is at least 36960 when the offset is at least 18. -/
theorem reset_window {R u T N x e : ℕ} (hR : 18 ≤ R)
    (hu : 0 < u) (hT : 0 < T) (hx : N ≤ x)
    (hqp : ∀ n ≥ N, sequence R u (n+2*T) + sequence R u n = 2*sequence R u (n+T))
    (hzero : sequence R u (x+T) = sequence R u x)
    (hpos : 0 < sequence R u (x+e+T) - sequence R u (x+e))
    (hpost : sequence R u (x+e+1+T) = sequence R u (x+e+1)) :
    let s := sequence R u (x+e+T) - sequence R u (x+e)
    let q := T / s.gcd T
    36960 ≤ q ∧ q ∣ (x+e+2) ∧ ∀ n : ℕ, 0 < n → n % T = (x+e+2) % T → 36960 ≤ n := by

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
      (2 ≤ g i ∧ s i = g i * s (i + 1) ∧ a i = g i * a (i + 1) ∧
        ∀ k, (a i + k*s i).gcd (m i + k*T) = g i) ∨
      (0 < s i ∧ s (i + 1) = 0 ∧ T * a i = s i * m i) := by
    apply coefficients (by dsimp [m]; omega) (pos _)
    intro k
    have h := OMA.S_oeis_a262922.sequence.eq_2 R u (x + i + k * T)
    simpa only [Nat.succ_eq_add_one,
      show x + i + k * T + 1 = x + (i + 1) + k * T by omega,
      show x + i + k * T + 2 = m i + k * T by dsimp [m]; omega,
      lane (i + 1) k, lane i k, a] using h
  have hp : 0 < s e := by simpa only [s,a,Nat.add_assoc] using hpos
  have hz : s (e+1) = 0 := by
    change sequence R u (x+(e+1+T)) - sequence R u (x+(e+1)) = 0
    rw [show x+(e+1+T)=x+e+1+T by omega, show x+(e+1)=x+e+1 by omega, hpost, Nat.sub_self]
  have stop : T*a e=s e*m e := by
    rcases rule e with h | ⟨_,hs,_⟩ | ⟨_,_,ht⟩
    · omega
    · rw [hz,mul_zero] at hs; omega
    · exact ht
  have wstop : w e = ((R : ℤ)-1)*s e := by
    have h : (T : ℤ)*a e = (s e : ℤ)*m e := by exact_mod_cast stop
    dsimp only [w]
    rw [h]; ring
  let D (i : ℕ) := s i = g i * s (i+1) ∧ a i = g i * a (i+1) ∧
    ∀ k, (a i + k*s i).gcd (m i + k*T) = g i
  have run := terminal_run (R := R) D s g w hmax (by
    have sz : s 0 = 0 := by simp [s, a, hzero]
    simp only [w, sz, Nat.cast_zero, zero_mul, zero_sub]
    exact neg_nonpos.mpr (by positivity)) (by
    intro i
    have hm : (m (i + 1) : ℤ) = m i + 1 := by dsimp [m]; ring
    rcases rule i with ⟨hs, ha⟩ | ⟨hg, hs, ha, hc⟩ | ⟨_, hz, _⟩
    · left
      refine ⟨hs, ?_⟩
      dsimp only [w]
      rw [hs, ha, hm]
      push_cast
      ring
    · right; left
      refine ⟨hg, ⟨hs,ha,hc⟩, hs, ?_⟩
      dsimp only [w]
      rw [hs, ha, hm]
      push_cast
      ring
    · right; right
      simp only [w, hz, Nat.cast_zero, zero_mul, zero_sub]
      exact neg_nonpos.mpr (by positivity)) e hp wstop
  obtain ⟨b, hb, hlen, hrun, hprod⟩ := run
  let d (j : ℕ) := g (b+j)
  have L : 11 ≤ e-b := by omega
  have small := eleven_divisors (x+2+b) d (fun i hi => (hrun i (by omega)).1) (by
    intro i _
    change (a (b+i)).gcd (x+2+(b+i)) ∣ x+2+b+i
    rw [Nat.add_assoc (x+2) b i]
    exact Nat.gcd_dvd_right _ _)
  have large : (∏ j ∈ range 11, d j) ≤ ∏ j ∈ range (e-b), d j := by
    exact Finset.prod_le_prod_of_subset_of_one_le (range_mono L) (fun _ _ => Nat.zero_le _)
      (fun j hj _ => by have := (hrun j (mem_range.mp hj)).1; change 1 ≤ g (b+j); omega)
  have cap : 221760*s e ≤ 6*T :=
    (Nat.mul_le_mul_right (s e) (small.trans large)).trans hprod
  let c := (s e).gcd T
  let q := T/c
  let A := s e/c
  have cp : 0 < c := Nat.gcd_pos_of_pos_left _ hp
  have As : A*c = s e := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have qT : q*c = T := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have cle : c ≤ s e := Nat.le_of_dvd hp (Nat.gcd_dvd_left ..)
  have qbase : 221760 ≤ 6*q := by
    apply Nat.le_of_mul_le_mul_right _ cp
    calc
      _ ≤ 221760*s e := Nat.mul_le_mul_left _ cle
      _ ≤ 6*T := cap
      _ = _ := by rw [← qT]; ring
  have hq : 36960 ≤ q := by omega
  have red : q * a e = A * m e := by
    apply Nat.eq_of_mul_eq_mul_right cp
    calc
      _ = (q*c)*a e := by ring
      _ = (A*c)*m e := by rw [qT, As, stop]
      _ = _ := by ring
  have hcop : A.Coprime q := Nat.coprime_div_gcd_div_gcd cp
  have qM : q ∣ m e := hcop.symm.dvd_mul_left.mp (red ▸ dvd_mul_right q (a e))
  have qdT : q ∣ T := ⟨c,qT.symm⟩
  have idm : m e = x+e+2 := by dsimp [m]; omega
  rw [idm] at qM
  have ids : s e = sequence R u (x+e+T) - sequence R u (x+e) := by
    simp only [s,a,Nat.add_assoc]
  change 36960 ≤ T / (sequence R u (x+e+T) - sequence R u (x+e)).gcd T ∧ _
  rw [← ids]
  refine ⟨hq,qM,?_⟩
  intro n hn heq
  apply hq.trans (Nat.le_of_dvd hn ?_)
  apply (Nat.dvd_mod_iff qdT).mp
  rw [heq]
  exact (Nat.dvd_mod_iff qdT).mpr qM

end A262922Window

#print axioms A262922Window.eleven_divisors
#print axioms A262922Window.eleven_minimum_attained
#print axioms A262922Window.reset_window
