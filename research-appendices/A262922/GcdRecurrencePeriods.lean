import Mathlib

namespace GcdRecurrencePeriods

private def step (R q a : ℕ) : ℕ :=
  if a.gcd q = 1 then a + q + R else a / a.gcd q

private theorem step_pos (R q : ℕ) {a : ℕ} (ha : 0 < a) : 0 < step R q a := by
  unfold step
  split
  · omega
  · exact Nat.div_gcd_pos_of_pos_left q ha

private theorem step_lt_of_gcd_ne_one {R q a : ℕ} (ha : 0 < a)
    (hd : a.gcd q ≠ 1) : step R q a < a := by
  rw [step, if_neg hd]
  exact Nat.div_lt_self ha (by have := Nat.gcd_pos_of_pos_left q ha; omega)

private theorem step_eq_add_iff {R q a : ℕ} (ha : 0 < a) :
    step R q a = a + q + R ↔ a.gcd q = 1 := by
  constructor
  · intro h
    by_contra hd
    have := step_lt_of_gcd_ne_one (R := R) ha hd
    omega
  · intro h
    simp [step, h]

private theorem affine_of_zero_second_difference (f : ℕ → ℕ)
    (h : ∀ j, f (j + 2) + f j = 2 * f (j + 1)) :
    ∃ c : ℕ, ∀ j, f j = f 0 + c * j := by
  let d : ℤ := (f 1 : ℤ) - f 0
  have hdiff (j : ℕ) : (f (j + 1) : ℤ) - (f j : ℤ) = d := by
    induction j with
    | zero => rfl
    | succ j ih =>
        have he : (f (j + 2) : ℤ) + (f j : ℤ) = 2 * (f (j + 1) : ℤ) := by
          exact_mod_cast h j
        change (f (j + 2) : ℤ) - (f (j + 1) : ℤ) = d
        omega
  have ha (j : ℕ) : (f j : ℤ) = (f 0 : ℤ) + d * (j : ℤ) := by
    induction j with
    | zero => simp
    | succ j ih => push_cast; linarith [hdiff j]
  have hd : 0 ≤ d := by
    by_contra! hneg
    have hmul := mul_le_mul_of_nonneg_right (show d ≤ -1 by omega)
      (Int.natCast_nonneg (f 0 + 1))
    have hbound := ha (f 0 + 1)
    push_cast at hmul hbound
    have hpos : (0 : ℤ) ≤ f (f 0 + 1) := by positivity
    linarith
  have hf : f 0 ≤ f 1 := by dsimp [d] at hd; omega
  refine ⟨f 1 - f 0, fun j => ?_⟩
  have casted : ((f 1 - f 0 : ℕ) : ℤ) = d := by rw [Int.ofNat_sub hf]
  exact_mod_cast (show (f j : ℤ) = (f 0 : ℤ) + ((f 1 - f 0 : ℕ) : ℤ) * (j : ℤ) from
    casted.symm ▸ ha j)

private theorem equal_affine_stabilizes (a b s t : ℕ) :
    ∃ J : ℕ,
      (∀ j ≥ J, a + s * j = b + t * j) ∨ (∀ j ≥ J, a + s * j ≠ b + t * j) := by
  by_cases hs : s = t
  · subst t
    by_cases hab : a = b
    · exact ⟨0, Or.inl (fun _ _ => by rw [hab])⟩
    · exact ⟨0, Or.inr (fun j _ h => hab (Nat.add_right_cancel h))⟩
  by_cases hex : ∃ j, a + s * j = b + t * j
  · obtain ⟨j₀, h₀⟩ := hex
    refine ⟨j₀ + 1, Or.inr (fun j hj h => ?_)⟩
    have e₀ : (a : ℤ) + s * (j₀ : ℤ) = (b : ℤ) + t * (j₀ : ℤ) := by exact_mod_cast h₀
    have ej : (a : ℤ) + s * (j : ℤ) = (b : ℤ) + t * (j : ℤ) := by exact_mod_cast h
    have hp : ((s : ℤ) - t) * ((j : ℤ) - j₀) = 0 := by linear_combination ej - e₀
    rcases mul_eq_zero.mp hp with he | he <;> omega
  · exact ⟨0, Or.inr (fun j _ h => hex ⟨j, h⟩)⟩

private theorem phase_stabilizes {R a b s t q P : ℕ} (ha : 0 < a)
    (h : ∀ j, b + t * j = step R (q + P * j) (a + s * j)) :
    ∃ J : ℕ, (∀ j ≥ J, (a + s * j).gcd (q + P * j) = 1) ∨
      (∀ j ≥ J, (a + s * j).gcd (q + P * j) ≠ 1) := by
  have he (j : ℕ) :
      b + t * j = (a + q + R) + (s + P) * j ↔ (a + s * j).gcd (q + P * j) = 1 := by
    rw [h j, show a + q + R + (s + P) * j = (a + s * j) + (q + P * j) + R by ring]
    exact step_eq_add_iff (by positivity)
  obtain ⟨J, hJ | hJ⟩ := equal_affine_stabilizes b (a + q + R) t (s + P)
  · exact ⟨J, Or.inl (fun j hj => (he j).mp (hJ j hj))⟩
  · exact ⟨J, Or.inr (fun j hj h => hJ j hj ((he j).mpr h))⟩

private theorem affine_dvd_affine {a b s t : ℕ} (ha : 0 < a) (hs : 0 < s)
    (h : ∀ j : ℕ, a + s * j ∣ b + t * j) : ∃ d : ℕ, b = a * d ∧ t = s * d := by
  let j := s * b + t * a + 1
  let v := a + s * j
  have hjv : j ≤ v := by
    dsimp [v]
    have := Nat.le_mul_of_pos_left j hs
    omega
  have hv₁ : v ∣ s * (b + t * j) := dvd_mul_of_dvd_right (h j) s
  have hv₂ : v ∣ t * (a + s * j) := dvd_mul_left _ _
  have hv₁' : v ∣ (s * b) + (s * t) * j := by convert hv₁ using 1; ring
  have hv₂' : v ∣ (t * a) + (s * t) * j := by convert hv₂ using 1; ring
  have iz₁ : s * b - t * a = 0 := by
    apply Nat.eq_zero_of_dvd_of_lt (by simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hv₁' hv₂')
    exact lt_of_lt_of_le (by dsimp [j]; omega) hjv
  have iz₂ : t * a - s * b = 0 := by
    apply Nat.eq_zero_of_dvd_of_lt (by simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hv₂' hv₁')
    exact lt_of_lt_of_le (by dsimp [j]; omega) hjv
  have he : s * b = t * a := by omega
  obtain ⟨d, hd⟩ := (show a ∣ b by simpa using h 0)
  refine ⟨d, hd, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left ha
  rw [hd] at he
  nlinarith only [he]

private theorem alternating_impossible {R q a s : ℕ} (hR : 4 ≤ R) (hq : 1 < q) (ha : 0 < a)
    (hadd : ∀ j : ℕ, (a + s * j).gcd (q + 2 * j) = 1)
    (hdivide : ∀ j : ℕ,
      let y := (a + s * j) + (q + 2 * j) + R
      y.gcd (q + 2 * j + 1) ≠ 1 ∧ a + s * (j + 1) = y / y.gcd (q + 2 * j + 1)) : False := by
  let y (j : ℕ) := (a + s * j) + (q + 2 * j) + R
  let g (j : ℕ) := (y j).gcd (q + 2 * j + 1)
  have hg (j : ℕ) : 2 ≤ g j := by
    have hne : g j ≠ 1 := (hdivide j).1
    have hpos : 0 < g j := Nat.gcd_pos_of_pos_left _ (by dsimp [y]; positivity)
    omega
  have hmul (j : ℕ) : g j * (a + s * (j + 1)) = y j := by
    have he : a + s * (j + 1) = y j / g j := (hdivide j).2
    rw [he]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hs : 0 < s := by
    by_contra! hz
    have hz' : s = 0 := by omega
    let c := a + R - 1
    let j := c * a + 1
    have he : y j = c + (q + 2 * j + 1) := by dsimp [y, c]; rw [hz']; omega
    have hb : g j ≤ c := by
      dsimp [g]
      rw [he, Nat.gcd_add_self_left]
      exact Nat.gcd_le_left _ (by dsimp [c]; omega)
    have hp := Nat.mul_le_mul_right a hb
    have hj := hmul j
    rw [hz', zero_mul, add_zero, he] at hj
    have hjlarge : c * a < j := by dsimp [j]; omega
    omega
  obtain ⟨d, hc, hcoeff⟩ :=
    affine_dvd_affine (a := a + s) (b := a + q + R) (s := s) (t := s + 2)
      (by omega) hs (fun j => by
        refine ⟨g j, ?_⟩
        calc
          a + q + R + (s + 2) * j = y j := by dsimp [y]; ring
          _ = g j * (a + s * (j + 1)) := (hmul j).symm
          _ = (a + s + s * j) * g j := by ring)
  have constant (j : ℕ) : g j = d := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < a + s * (j + 1) by positivity)
    calc
      _ = y j := hmul j
      _ = a + q + R + (s + 2) * j := by dsimp [y]; ring
      _ = _ := by rw [hc, hcoeff]; ring
  have div_modulus (j : ℕ) : d ∣ q + 2 * j + 1 := by
    rw [← constant j]
    exact Nat.gcd_dvd_right _ _
  have hdo : d ∣ q + 1 := by simpa using div_modulus 0
  have hdt : d ∣ q + 3 := div_modulus 1
  have hd2 : d ∣ 2 := by convert Nat.dvd_sub hdt hdo using 1; omega
  have hde : d = 2 := by
    have hlo := hg 0
    rw [constant] at hlo
    have hhi := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega
  have hse : s = 2 := by rw [hde] at hcoeff; omega
  have hae : a + 4 = q + R := by rw [hse, hde] at hc; omega
  obtain ⟨e, he⟩ := (show 2 ∣ q + 1 by simpa [hde] using hdo)
  let j := (R - 4) * e
  have hmod : q + 2 * j + 1 = 2 * (R - 3) * e := calc
    _ = 2 * e + 2 * ((R - 4) * e) := by dsimp [j]; omega
    _ = _ := by rw [show R - 3 = R - 4 + 1 by omega]; ring
  have hy : y j = 2 * (q + 2 * j + 1) + 2 * (R - 3) := by
    dsimp [y]
    rw [hse]
    omega
  have hmodD : 2 * (R - 3) ∣ q + 2 * j + 1 := ⟨e, hmod⟩
  have hyD : 2 * (R - 3) ∣ y j := by
    rw [hy]
    exact dvd_add (dvd_mul_of_dvd_right hmodD 2) dvd_rfl
  have hdiv2 : 2 * (R - 3) ∣ 2 := by
    have hdj : 2 * (R - 3) ∣ g j := Nat.dvd_gcd hyD hmodD
    simpa only [constant j, hde] using hdj
  have hr : R = 4 := by have := Nat.le_of_dvd (by decide : 0 < 2) hdiv2; omega
  have haq : a = q := by omega
  have contrad := hadd 0
  simp [haq] at contrad
  omega

private theorem no_stable_add_then_divide {R q a b s t J : ℕ}
    (hR : 4 ≤ R) (hq : 1 < q) (ha : 0 < a)
    (first : ∀ j, b + t * j = step R (q + 2 * j) (a + s * j))
    (second : ∀ j, a + s * (j + 1) = step R (q + 1 + 2 * j) (b + t * j))
    (addFirst : ∀ j ≥ J, (a + s * j).gcd (q + 2 * j) = 1)
    (divideSecond : ∀ j ≥ J, (b + t * j).gcd (q + 1 + 2 * j) ≠ 1) : False := by
  apply alternating_impossible (R := R) (q := q + 2 * J) (a := a + s * J) (s := s)
    hR (by omega) (by positivity)
  · intro j
    have h := addFirst (J + j) (by omega)
    rw [show a + s * (J + j) = (a + s * J) + s * j by ring,
      show q + 2 * (J + j) = (q + 2 * J) + 2 * j by ring] at h
    exact h
  · intro j
    dsimp only
    have f := first (J + j)
    have e := second (J + j)
    have div := divideSecond (J + j) (by omega)
    rw [step, if_pos (addFirst (J + j) (by omega))] at f
    rw [step, if_neg div, f] at e
    rw [f] at div
    have left : a + s * (J + j) = (a + s * J) + s * j := by ring
    have leftNext : a + s * (J + j + 1) = (a + s * J) + s * (j + 1) := by ring
    have mod₁ : q + 2 * (J + j) = (q + 2 * J) + 2 * j := by ring
    have mod₂ : q + 1 + 2 * (J + j) = (q + 2 * J) + 2 * j + 1 := by ring
    rw [left, mod₁, mod₂] at div
    rw [leftNext, left, mod₁, mod₂] at e
    exact ⟨div, e⟩

private theorem no_affine_interlacing {R q a b s t : ℕ} (hR : 4 ≤ R) (hq : 1 < q)
    (ha : 0 < a) (hb : 0 < b)
    (first : ∀ j, b + t * j = step R (q + 2 * j) (a + s * j))
    (second : ∀ j, a + s * (j + 1) = step R (q + 1 + 2 * j) (b + t * j)) : False := by
  have secondary (j : ℕ) : a + s + s * j = step R (q + 1 + 2 * j) (b + t * j) := by
    rw [show a + s + s * j = a + s * (j + 1) by ring, second]
  obtain ⟨J₁, fadd | fdivide⟩ := phase_stabilizes ha first <;>
    obtain ⟨J₂, sadd | sdivide⟩ := phase_stabilizes hb secondary
  · have hs (j : ℕ) (hj : J₁ + J₂ ≤ j) : s = (q + 2 * j) + R + (q + 1 + 2 * j) + R := by
      have h₁ := first j
      have h₂ := second j
      simp only [step, if_pos (fadd j (by omega))] at h₁
      rw [step, if_pos (sadd j (by omega)), h₁, Nat.mul_succ] at h₂
      omega
    have h₁ := hs (J₁ + J₂) le_rfl
    have h₂ := hs (J₁ + J₂ + 1) (by omega)
    omega
  · exact no_stable_add_then_divide (J := J₁ + J₂) hR hq ha first second
      (fun j hj => fadd j (by omega)) (fun j hj => sdivide j (by omega))
  · have third (j : ℕ) : b + t * (j + 1) =
        step R ((q + 1) + 1 + 2 * j) ((a + s) + s * j) := by
      have h := first (j + 1)
      rwa [show q + 2 * (j + 1) = q + 1 + 1 + 2 * j by ring,
        show a + s * (j + 1) = a + s + s * j by ring] at h
    apply no_stable_add_then_divide (J := J₁ + J₂) hR (show 1 < q + 1 by omega)
      hb secondary third (fun j hj => sadd j (by omega))
    intro j hj
    have h := fdivide (j + 1) (by omega)
    rwa [show q + 2 * (j + 1) = q + 1 + 1 + 2 * j by ring,
      show a + s * (j + 1) = a + s + s * j by ring] at h
  · let j := J₁ + J₂
    have h₁ := step_lt_of_gcd_ne_one (R := R) (q := q + 2 * j)
      (a := a + s * j) (by positivity) (fdivide j (by dsimp [j]; omega))
    have h₂ := step_lt_of_gcd_ne_one (R := R) (q := q + 1 + 2 * j)
      (a := b + t * j) (by positivity) (sdivide j (by dsimp [j]; omega))
    rw [← first j] at h₁
    rw [← second j, Nat.mul_succ] at h₂
    omega

/-- Positive trajectories of the A262922 rule with R at least four cannot have
    vanishing second differences with period two, even eventually. -/
theorem no_eventual_period_two (R : ℕ) (hR : 4 ≤ R) (u : ℕ → ℕ) (hu : 0 < u 0)
    (hrec : ∀ n : ℕ,
      u (n + 1) = if (u n).gcd (n + 2) = 1 then u n + (n + 2) + R
        else u n / (u n).gcd (n + 2)) :
    ¬ ∃ N : ℕ, ∀ n ≥ N, u (n + 4) + u n = 2 * u (n + 2) := by
  intro ⟨N, hN⟩
  have hr (n : ℕ) : u (n + 1) = step R (n + 2) (u n) := hrec n
  have hpos (n : ℕ) : 0 < u n := by
    induction n with
    | zero => exact hu
    | succ n ih => rw [hr]; exact step_pos _ _ ih
  let x (j : ℕ) := u (N + 2 * j)
  let y (j : ℕ) := u (N + 2 * j + 1)
  have hx (j : ℕ) : x (j + 2) + x j = 2 * x (j + 1) := by
    dsimp [x]
    have h := hN (N + 2 * j) (by omega)
    convert h using 2 <;> congr 1
  have hy (j : ℕ) : y (j + 2) + y j = 2 * y (j + 1) := by
    dsimp [y]
    have h := hN (N + 2 * j + 1) (by omega)
    convert h using 2 <;> congr 1
  obtain ⟨s, hs⟩ := affine_of_zero_second_difference x hx
  obtain ⟨t, ht⟩ := affine_of_zero_second_difference y hy
  have hfirst (j : ℕ) : y j = step R (N + 2 + 2 * j) (x j) := by
    dsimp [x, y]
    rw [hr, show N + 2 * j + 2 = N + 2 + 2 * j by omega]
  have hsecond (j : ℕ) : x (j + 1) = step R (N + 2 + 1 + 2 * j) (y j) := by
    dsimp [x, y]
    have h := hr (N + 2 * j + 1)
    rw [show N + 2 * j + 1 + 1 = N + 2 * (j + 1) by omega,
      show N + 2 * j + 1 + 2 = N + 2 + 1 + 2 * j by omega] at h
    exact h
  exact no_affine_interlacing hR (by omega : 1 < N + 2) (hpos _) (hpos _)
    (fun j => by simpa only [hs j, ht j] using hfirst j)
    (fun j => by simpa only [hs (j + 1), ht j] using hsecond j)

/-- Period one would imply period two and is impossible under the same hypotheses. -/
theorem no_eventual_period_one (R : ℕ) (hR : 4 ≤ R) (u : ℕ → ℕ) (hu : 0 < u 0)
    (hrec : ∀ n : ℕ,
      u (n + 1) = if (u n).gcd (n + 2) = 1 then u n + (n + 2) + R
        else u n / (u n).gcd (n + 2)) :
    ¬ ∃ N : ℕ, ∀ n ≥ N, u (n + 2) + u n = 2 * u (n + 1) := by
  intro ⟨N, hN⟩
  apply no_eventual_period_two R hR u hu hrec
  refine ⟨N, fun n hn => ?_⟩
  have h₁ := hN n hn
  have h₂ := hN (n + 1) (by omega)
  have h₃ := hN (n + 2) (by omega)
  rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at h₂
  rw [show n + 2 + 2 = n + 4 by omega, show n + 2 + 1 = n + 3 by omega] at h₃
  omega

private theorem affine_division_factor {a b s t q P : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (h : ∀ j : ℕ, let g := (b + t * j).gcd (q + P * j)
      g ≠ 1 ∧ a + s * j = (b + t * j) / g) :
    ∃ d : ℕ, 2 ≤ d ∧ d ∣ q ∧ d ∣ P ∧ b = a * d ∧ t = s * d := by
  let g (j : ℕ) := (b + t * j).gcd (q + P * j)
  have hg (j : ℕ) : g j * (a + s * j) = b + t * j := by
    rw [(h j).2]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  obtain ⟨d, hc, ht⟩ := affine_dvd_affine ha hs (t := t) (b := b) (fun j =>
    ⟨g j, by simpa only [Nat.mul_comm] using (hg j).symm⟩)
  have hd (j : ℕ) : g j = d := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < a + s * j by positivity)
    calc
      _ = b + t * j := hg j
      _ = _ := by rw [hc, ht]; ring
  have hdiv (j : ℕ) : d ∣ q + P * j := by
    rw [← hd j]
    exact Nat.gcd_dvd_right _ _
  have hq : d ∣ q := by simpa using hdiv 0
  have hqP : d ∣ q + P := by simpa using hdiv 1
  have hP : d ∣ P := by simpa using Nat.dvd_sub hqP hq
  have hne : g 0 ≠ 1 := (h 0).1
  have hpos : 0 < g 0 := Nat.gcd_pos_of_pos_left _ (by positivity)
  rw [hd] at hne hpos
  exact ⟨d, by omega, hq, hP, hc, ht⟩

private theorem nonconstant_quotient {a C r q P : ℕ}
    (hC : 0 < C) (hr : 0 < r) (hP : 0 < P)
    (h : ∀ j : ℕ, let m := q + P * j; let y := C + r * m; a = y / y.gcd m) : False := by
  let j := C * a + 1
  let m := q + P * j
  let y := C + r * m
  let g := y.gcd m
  have e : g * a = y := by
    have h' : a = y / g := h j
    rw [h']
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hbound : g ≤ C := by
    dsimp [g, y]
    rw [Nat.gcd_add_mul_right_left]
    exact Nat.gcd_le_left _ hC
  have hj : C * a < j := by dsimp [j]; omega
  have hjm : j ≤ m := (Nat.le_mul_of_pos_left j hP).trans (by dsimp [m]; omega)
  have hmy : m ≤ y := (Nat.le_mul_of_pos_left m hr).trans (by dsimp [y]; omega)
  have hlarger : C * a < g * a := by rw [e]; exact hj.trans_le (hjm.trans hmy)
  exact (not_lt_of_ge (Nat.mul_le_mul_right a hbound)) hlarger

private theorem add_add_divide_three_impossible {R q a s : ℕ} (hR : 4 ≤ R) (ha : 0 < a)
    (secondAdd : ∀ j : ℕ, ((a + s * j) + (q + 3 * j) + R).gcd (q + 1 + 3 * j) = 1)
    (hdivide : ∀ j : ℕ,
      let y := ((a + s * j) + (q + 3 * j) + R) + (q + 1 + 3 * j) + R
      let g := y.gcd (q + 2 + 3 * j)
      g ≠ 1 ∧ a + s * (j + 1) = y / g) : False := by
  have hs : 0 < s := by
    by_contra! hsz
    have hsz' : s = 0 := by omega
    apply nonconstant_quotient (a := a) (C := a + 2 * R - 3) (r := 2) (q := q + 2) (P := 3)
      (by omega) (by decide) (by decide)
    intro j
    dsimp only
    have h := (hdivide j).2
    simp only [hsz', zero_mul, add_zero] at h
    rw [show a + (q + 3 * j) + R + (q + 1 + 3 * j) + R =
      (a + 2 * R - 3) + 2 * ((q + 2) + 3 * j) by omega] at h
    exact h
  have hdiv (j : ℕ) :
      let y := (a + 2 * q + 1 + 2 * R) + (s + 6) * j
      let g := y.gcd ((q + 2) + 3 * j)
      g ≠ 1 ∧ a + s + s * j = y / g := by
    have h := hdivide j
    dsimp only at h ⊢
    rw [show ((a + s * j) + (q + 3 * j) + R) + (q + 1 + 3 * j) + R =
      (a + 2 * q + 1 + 2 * R) + (s + 6) * j by ring,
      show a + s * (j + 1) = a + s + s * j by ring] at h
    exact h
  obtain ⟨d, h2d, _, hd, hadd, hmul⟩ :=
    affine_division_factor (a := a + s) (b := a + 2 * q + 1 + 2 * R) (s := s)
      (t := s + 6) (q := q + 2) (P := 3) (by positivity) (by positivity) hs hdiv
  have hd3 : d = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).resolve_left (by omega)
  have hss : s = 3 := by rw [hd3] at hmul; omega
  rw [hd3, hss] at hadd
  let j := (q + 1) % 2
  have hdq : 2 ∣ q + 1 + 3 * j := by
    rw [Nat.dvd_iff_mod_eq_zero]
    dsimp [j]
    omega
  have hda : 2 ∣ (a + s * j) + (q + 3 * j) + R := by
    rw [hss, show (a + 3 * j) + (q + 3 * j) + R = (2 * q + 2 * R - 4) + 2 * (3 * j)
      by omega]
    exact dvd_add (by rw [show 2 * q + 2 * R - 4 = 2 * (q + R - 2) by omega]; exact dvd_mul_right _ _)
      (dvd_mul_right _ _)
  have hg := Nat.dvd_gcd hda hdq
  rw [secondAdd] at hg
  norm_num at hg

private theorem add_divide_divide_three_impossible {R q a c s v : ℕ}
    (hR : 4 ≤ R) (ha : 0 < a) (hc : 0 < c)
    (hfirst : ∀ j : ℕ,
      let y := (a + q + R) + (s + 3) * j
      let g := y.gcd (q + 1 + 3 * j)
      g ≠ 1 ∧ c + v * j = y / g)
    (hsecond : ∀ j : ℕ,
      let y := c + v * j
      let g := y.gcd (q + 2 + 3 * j)
      g ≠ 1 ∧ a + s + s * j = y / g) : False := by
  have hv : 0 < v := by
    by_contra! hz
    have hvz : v = 0 := by omega
    have hsz : s = 0 := by
      by_contra hs
      let j := c + 1
      have h := (hsecond j).2
      simp only [hvz, zero_mul, add_zero] at h
      have hle : a + s + s * j ≤ c := h.trans_le (Nat.div_le_self _ _)
      have hlarge : j ≤ s * j := Nat.le_mul_of_pos_left j (by omega)
      have hjc : c < j := by dsimp [j]; omega
      omega
    apply nonconstant_quotient (a := c) (C := a + R - 1) (r := 1) (q := q + 1) (P := 3)
      (by omega) (by decide) (by decide)
    intro j
    dsimp only
    have h := (hfirst j).2
    simp only [hsz, hvz, zero_mul, add_zero] at h
    rw [show (a + q + R) + 3 * j = (a + R - 1) + 1 * (q + 1 + 3 * j) by omega] at h
    exact h
  obtain ⟨d, h2d, hdq, hdP, _, hcoef⟩ :=
    affine_division_factor hc (by positivity : 0 < a + q + R) hv hfirst
  have hd3 : d = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdP).resolve_left (by omega)
  rw [hd3] at hdq hcoef
  have imposs (hdq' : 3 ∣ q + 2) : False := by
    have h := Nat.dvd_sub hdq' hdq
    have h' : 3 ∣ 1 := by convert h using 1; omega
    norm_num at h'
  by_cases hs : 0 < s
  · obtain ⟨e, h2e, heq, heP, _, _⟩ :=
      affine_division_factor (a := a + s) (s := s) (b := c) (t := v) (q := q + 2) (P := 3)
        (by positivity) hc hs hsecond
    have he3 : e = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp heP).resolve_left (by omega)
    rw [he3] at heq
    exact imposs heq
  · have hs0 : s = 0 := by omega
    have hv1 : v = 1 := by rw [hs0] at hcoef; omega
    let g (j : ℕ) := (c + j).gcd (q + 2 + 3 * j)
    have he (j : ℕ) : g j * a = c + j := by
      have h : a = (c + j) / g j := by simpa [hs0, hv1, g] using (hsecond j).2
      rw [h]
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hda (j : ℕ) : a ∣ c + j := ⟨g j, by simpa only [Nat.mul_comm] using (he j).symm⟩
    have h₀ : a ∣ c := by simpa using hda 0
    have h₁ : a ∣ 1 := by simpa using Nat.dvd_sub (hda 1) h₀
    have ha1 : a = 1 := Nat.dvd_one.mp h₁
    have hdvd (j : ℕ) : c + 1 * j ∣ (q + 2) + 3 * j := by
      have heq : g j = c + j := by simpa [ha1] using he j
      rw [one_mul, ← heq]
      exact Nat.gcd_dvd_right (c + j) (q + 2 + 3 * j)
    obtain ⟨g₀, hg₀, hg₁⟩ := affine_dvd_affine hc (by decide : 0 < 1) hdvd
    have hg3 : g₀ = 3 := by omega
    exact imposs ⟨c, by simpa [hg3, Nat.mul_comm] using hg₀⟩

private structure ThreeCycle (R q : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  s : ℕ
  t : ℕ
  v : ℕ
  pa : 0 < a
  pb : 0 < b
  pc : 0 < c
  f₀ : ∀ j, b + t * j = step R (q + 3 * j) (a + s * j)
  f₁ : ∀ j, c + v * j = step R (q + 1 + 3 * j) (b + t * j)
  f₂ : ∀ j, a + s * (j + 1) = step R (q + 2 + 3 * j) (c + v * j)

private def ThreeCycle.adds0 {R q : ℕ} (C : ThreeCycle R q) (j : ℕ) : Prop :=
  (C.a + C.s * j).gcd (q + 3 * j) = 1

private def ThreeCycle.adds1 {R q : ℕ} (C : ThreeCycle R q) (j : ℕ) : Prop :=
  (C.b + C.t * j).gcd (q + 1 + 3 * j) = 1

private def ThreeCycle.adds2 {R q : ℕ} (C : ThreeCycle R q) (j : ℕ) : Prop :=
  (C.c + C.v * j).gcd (q + 2 + 3 * j) = 1

private def ThreeCycle.rotate {R q : ℕ} (C : ThreeCycle R q) : ThreeCycle R (q + 1) where
  a := C.b
  b := C.c
  c := C.a + C.s
  s := C.t
  t := C.v
  v := C.s
  pa := C.pb
  pb := C.pc
  pc := by have := C.pa; omega
  f₀ := C.f₁
  f₁ := fun j => by rw [show C.a + C.s + C.s * j = C.a + C.s * (j + 1) by ring, C.f₂]
  f₂ := fun j => by
    have h := C.f₀ (j + 1)
    rwa [show q + 3 * (j + 1) = q + 1 + 2 + 3 * j by ring,
      show C.a + C.s * (j + 1) = C.a + C.s + C.s * j by ring] at h

private theorem ThreeCycle.rotate0 {R q : ℕ} (C : ThreeCycle R q) (j : ℕ) :
    C.rotate.adds0 j ↔ C.adds1 j := Iff.rfl

private theorem ThreeCycle.rotate1 {R q : ℕ} (C : ThreeCycle R q) (j : ℕ) :
    C.rotate.adds1 j ↔ C.adds2 j := Iff.rfl

private theorem ThreeCycle.rotate2 {R q : ℕ} (C : ThreeCycle R q) (j : ℕ) :
    C.rotate.adds2 j ↔ C.adds0 (j + 1) := by
  simp only [ThreeCycle.rotate, ThreeCycle.adds2, ThreeCycle.adds0]
  rw [show C.a + C.s + C.s * j = C.a + C.s * (j + 1) by ring,
    show q + 1 + 2 + 3 * j = q + 3 * (j + 1) by ring]

private theorem add_then_add {R q : ℕ} (C : ThreeCycle R q)
    (first : ∀ j, C.adds0 j) (second : ∀ j, C.adds1 j) (j : ℕ) :
    C.c + C.v * j = ((C.a + C.s * j) + (q + 3 * j) + R) + (q + 1 + 3 * j) + R := by
  have f := C.f₀ j
  have h := C.f₁ j
  have hf := first j
  have hs := second j
  change (C.a + C.s * j).gcd (q + 3 * j) = 1 at hf
  change (C.b + C.t * j).gcd (q + 1 + 3 * j) = 1 at hs
  rw [step, if_pos hf] at f
  rwa [step, if_pos hs, f] at h

private theorem three_additions_impossible {R q : ℕ} (C : ThreeCycle R q)
    (first : ∀ j, C.adds0 j) (second : ∀ j, C.adds1 j) (third : ∀ j, C.adds2 j) : False := by
  let j := q % 2
  have hm : (q + 3 * j) % 2 = 0 := by dsimp [j]; omega
  have hx : (C.a + C.s * j) % 2 = 1 := by
    by_contra h
    have hx : 2 ∣ C.a + C.s * j := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hd := Nat.dvd_gcd hx (Nat.dvd_iff_mod_eq_zero.mpr hm)
    have hf := first j
    change (C.a + C.s * j).gcd (q + 3 * j) = 1 at hf
    rw [hf] at hd
    norm_num at hd
  have hz : (C.c + C.v * j) % 2 = 0 := by
    rw [add_then_add C first second]
    omega
  have hm2 : 2 ∣ q + 2 + 3 * j := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hd := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr hz) hm2
  have ht := third j
  change (C.c + C.v * j).gcd (q + 2 + 3 * j) = 1 at ht
  rw [ht] at hd
  norm_num at hd

private theorem add_add_divide_cycle_impossible {R q : ℕ} (C : ThreeCycle R q) (hR : 4 ≤ R)
    (first : ∀ j, C.adds0 j) (second : ∀ j, C.adds1 j) (third : ∀ j, ¬ C.adds2 j) : False := by
  apply add_add_divide_three_impossible (q := q) (s := C.s) hR C.pa
  · intro j
    have f := C.f₀ j
    have hf := first j
    change (C.a + C.s * j).gcd (q + 3 * j) = 1 at hf
    rw [step, if_pos hf] at f
    simpa only [ThreeCycle.adds1, f] using second j
  · intro j
    have ht := third j
    have h := C.f₂ j
    change (C.c + C.v * j).gcd (q + 2 + 3 * j) ≠ 1 at ht
    rw [step, if_neg ht, add_then_add C first second] at h
    exact ⟨by simpa only [add_then_add C first second] using ht, h⟩

private theorem add_divide_divide_cycle_impossible {R q : ℕ} (C : ThreeCycle R q) (hR : 4 ≤ R)
    (first : ∀ j, C.adds0 j) (second : ∀ j, ¬ C.adds1 j) (third : ∀ j, ¬ C.adds2 j) : False := by
  apply add_divide_divide_three_impossible (q := q) (s := C.s) (v := C.v) hR C.pa C.pc
  · intro j
    have f := C.f₀ j
    have h := C.f₁ j
    have hf := first j
    have hs := second j
    change (C.a + C.s * j).gcd (q + 3 * j) = 1 at hf
    change (C.b + C.t * j).gcd (q + 1 + 3 * j) ≠ 1 at hs
    rw [step, if_pos hf] at f
    rw [step, if_neg hs] at h
    have shape : C.b + C.t * j = (C.a + q + R) + (C.s + 3) * j := f.trans (by ring)
    rw [shape] at h hs
    exact ⟨hs, h⟩
  · intro j
    have ht := third j
    have h := C.f₂ j
    change (C.c + C.v * j).gcd (q + 2 + 3 * j) ≠ 1 at ht
    rw [step, if_neg ht, show C.a + C.s * (j + 1) = C.a + C.s + C.s * j by ring] at h
    exact ⟨ht, h⟩

private def FixedPolicy (p : ℕ → Prop) : Prop := (∀ j, p j) ∨ ∀ j, ¬ p j

private theorem no_first_add_in_stable_cycle {R q : ℕ} (C : ThreeCycle R q) (hR : 4 ≤ R)
    (h₀ : ∀ j, C.adds0 j) (h₁ : FixedPolicy C.adds1) (h₂ : FixedPolicy C.adds2) : False := by
  rcases h₁ with ha | hd <;> rcases h₂ with hb | he
  · exact three_additions_impossible C h₀ ha hb
  · exact add_add_divide_cycle_impossible C hR h₀ ha he
  · apply add_add_divide_cycle_impossible C.rotate.rotate hR
    · intro j; simpa only [ThreeCycle.rotate0, ThreeCycle.rotate1] using hb j
    · intro j; simpa only [ThreeCycle.rotate1, ThreeCycle.rotate2] using h₀ (j + 1)
    · intro j; simpa only [ThreeCycle.rotate2, ThreeCycle.rotate0] using hd (j + 1)
  · exact add_divide_divide_cycle_impossible C hR h₀ hd he

private theorem stable_cycle_impossible {R q : ℕ} (C : ThreeCycle R q) (hR : 4 ≤ R)
    (h₀ : FixedPolicy C.adds0) (h₁ : FixedPolicy C.adds1) (h₂ : FixedPolicy C.adds2) : False := by
  rcases h₀ with h₀ | h₀
  · exact no_first_add_in_stable_cycle C hR h₀ h₁ h₂
  rcases h₁ with h₁ | h₁
  · apply no_first_add_in_stable_cycle C.rotate hR
    · intro j; simpa only [ThreeCycle.rotate0] using h₁ j
    · rcases h₂ with ha | hd
      · exact Or.inl (fun j => (C.rotate1 j).mpr (ha j))
      · exact Or.inr (fun j hj => hd j ((C.rotate1 j).mp hj))
    · exact Or.inr (fun j => by simpa only [ThreeCycle.rotate2] using h₀ (j + 1))
  rcases h₂ with h₂ | h₂
  · apply add_divide_divide_cycle_impossible C.rotate.rotate hR
    · intro j; simpa only [ThreeCycle.rotate0, ThreeCycle.rotate1] using h₂ j
    · intro j; simpa only [ThreeCycle.rotate1, ThreeCycle.rotate2] using h₀ (j + 1)
    · intro j; simpa only [ThreeCycle.rotate2, ThreeCycle.rotate0] using h₁ (j + 1)
  have f₀ := step_lt_of_gcd_ne_one (R := R) (q := q + 3 * 0)
    (a := C.a + C.s * 0) (by simpa using C.pa) (h₀ 0)
  have f₁ := step_lt_of_gcd_ne_one (R := R) (q := q + 1 + 3 * 0)
    (a := C.b + C.t * 0) (by simpa using C.pb) (h₁ 0)
  have f₂ := step_lt_of_gcd_ne_one (R := R) (q := q + 2 + 3 * 0)
    (a := C.c + C.v * 0) (by simpa using C.pc) (h₂ 0)
  rw [← C.f₀ 0] at f₀
  rw [← C.f₁ 0] at f₁
  rw [← C.f₂ 0] at f₂
  simp only [zero_add, mul_zero, add_zero, mul_one] at f₀ f₁ f₂
  omega

private def ThreeCycle.shift {R q : ℕ} (C : ThreeCycle R q) (J : ℕ) : ThreeCycle R (q + 3 * J) where
  a := C.a + C.s * J
  b := C.b + C.t * J
  c := C.c + C.v * J
  s := C.s
  t := C.t
  v := C.v
  pa := by have := C.pa; positivity
  pb := by have := C.pb; positivity
  pc := by have := C.pc; positivity
  f₀ := fun j => by
    have h := C.f₀ (J + j)
    rwa [show C.b + C.t * (J + j) = C.b + C.t * J + C.t * j by ring,
      show C.a + C.s * (J + j) = C.a + C.s * J + C.s * j by ring,
      show q + 3 * (J + j) = q + 3 * J + 3 * j by ring] at h
  f₁ := fun j => by
    have h := C.f₁ (J + j)
    rwa [show C.c + C.v * (J + j) = C.c + C.v * J + C.v * j by ring,
      show C.b + C.t * (J + j) = C.b + C.t * J + C.t * j by ring,
      show q + 1 + 3 * (J + j) = q + 3 * J + 1 + 3 * j by ring] at h
  f₂ := fun j => by
    have h := C.f₂ (J + j)
    rwa [show C.a + C.s * (J + j + 1) = C.a + C.s * J + C.s * (j + 1) by ring,
      show C.c + C.v * (J + j) = C.c + C.v * J + C.v * j by ring,
      show q + 2 + 3 * (J + j) = q + 3 * J + 2 + 3 * j by ring] at h

private theorem shifted_policy {p p' : ℕ → Prop} {N J : ℕ} (hNJ : N ≤ J)
    (hn : (∀ j ≥ N, p j) ∨ ∀ j ≥ N, ¬ p j) (he : ∀ j, p' j ↔ p (J + j)) : FixedPolicy p' := by
  rcases hn with ha | hd
  · exact Or.inl (fun j => (he j).mpr (ha _ (by omega)))
  · exact Or.inr (fun j hj => hd _ (by omega) ((he j).mp hj))

private theorem cycle_impossible {R q : ℕ} (C : ThreeCycle R q) (hR : 4 ≤ R) : False := by
  have h₂ (j : ℕ) : C.a + C.s + C.s * j = step R (q + 2 + 3 * j) (C.c + C.v * j) := by
    rw [show C.a + C.s + C.s * j = C.a + C.s * (j + 1) by ring, C.f₂]
  obtain ⟨J₀, p₀⟩ := phase_stabilizes C.pa C.f₀
  obtain ⟨J₁, p₁⟩ := phase_stabilizes C.pb C.f₁
  obtain ⟨J₂, p₂⟩ := phase_stabilizes C.pc h₂
  let J := J₀ + J₁ + J₂
  refine stable_cycle_impossible (C.shift J) hR ?_ ?_ ?_
  · refine shifted_policy (p := C.adds0) (J := J) (by dsimp [J]; omega) p₀ (fun j => ?_)
    simp only [ThreeCycle.shift, ThreeCycle.adds0]
    rw [show C.a + C.s * J + C.s * j = C.a + C.s * (J + j) by ring,
      show q + 3 * J + 3 * j = q + 3 * (J + j) by ring]
  · refine shifted_policy (p := C.adds1) (J := J) (by dsimp [J]; omega) p₁ (fun j => ?_)
    simp only [ThreeCycle.shift, ThreeCycle.adds1]
    rw [show C.b + C.t * J + C.t * j = C.b + C.t * (J + j) by ring,
      show q + 3 * J + 1 + 3 * j = q + 1 + 3 * (J + j) by ring]
  · refine shifted_policy (p := C.adds2) (J := J) (by dsimp [J]; omega) p₂ (fun j => ?_)
    simp only [ThreeCycle.shift, ThreeCycle.adds2]
    rw [show C.c + C.v * J + C.v * j = C.c + C.v * (J + j) by ring,
      show q + 3 * J + 2 + 3 * j = q + 2 + 3 * (J + j) by ring]

/-- Positive trajectories of the A262922 rule with R at least four also exclude period three. -/
theorem no_eventual_period_three (R : ℕ) (hR : 4 ≤ R) (u : ℕ → ℕ) (hu : 0 < u 0)
    (hrec : ∀ n : ℕ,
      u (n + 1) = if (u n).gcd (n + 2) = 1 then u n + (n + 2) + R
        else u n / (u n).gcd (n + 2)) :
    ¬ ∃ N : ℕ, ∀ n ≥ N, u (n + 6) + u n = 2 * u (n + 3) := by
  intro ⟨N, hN⟩
  have hr (n : ℕ) : u (n + 1) = step R (n + 2) (u n) := hrec n
  have hpos (n : ℕ) : 0 < u n := by
    induction n with
    | zero => exact hu
    | succ n ih => rw [hr]; exact step_pos _ _ ih
  let f (i j : ℕ) := u (N + i + 3 * j)
  have hd (i j : ℕ) : f i (j + 2) + f i j = 2 * f i (j + 1) := by
    dsimp [f]
    have h := hN (N + i + 3 * j) (by omega)
    convert h using 2 <;> congr 1
  obtain ⟨s, hs⟩ := affine_of_zero_second_difference (f 0) (hd 0)
  obtain ⟨t, ht⟩ := affine_of_zero_second_difference (f 1) (hd 1)
  obtain ⟨v, hv⟩ := affine_of_zero_second_difference (f 2) (hd 2)
  have fstep (i j : ℕ) : f (i + 1) j = step R (N + 2 + i + 3 * j) (f i j) := by
    dsimp [f]
    have h := hr (N + i + 3 * j)
    rwa [show N + i + 3 * j + 1 = N + (i + 1) + 3 * j by omega,
      show N + i + 3 * j + 2 = N + 2 + i + 3 * j by omega] at h
  have fstep₂ (j : ℕ) : f 0 (j + 1) = step R (N + 2 + 2 + 3 * j) (f 2 j) := by
    have he : f 0 (j + 1) = f 3 j := by dsimp [f]; congr 1; omega
    exact he.trans (fstep 2 j)
  let C : ThreeCycle R (N + 2) :=
    { a := f 0 0, b := f 1 0, c := f 2 0, s := s, t := t, v := v
      pa := hpos _, pb := hpos _, pc := hpos _
      f₀ := fun j => by simpa only [hs j, ht j, add_zero] using fstep 0 j
      f₁ := fun j => by simpa only [ht j, hv j] using fstep 1 j
      f₂ := fun j => by simpa only [hs (j + 1), hv j] using fstep₂ j }
  exact cycle_impossible C hR

end GcdRecurrencePeriods
