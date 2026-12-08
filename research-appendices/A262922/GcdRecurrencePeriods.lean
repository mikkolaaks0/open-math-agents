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

private theorem phase_stabilizes {R a b s t q : ℕ} (ha : 0 < a)
    (h : ∀ j, b + t * j = step R (q + 2 * j) (a + s * j)) :
    ∃ J : ℕ, (∀ j ≥ J, (a + s * j).gcd (q + 2 * j) = 1) ∨
      (∀ j ≥ J, (a + s * j).gcd (q + 2 * j) ≠ 1) := by
  have he (j : ℕ) :
      b + t * j = (a + q + R) + (s + 2) * j ↔ (a + s * j).gcd (q + 2 * j) = 1 := by
    rw [h j, show a + q + R + (s + 2) * j = (a + s * j) + (q + 2 * j) + R by ring]
    exact step_eq_add_iff (by positivity)
  obtain ⟨J, hJ | hJ⟩ := equal_affine_stabilizes b (a + q + R) t (s + 2)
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

end GcdRecurrencePeriods
