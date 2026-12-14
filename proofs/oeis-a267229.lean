import OMAStatements.S_oeis_a267229

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a267229.lean (via LTS Wiki)
open PowerSeries Fintype

namespace P1A267229

open OMA.S_oeis_a267229

theorem ok_cc (x y : ℕ) (t : List ℕ) :
    ok (x :: y :: t) = if x = y then t.all (fun c => decide (c < x)) else ok (y :: t) := by
  rw [ok.eq_1]

theorem ok_one (x : ℕ) : ok [x] = true := by
  simp [ok]

theorem hL (m : ℕ) (x : Fin (m + 1) → Fin 6) :
    List.ofFn (fun i => ((x i : Fin 6) : ℕ)) =
      ((x 0 : Fin 6) : ℕ) :: List.ofFn (fun i => ((Fin.tail x i : Fin 6) : ℕ)) :=
  List.ofFn_succ

theorem consSplit (m : ℕ) (P : List ℕ → Bool) :
    (∑ x : Fin (m + 1) → Fin 6,
        if P (List.ofFn (fun i => ((x i : Fin 6) : ℕ))) = true then (1 : ℕ) else 0) =
      ∑ v : Fin 6, ∑ t : Fin m → Fin 6,
        if P ((v : ℕ) :: List.ofFn (fun i => ((t i : Fin 6) : ℕ))) = true then (1 : ℕ) else 0 := by
  have h1 := sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 6)).symm
    (fun x : Fin (m + 1) → Fin 6 =>
      if P (List.ofFn (fun i => ((x i : Fin 6) : ℕ))) = true then (1 : ℕ) else 0)
    (fun p : Fin 6 × (Fin m → Fin 6) =>
      if P ((p.1 : ℕ) :: List.ofFn (fun i => ((p.2 i : Fin 6) : ℕ))) = true then (1 : ℕ) else 0)
    (fun x => congrArg (fun l => if P l = true then (1 : ℕ) else 0) (hL m x))
  exact h1.trans (sum_prod_type _)

theorem hB (v : ℕ) (m : ℕ) : (∑ s : Fin m → Fin 6,
    if (List.ofFn (fun i => ((s i : Fin 6) : ℕ))).all (fun c => decide (c < v)) = true
      then (1 : ℕ) else 0) =
    (∑ u : Fin 6, if (u : ℕ) < v then (1 : ℕ) else 0) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, sum_unique, List.ofFn_zero, List.all_nil,
      if_pos (show true = true from rfl)]
  | succ m ih =>
    rw [consSplit m (fun l => l.all (fun c => decide (c < v)))]
    have hpt : ∀ (u : Fin 6) (t : Fin m → Fin 6),
        (if (((u : ℕ) :: List.ofFn (fun i => ((t i : Fin 6) : ℕ))).all
          (fun c => decide (c < v))) = true then (1 : ℕ) else 0) =
        (if (u : ℕ) < v then (1 : ℕ) else 0) *
          (if (List.ofFn (fun i => ((t i : Fin 6) : ℕ))).all (fun c => decide (c < v)) = true
            then (1 : ℕ) else 0) := by
      intro u t
      rw [ite_zero_mul_ite_zero, one_mul]
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
    simp only [hpt, ← Finset.mul_sum]
    rw [ih, ← Finset.sum_mul]
    ring

end P1A267229

set_option maxHeartbeats 1800000 in
open OMA.S_oeis_a267229 P1A267229 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267229.main := by
  obtain ⟨B, hBd⟩ : ∃ B : ℕ → Fin 6 → ℕ, ∀ m v, B m v = ∑ s : Fin m → Fin 6,
      (if (List.ofFn (fun i => ((s i : Fin 6) : ℕ))).all (fun c => decide (c < (v : ℕ))) = true
        then (1 : ℕ) else 0) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨V, hVd⟩ : ∃ V : ℕ → Fin 6 → ℕ, ∀ m v, V m v = ∑ t : Fin m → Fin 6,
      (if ok ((v : ℕ) :: List.ofFn (fun i => ((t i : Fin 6) : ℕ))) = true then (1 : ℕ) else 0) :=
    ⟨_, fun _ _ => rfl⟩
  have hV0 : ∀ v, V 0 v = 1 := by
    intro v
    rw [hVd, sum_unique, List.ofFn_zero, if_pos (ok_one (v : ℕ))]
  have hV1 : ∀ m v, V (m + 1) v = ∑ u : Fin 6, (if v = u then B m v else V m u) := by
    intro m v
    rw [hVd, consSplit m (fun l => ok ((v : ℕ) :: l))]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases h : v = u
    · rw [if_pos h, hBd]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [ok_cc, if_pos (show (v : ℕ) = (u : ℕ) from congrArg Fin.val h)]
    · rw [if_neg h, hVd]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [ok_cc, if_neg (show ¬ ((v : ℕ) = (u : ℕ)) from fun h' => h (Fin.ext h'))]
  have hA : ∀ m, ∑ v : Fin 6, V (m + 1) v = 5 * ∑ v : Fin 6, V m v + ∑ v : Fin 6, B m v := by
    intro m
    -- Group by the second entry u. Exactly one first entry repeats it.
    simp_rw [hV1 m]
    rw [Finset.sum_comm]
    have first (u : Fin 6) :
        (∑ v : Fin 6, if v = u then B m v else V m u) = 5 * V m u + B m u := by
      rw [Finset.sum_ite, Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.sum_singleton]
      simp only [← ne_eq, Finset.filter_ne', Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      exact add_comm _ _
    simp_rw [first]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hBs : ∀ m, ∑ v : Fin 6, B m v = 0 ^ m + 1 + 2 ^ m + 3 ^ m + 4 ^ m + 5 ^ m := by
    intro m
    have choices : ∀ v : Fin 6,
        (∑ u : Fin 6, if (u : ℕ) < (v : ℕ) then (1 : ℕ) else 0) = (v : ℕ) := by
      intro v
      rw [Fin.sum_univ_six]
      fin_cases v <;> decide
    have countB (v : Fin 6) : B m v = (v : ℕ) ^ m := by rw [hBd, hB, choices]
    rw [Fin.sum_univ_six]
    simp only [countB]
    change 0 ^ m + 1 ^ m + 2 ^ m + 3 ^ m + 4 ^ m + 5 ^ m = _
    rw [one_pow]
  have hAa : ∀ m, a (m + 1) = ∑ v : Fin 6, V m v := by
    intro m
    unfold a
    rw [Finset.card_filter, consSplit m ok]
    exact Finset.sum_congr rfl (fun v _ => (hVd m v).symm)
  have a1 : a (0 + 1) = 6 := by
    have h := hAa 0
    rw [Fin.sum_univ_six, hV0, hV0, hV0, hV0, hV0, hV0] at h
    exact h
  have hrec : ∀ m, a (m + 1 + 1) = 5 * a (m + 1) + (0 ^ m + 1 + 2 ^ m + 3 ^ m + 4 ^ m + 5 ^ m) := by
    intro m
    rw [hAa (m + 1), hA m, hBs m, hAa m]
  have hq : ∀ m : ℕ, (a (m + 1 + 1) : ℚ) = (-5 * (15 + 5 * 2 ^ (m + 3) + 10 * 3 ^ (m + 2) + 15 * 4 ^ (m + 2) - 97 * 5 ^ (m + 2)) + 12 * 5 ^ (m + 2) * ((m : ℚ) + 2)) / 300 := by
    intro m
    induction m with
    | zero =>
      have hc : (a (0 + 1 + 1) : ℚ) = 5 * (a (0 + 1) : ℚ) + ((0 : ℚ) ^ 0 + 1 + 2 ^ 0 + 3 ^ 0 + 4 ^ 0 + 5 ^ 0) := by
        exact_mod_cast hrec 0
      rw [hc, a1]
      norm_num
    | succ k ih =>
      have hc : (a (k + 1 + 1 + 1) : ℚ) = 5 * (a (k + 1 + 1) : ℚ) + ((0 : ℚ) ^ (k + 1) + 1 + 2 ^ (k + 1) + 3 ^ (k + 1) + 4 ^ (k + 1) + 5 ^ (k + 1)) := by
        exact_mod_cast hrec (k + 1)
      rw [hc, ih, (zero_pow (by omega : k + 1 ≠ 0) : (0 : ℚ) ^ (k + 1) = 0)]
      push_cast
      ring
  refine ⟨?_, ?_⟩
  · -- Sum the first-order recurrence using one geometric series per letter.
    let G : ℚ → ℚ⟦X⟧ := fun r => mk (fun n => r ^ n)
    have geom (r : ℚ) : G r * (1 - C r * X) = 1 := by
      ext (_ | n) <;> simp [G, mul_sub, ← mul_assoc, pow_succ]
    have gen : mk (fun n => (a (n + 1) : ℚ)) * (1 - C (R := ℚ) 5 * X) =
        C (R := ℚ) 6 + (G 0 + G 1 + G 2 + G 3 + G 4 + G 5) * X := by
      ext (_ | m)
      · simp [mul_sub, ← mul_assoc, a1]
      · have hc : (a (m + 1 + 1) : ℚ) = 5 * (a (m + 1) : ℚ) + (0 ^ m + 1 + 2 ^ m + 3 ^ m + 4 ^ m + 5 ^ m) := by
          exact_mod_cast hrec m
        simp only [G, mul_sub, mul_one, ← mul_assoc, map_sub, map_add, coeff_succ_mul_X,
          coeff_mul_C, coeff_mk, coeff_succ_C, zero_add, one_pow, hc]
        ring
    have g0 := geom 0
    have g1 := geom 1
    have g2 := geom 2
    have g3 := geom 3
    have g4 := geom 4
    have g5 := geom 5
    simp only [map_one, map_ofNat, map_zero, zero_mul, sub_zero] at gen g0 g1 g2 g3 g4 g5
    linear_combination
      X * (1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 5 * X) * gen +
      X ^ 2 * (1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 5 * X) * g0 +
      X ^ 2 * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 5 * X) * g1 +
      X ^ 2 * (1 - X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 5 * X) * g2 +
      X ^ 2 * (1 - X) * (1 - 2 * X) * (1 - 4 * X) * (1 - 5 * X) * g3 +
      X ^ 2 * (1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 5 * X) * g4 +
      X ^ 2 * (1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * g5
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
    rw [hq m]
    push_cast
    ring
