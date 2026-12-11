import OMAReductions.R_oeis_a246795_R1

namespace A246795Small

open OMA.S_oeis_a246795 A246795Crossing

private noncomputable def endpoint (j : ℕ) : ℝ :=
  (nthPrime j : ℝ) ^ (1 + 1 / (j : ℝ))

private def table (i : ℕ) : ℕ := [
    0, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
    149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211
  ].getD i 0

private def gap (i : ℕ) := table (i+1)-table i

private def offset (i : ℕ) := if i=24 ∨ i=30 then 2 else 1

private def prior (i : ℕ) : ℕ :=
  if 30 < i then 30 else if 24 < i then 24 else if 9 < i then 9
  else if 4 < i then 4 else if 2 < i then 2 else 1

private def trial (n : ℕ) : Prop :=
  2 ≤ n ∧ ((List.range 15).all fun d => decide (2 ≤ d → d < n → ¬ d ∣ n)) = true

private instance (n : ℕ) : Decidable (trial n) :=
  inferInstanceAs (Decidable (2 ≤ n ∧
    ((List.range 15).all fun d => decide (2 ≤ d → d < n → ¬ d ∣ n)) = true))

private theorem prime_iff_trial {n : ℕ} (hn : n < 225) : n.Prime ↔ trial n := by
  constructor
  · intro hp
    refine ⟨hp.two_le, List.all_eq_true.mpr (fun d _ => ?_)⟩
    simp only [decide_eq_true_eq]
    intro hd hlt hdiv
    rcases (Nat.dvd_prime hp).1 hdiv with h | h <;> omega
  · rintro ⟨h,hh⟩
    apply Nat.prime_def_le_sqrt.2
    refine ⟨h,fun d hd hds => ?_⟩
    have hs : n.sqrt < 15 := Nat.sqrt_lt.2 (by omega)
    have hs' : n.sqrt < n := Nat.sqrt_lt_self (by omega)
    have htest := List.all_eq_true.mp hh d (List.mem_range.mpr (by omega))
    exact (of_decide_eq_true htest) hd (by omega)

private theorem counts {n : ℕ} (hn : n ≤ 225) : Nat.count Nat.Prime n = Nat.count trial n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.count_succ, ih (by omega), prime_iff_trial (by omega : n<225)]

set_option maxRecDepth 10000 in
private theorem entered_primes : ∀ i : Fin 48, 1 ≤ i.val →
    table i.val < 225 ∧ trial (table i.val) := by
  decide +kernel

-- Disjoint short intervals count each integer through 210 only once.
set_option maxRecDepth 10000 in
private theorem adjacent : ∀ i : Fin 47, 1 ≤ i.val →
    table i.val < table (i.val+1) ∧
      Nat.count (fun t => trial (table i.val+t)) (table (i.val+1)-table i.val) = 1 := by
  decide +kernel

private theorem rank (i : ℕ) (hi : i+1 < 48) :
    Nat.count trial (table (i+1)) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    obtain ⟨hlt,hc⟩ := adjacent ⟨i+1,by omega⟩ (Nat.succ_pos i)
    change table (i+1) < table (i+2) at hlt
    change Nat.count (fun t => trial (table (i+1)+t)) (table (i+2)-table (i+1)) = 1 at hc
    have h := Nat.count_add trial (table (i+1)) (table (i+2)-table (i+1))
    rw [show table (i+1)+(table (i+2)-table (i+1)) = table (i+2) by omega,
      hc, ih (by omega)] at h
    exact h

private theorem prime_eq_table {i : ℕ} (hi : 1 ≤ i) (hmax : i < 48) :
    nthPrime i = table i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  obtain ⟨hb,ht⟩ := entered_primes ⟨j+1,hmax⟩ hi
  have hp : (table (j+1)).Prime := (prime_iff_trial hb).2 ht
  change Nat.nth Nat.Prime (j+1-1) = table (j+1)
  calc
    Nat.nth Nat.Prime (j+1-1) = Nat.nth Nat.Prime (Nat.count Nat.Prime (table (j+1))) := by
      rw [Nat.add_sub_cancel,counts hb.le,rank j hmax]
    _ = table (j+1) := Nat.nth_count hp

set_option maxRecDepth 10000 in
private theorem record_table : ∀ i : Fin 47, 2 ≤ i.val →
    (1 ≤ prior i.val ∧ prior i.val < i.val ∧ gap i.val ≤ gap (prior i.val)) ∨
    let m := offset i.val
    let k := i.val-m
    1 ≤ m ∧ m < i.val ∧
      table i.val ^ k < table k ^ (k+1) ∧ table k ^ (k+1) ≤ table (i.val+1) ^ k := by
  decide +kernel

private theorem pow_endpoint {j : ℕ} (hj : 1 ≤ j) :
    (endpoint j)^j = (nthPrime j : ℝ)^(j+1) := by
  have hj0 : (j:ℝ) ≠ 0 := by exact_mod_cast (show j≠0 by omega)
  have hp : (0:ℝ) ≤ nthPrime j := by positivity
  change ((nthPrime j : ℝ)^(1+1/(j:ℝ)))^j = _
  -- The same real-power conversion appears in PrimeRecordR3Prefix.val_of_powers,
  -- upstream reductions/oeis-a246780.R3.lean, blob db5aad6d.
  rw [← Real.rpow_natCast ((nthPrime j : ℝ)^(1+1/(j:ℝ))) j, ← Real.rpow_mul hp,
    add_mul,one_mul,one_div_mul_cancel hj0,← Nat.cast_add_one,Real.rpow_natCast]

theorem small_records : OMA.R_oeis_a246795_R1.H1 := by
  intro N hrec hnot hbound
  have hN : 2 ≤ N := by have := hrec.1; omega
  have below : N < 47 := by
    by_contra! h
    have hlt : nthPrime 47 ≤ nthPrime N :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : 47-1 ≤ N-1)
    rw [prime_eq_table (by decide : 1 ≤ 47) (by decide : 47 < 48)] at hlt
    have h47 : table 47 = 211 := by decide
    omega
  have hr : ∀ j : Fin 47, 1 ≤ j.val → j.val < N → gap j.val < gap N := by
    intro j hpos hlt
    have h := hrec.2 j.val hpos hlt
    change table (j.val+1) - table j.val < table (N+1) - table N
    rwa [prime_eq_table (i:=j.val+1) (by omega) (by omega),
      prime_eq_table hpos (by omega),prime_eq_table (i:=N+1) (by omega) (by omega),
      prime_eq_table (i:=N) (by omega) (by omega)] at h
  rcases record_table ⟨N,below⟩ hN with ⟨hpos,hlt,hgap⟩ | ⟨hm,hmN,hlo,hhi⟩
  · change prior N < N at hlt
    exact (not_lt_of_ge hgap (hr ⟨prior N,hlt.trans below⟩ hpos hlt)).elim
  change 1 ≤ offset N at hm
  change offset N < N at hmN
  let k := N-offset N
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkN : k ≤ N := Nat.sub_le _ _
  have hlo' : nthPrime N ^ k < nthPrime k ^ (k+1) := by
    rwa [prime_eq_table (i:=N) (by omega) (by omega),prime_eq_table hk (by omega)]
  have hhi' : nthPrime k ^ (k+1) ≤ nthPrime (N+1) ^ k := by
    rwa [prime_eq_table (i:=N+1) (by omega) (by omega),prime_eq_table hk (by omega)]
  have he := pow_endpoint hk
  have h0 : 0 ≤ endpoint k := by unfold endpoint; positivity
  have hkn : k ≠ 0 := by omega
  have hl : (nthPrime N : ℝ) < endpoint k := by
    apply (pow_lt_pow_iff_left₀ (by positivity : (0:ℝ) ≤ nthPrime N) h0 hkn).1
    rw [he]
    exact_mod_cast hlo'
  have hu : endpoint k ≤ (nthPrime (N+1) : ℝ) := by
    by_contra! h
    have h' := (pow_lt_pow_iff_left₀ (by positivity : (0:ℝ) ≤ nthPrime (N+1)) h0 hkn).2 h
    rw [he] at h'
    exact (not_lt_of_ge hhi') (by exact_mod_cast h')
  have hw := (count_window_iff hk hkN).2 ⟨hl,hu⟩
  refine ⟨offset N,hm,hmN,?_⟩
  change A182134 k = offset N
  rw [hw]
  dsimp [k]
  omega

end A246795Small

theorem OMA.solution : OMA.R_oeis_a246795_R1.H1 := A246795Small.small_records
