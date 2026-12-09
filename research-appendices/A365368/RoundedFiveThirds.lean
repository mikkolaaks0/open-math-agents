import Mathlib

namespace RoundedFiveThirds

/-- Nearest-integer rounding of five thirds times a natural number. -/
def step (x : ℕ) : ℕ := (5 * x + 1) / 3

def orbit (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => step (orbit n k)

/-- The iteration in OEIS A365368. -/
def rationalOrbit (n : ℕ) : ℕ → ℚ
  | 0 => n
  | k + 1 => (5 / 3 : ℚ) * round (rationalOrbit n k)

theorem round_scaled (n : ℕ) : round ((5 / 3 : ℚ) * n) = (step n : ℤ) := by
  unfold step
  rw [round_eq, Int.floor_eq_iff]
  have hl : 3 * ((5 * n + 1) / 3) ≤ 5 * n + 1 := by omega
  have hu : 5 * n + 1 ≤ 3 * ((5 * n + 1) / 3) + 2 := by omega
  have hlq : (3 : ℚ) * (((5 * n + 1) / 3 : ℕ) : ℚ) ≤ 5 * (n : ℚ) + 1 := by
    exact_mod_cast hl
  have huq : (5 : ℚ) * (n : ℚ) + 1 ≤ 3 * (((5 * n + 1) / 3 : ℕ) : ℚ) + 2 := by
    exact_mod_cast hu
  simp only [Int.cast_natCast]
  constructor <;> linarith only [hlq, huq]

theorem round_rationalOrbit (n k : ℕ) : round (rationalOrbit n k) = (orbit n k : ℤ) := by
  induction k with
  | zero => simp [rationalOrbit, orbit]
  | succ k ih =>
    rw [rationalOrbit, ih, Int.cast_natCast, round_scaled]
    rfl

theorem rationalOrbit_succ (n k : ℕ) :
    rationalOrbit n (k + 1) = (5 / 3 : ℚ) * (orbit n k : ℚ) := by
  rw [rationalOrbit, round_rationalOrbit, Int.cast_natCast]

theorem step_increases {x : ℕ} (hx : 0 < x) : x < step x := by
  unfold step
  omega

theorem orbit_ge (n k : ℕ) : n ≤ orbit n k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    by_cases hz : orbit n k = 0
    · have : n = 0 := by omega
      simp [this]
    · exact ih.trans (step_increases (Nat.pos_of_ne_zero hz)).le

theorem return_if_zero_residue {n : ℕ} (hn : 0 < n) (k : ℕ) (hz : 3 ∣ orbit n k) :
    ∃ m : ℤ, rationalOrbit n (k + 1) = (m : ℚ) ∧ (n : ℤ) < m := by
  obtain ⟨q, hq⟩ := hz
  refine ⟨(5 * q : ℤ), ?_, ?_⟩
  · rw [rationalOrbit_succ, hq]
    push_cast
    ring
  · have := orbit_ge n k
    omega

theorem zero_residue_of_integer {n k : ℕ} {m : ℤ}
    (hm : rationalOrbit n (k + 1) = (m : ℚ)) : orbit n k % 3 = 0 := by
  rw [rationalOrbit_succ] at hm
  have hr : (5 : ℚ) * (orbit n k : ℚ) = 3 * (m : ℚ) := by linarith only [hm]
  have hi : (5 : ℤ) * (orbit n k : ℤ) = 3 * m := by exact_mod_cast hr
  omega

theorem step_shift (n q : ℕ) : step (n + 3 * q) = step n + 5 * q := by
  unfold step
  omega

/-- Lifting a starting residue by a multiple of `3^(k+j)` shifts its `k`th iterate
by exactly the corresponding multiple of `5^k * 3^j`. -/
theorem orbit_shift (n q k j : ℕ) :
    orbit (n + 3 ^ (k + j) * q) k = orbit n k + 5 ^ k * 3 ^ j * q := by
  induction k generalizing j with
  | zero => simp [orbit]
  | succ k ih =>
    rw [orbit, orbit, show k + 1 + j = k + (j + 1) by omega, ih, pow_succ 3 j]
    rw [show 5 ^ k * (3 ^ j * 3) * q = 3 * (5 ^ k * 3 ^ j * q) by ring, step_shift]
    rw [pow_succ 5 k]
    ring

/-- An initial value avoids an integer return during the first `k` rational steps. -/
def Bad (n k : ℕ) : Prop := ∀ j < k, orbit n j % 3 ≠ 0

instance (n k : ℕ) : Decidable (Bad n k) :=
  decidable_of_iff (∀ j : Fin k, orbit n j.val % 3 ≠ 0)
    ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.isLt⟩

theorem bad_succ {n k : ℕ} : Bad n (k + 1) ↔ Bad n k ∧ orbit n k % 3 ≠ 0 := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
  · rintro ⟨h, hk⟩ j hj
    by_cases hEq : j = k
    · simpa only [hEq] using hk
    · exact h j (by omega)

theorem bad_shift (n q k : ℕ) : Bad (n + 3 ^ k * q) k ↔ Bad n k := by
  have he (j : ℕ) (hj : j < k) :
      orbit (n + 3 ^ k * q) j % 3 = orbit n j % 3 := by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, k = j + (d + 1) := ⟨k - (j + 1), by omega⟩
    rw [hd, orbit_shift, pow_succ 3 d]
    rw [show 5 ^ j * (3 ^ d * 3) * q = 3 * (5 ^ j * 3 ^ d * q) by ring]
    omega
  exact ⟨fun h j hj => he j hj ▸ h j hj, fun h j hj => (he j hj).symm ▸ h j hj⟩

theorem power_five_mod_three (k : ℕ) : 5 ^ k % 3 = 1 ∨ 5 ^ k % 3 = 2 := by
  induction k with
  | zero => exact Or.inl (by decide)
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> simp [h]

/-- The residues modulo three to the power `k` with no return in `k` steps. -/
def survivors (k : ℕ) : Finset ℕ := (Finset.range (3 ^ k)).filter fun n => Bad n k

private def lifts (n k : ℕ) : Finset ℕ :=
  (Finset.range 3).filter fun d =>
    (orbit n k % 3 + (5 ^ k % 3 * (d % 3)) % 3) % 3 ≠ 0

private theorem mem_lifts (n k d : ℕ) :
    d ∈ lifts n k ↔ d < 3 ∧ (orbit n k + 5 ^ k * d) % 3 ≠ 0 := by
  rw [lifts, Finset.mem_filter, Finset.mem_range]
  conv_rhs => rw [Nat.add_mod, Nat.mul_mod]

private theorem card_lifts (n k : ℕ) : (lifts n k).card = 2 := by
  have hr : orbit n k % 3 = 0 ∨ orbit n k % 3 = 1 ∨ orbit n k % 3 = 2 := by omega
  rcases hr with h | h | h <;> rcases power_five_mod_three k with h5 | h5 <;>
    unfold lifts <;> rw [h, h5] <;> decide

private theorem mem_survivors (n k : ℕ) : n ∈ survivors k ↔ n < 3 ^ k ∧ Bad n k := by
  simp [survivors]

private def joined (k : ℕ) (z : Σ _ : ℕ, ℕ) : ℕ := z.1 + 3 ^ k * z.2

private theorem joined_mem {n k d : ℕ} (hn : n ∈ survivors k) (hd : d ∈ lifts n k) :
    n + 3 ^ k * d ∈ survivors (k + 1) := by
  obtain ⟨hb, ha⟩ := (mem_survivors _ _).mp hn
  obtain ⟨hd, hmod⟩ := (mem_lifts _ _ _).mp hd
  apply (mem_survivors _ _).mpr
  constructor
  · rw [pow_succ]
    calc
      n + 3 ^ k * d < 3 ^ k * (d + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ 3 ^ k * 3 := Nat.mul_le_mul_left _ (by omega)
  · rw [bad_succ, bad_shift]
    refine ⟨ha, ?_⟩
    have he : orbit (n + 3 ^ k * d) k = orbit n k + 5 ^ k * d := by
      simpa using orbit_shift n d k 0
    rw [he]
    exact hmod

private theorem survivors_succ (k : ℕ) :
    ((survivors k).sigma (fun n => lifts n k)).image (joined k) = survivors (k + 1) := by
  ext z
  constructor
  · intro hm
    obtain ⟨⟨n,d⟩, hnd, rfl⟩ := Finset.mem_image.mp hm
    exact joined_mem (Finset.mem_sigma.mp hnd).1 (Finset.mem_sigma.mp hnd).2
  · intro hz
    obtain ⟨hz, hb⟩ := (mem_survivors _ _).mp hz
    let M := 3 ^ k
    let n := z % M
    let d := z / M
    have hM : 0 < M := by dsimp [M]; positivity
    have hnd : n + 3 ^ k * d = z := Nat.mod_add_div z M
    have hd : d < 3 := (Nat.div_lt_iff_lt_mul hM).mpr (by simpa [M, pow_succ, Nat.mul_comm] using hz)
    have hb' : Bad (n + 3 ^ k * d) (k + 1) := hnd.symm ▸ hb
    rw [bad_succ, bad_shift] at hb'
    have hh : orbit (n + 3 ^ k * d) k = orbit n k + 5 ^ k * d := by
      simpa using orbit_shift n d k 0
    refine Finset.mem_image.mpr ⟨⟨n,d⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, hnd⟩
    · exact (mem_survivors _ _).mpr ⟨Nat.mod_lt _ hM, hb'.1⟩
    · exact (mem_lifts _ _ _).mpr ⟨hd, hh ▸ hb'.2⟩

private theorem joined_injective (k : ℕ) :
    Set.InjOn (joined k) ↑((survivors k).sigma (fun n => lifts n k)) := by
  rintro ⟨a,c⟩ ha ⟨b,d⟩ hb h
  have ha' := (mem_survivors a k).mp (Finset.mem_sigma.mp ha).1
  have hb' := (mem_survivors b k).mp (Finset.mem_sigma.mp hb).1
  change a + 3 ^ k * c = b + 3 ^ k * d at h
  have hr := congrArg (fun z => z % (3 ^ k)) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha'.1, Nat.mod_eq_of_lt hb'.1] at hr
  subst b
  have h' := Nat.add_left_cancel h
  have hPos : 0 < (3 : ℕ) ^ k := by positivity
  have he := Nat.eq_of_mul_eq_mul_left hPos h'
  subst d
  rfl

theorem survivors_card (k : ℕ) : (survivors k).card = 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [← survivors_succ, Finset.card_image_of_injOn (joined_injective k), Finset.card_sigma]
    rw [Finset.sum_const_nat (fun n _ => card_lifts n k), ih, pow_succ]

theorem block_bad_iff (n k : ℕ) : Bad n k ↔ n % (3 ^ k) ∈ survivors k := by
  rw [mem_survivors]
  have hlt : n % (3 ^ k) < 3 ^ k := Nat.mod_lt _ (by positivity)
  rw [and_iff_right hlt]
  simpa only [Nat.mod_add_div] using bad_shift (n % (3 ^ k)) (n / (3 ^ k)) k

/-- The signed carry in one rounded step. It is zero precisely at a return. -/
def carry (n k : ℕ) : ℤ := 3 * (orbit n (k + 1) : ℤ) - 5 * (orbit n k : ℤ)

private theorem orbit_mono (k : ℕ) : Monotone fun n => orbit n k := by
  induction k with
  | zero => intro a b hab; exact hab
  | succ k ih =>
    intro a b hab
    have h := ih hab
    change orbit a k ≤ orbit b k at h
    simp only [orbit, step]
    omega

theorem carry_zero_iff (n k : ℕ) : carry n k = 0 ↔ orbit n k % 3 = 0 := by
  unfold carry
  simp only [orbit, step]
  omega

theorem carry_range (n k : ℕ) : -1 ≤ carry n k ∧ carry n k ≤ 1 := by
  unfold carry
  simp only [orbit, step]
  omega

private theorem carry_difference {a b k : ℕ} (h : a ≤ b)
    (hc : ∀ j < k, carry a j = carry b j) :
    3 ^ k * (orbit b k - orbit a k) = 5 ^ k * (b - a) := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    have h' := ih (fun j hj => hc j (by omega))
    have hck := hc k (by omega)
    unfold carry at hck
    have h₀ := orbit_mono k h
    have h₁ := orbit_mono (k + 1) h
    have e : 3 * (orbit b (k + 1) - orbit a (k + 1)) =
        5 * (orbit b k - orbit a k) := by omega
    rw [pow_succ 3 k, pow_succ 5 k]
    calc
      _ = 3 ^ k * (3 * (orbit b (k + 1) - orbit a (k + 1))) := by ring
      _ = 5 * (3 ^ k * (orbit b k - orbit a k)) := by rw [e]; ring
      _ = _ := by rw [h']; ring

theorem same_carries_dvd {a b k : ℕ} (h : a ≤ b)
    (hc : ∀ j < k, carry a j = carry b j) : 3 ^ k ∣ b - a := by
  have hcop := ((show Nat.Coprime 3 5 from by decide).pow_left k).pow_right k
  exact hcop.dvd_of_dvd_mul_left ⟨_, (carry_difference h hc).symm⟩

private theorem less_pow_three (n : ℕ) : n < (3 : ℕ) ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

theorem carries_determine_start {a b : ℕ} (hc : ∀ k, carry a k = carry b k) : a = b := by
  have aux {x y : ℕ} (hxy : x ≤ y) (hh : ∀ k, carry x k = carry y k) : x = y := by
    have hd := same_carries_dvd (k := y - x) hxy (fun k _ => hh k)
    have hz := Nat.eq_zero_of_dvd_of_lt hd (less_pow_three (y - x))
    omega
  rcases Nat.le_total a b with h | h
  · exact aux h hc
  · exact (aux h (fun k => (hc k).symm)).symm

private theorem orbit_iterate (n i j : ℕ) : orbit (orbit n i) j = orbit n (i + j) := by
  induction j with
  | zero => rfl
  | succ j ih => change step (orbit (orbit n i) j) = step (orbit n (i + j)); rw [ih]

private theorem carry_iterate (n i j : ℕ) : carry (orbit n i) j = carry n (i + j) := by
  simp only [carry, orbit_iterate, Nat.add_assoc]

/-- A positive starting value cannot have an eventually periodic signed carry sequence. -/
theorem no_eventual_periodic_carry {n : ℕ} (hn : 0 < n) {p : ℕ} (hp : 0 < p) :
    ¬ ∃ N : ℕ, ∀ t ≥ N, carry n (t + p) = carry n t := by
  rintro ⟨N, hN⟩
  have hmono : StrictMono (orbit n) := strictMono_nat_of_lt_succ fun i =>
    step_increases (lt_of_lt_of_le hn (orbit_ge n i))
  have h := carries_determine_start (a := orbit n N) (b := orbit n (N + p)) fun j => by
    rw [carry_iterate, carry_iterate, show N + p + j = N + j + p by omega]
    exact (hN (N + j) (by omega)).symm
  exact (ne_of_lt (hmono (show N < N + p by omega))) h

/-- Check all starts in `r + m ℕ` up to `B`. The three children refine that
congruence class by one ternary digit; `v` is its representative's current orbit value. -/
def verifyTree (B r m p v : ℕ) : ℕ → Bool
  | 0 => decide (B < r)
  | fuel + 1 => decide (B < r) || (List.range 3).all fun d =>
      let updated := v + p * d
      updated % 3 == 0 || verifyTree B (r + m * d) (3 * m) (5 * p) (step updated) fuel

theorem verifyTree_sound {B : ℕ} (fuel : ℕ) {r k q : ℕ}
    (h : verifyTree B r (3 ^ k) (5 ^ k) (orbit r k) fuel = true)
    (hb : r + 3 ^ k * q ≤ B) :
    ∃ j : ℕ, k ≤ j ∧ j < k + fuel ∧ orbit (r + 3 ^ k * q) j % 3 = 0 := by
  induction fuel generalizing r k q with
  | zero =>
    simp only [verifyTree, decide_eq_true_eq] at h
    omega
  | succ fuel ih =>
    let d := q % 3
    let w := q / 3
    let y := r + 3 ^ k * d
    have hd : d < 3 := Nat.mod_lt _ (by decide)
    have hsplit : r + 3 ^ k * q = y + 3 ^ (k + 1) * w := by
      have hq : q = d + 3 * w := (Nat.mod_add_div q 3).symm
      calc
        _ = r + 3 ^ k * (d + 3 * w) := congrArg (fun t => r + 3 ^ k * t) hq
        _ = _ := by dsimp [y]; rw [pow_succ]; ring
    have hval : orbit y k = orbit r k + 5 ^ k * d := by
      simpa [y] using orbit_shift r d k 0
    have hn : ¬ B < r := by omega
    simp only [verifyTree, decide_eq_false hn, Bool.false_or] at h
    have hc := List.all_eq_true.mp h d (List.mem_range.mpr hd)
    change ((orbit r k + 5 ^ k * d) % 3 == 0 ||
      verifyTree B y (3 * 3 ^ k) (5 * 5 ^ k) (step (orbit r k + 5 ^ k * d)) fuel) = true at hc
    rw [← hval] at hc
    rw [Bool.or_eq_true] at hc
    rcases hc with h0 | hnext
    · have hp : orbit y k % 3 = 0 := by simpa only [beq_iff_eq] using h0
      refine ⟨k, le_rfl, by omega, ?_⟩
      rw [hsplit, orbit_shift y w k 1]
      simp only [pow_one] at *
      rw [show 5 ^ k * 3 * w = 3 * (5 ^ k * w) by ring]
      omega
    · have hnext' : verifyTree B y (3 ^ (k + 1)) (5 ^ (k + 1)) (orbit y (k + 1)) fuel = true := by
        simpa only [pow_succ, Nat.mul_comm, orbit] using hnext
      obtain ⟨j, hj, hj', hret⟩ := ih hnext' (by rwa [← hsplit])
      exact ⟨j, by omega, by omega, hsplit.symm ▸ hret⟩

theorem certify_interval {B depth : ℕ} (h : verifyTree B 0 1 1 0 depth = true)
    {n : ℕ} (hn : 0 < n) (hB : n ≤ B) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ depth ∧ ∃ m : ℤ, rationalOrbit n k = (m : ℚ) ∧ (n : ℤ) < m := by
  obtain ⟨j, _, hj, hz⟩ := verifyTree_sound (B := B) depth (r := 0) (k := 0) (q := n)
    (by simpa [orbit] using h) (by simpa using hB)
  have hr : 3 ∣ orbit n j := Nat.dvd_iff_mod_eq_zero.mpr (by simpa using hz)
  exact ⟨j + 1, by omega, by omega, return_if_zero_residue hn j hr⟩

end RoundedFiveThirds

namespace RoundedFiveThirds

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem finite_certificate : verifyTree 1000000 0 1 1 0 35 = true := by decide +kernel

/-- Every positive start through one million returns to an integer greater than itself
within at most 35 steps. -/
theorem reaches_integer_through_million {n : ℕ} (hn : 0 < n) (hB : n ≤ 1000000) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 35 ∧ ∃ m : ℤ, rationalOrbit n k = (m : ℚ) ∧ (n : ℤ) < m :=
  certify_interval finite_certificate hn hB

end RoundedFiveThirds

