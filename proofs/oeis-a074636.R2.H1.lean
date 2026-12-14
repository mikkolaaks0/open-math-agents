import OMAReductions.R_oeis_a074636_R2

/-!
# Escape from the small region in the signed A074636 recurrence

Following the observation in @ddanila's reduction, track the sum of
successive states. As long as signs alternate, its square grows by a
factor of at least four. A zero sum can persist for at most two steps.
A pair of equal signs instead forces a large state within the triple.
-/

namespace SignedEscape

private lemma pos_step {t x y : ℤ} (hx : 0 < x)
    (hy : y = x - t.fdiv x) :
    x * (x - y) ≤ t ∧ t < x * (x - y) + x := by
  rw [hy, sub_sub_cancel]
  exact ⟨Int.mul_fdiv_self_le hx, Int.lt_mul_fdiv_self_add hx⟩

private lemma neg_step {t x y : ℤ} (hx : x < 0)
    (hy : y = x - t.fdiv x) :
    x * (x - y) + x < t ∧ t ≤ x * (x - y) := by
  rw [hy, sub_sub_cancel]
  have h := Int.mul_fdiv_self_le (x := -t) (neg_pos.mpr hx)
  have g := Int.lt_mul_fdiv_self_add (x := -t) (neg_pos.mpr hx)
  rw [Int.neg_fdiv_neg, neg_mul] at h g
  omega

/-- For a positive-to-negative step, even a tie breaks strictly. -/
private lemma down {t x y z : ℤ} (hx : 0 < x) (hy : y < 0)
    (h : y = x - t.fdiv x) (g : z = y - (t+1).fdiv y) :
    4 * (x+y)^2 ≤ (y+z)^2 ∧ y+z ≠ 0 := by
  obtain ⟨l,u⟩ := pos_step hx h
  obtain ⟨l',u'⟩ := neg_step hy g
  rcases le_or_gt 0 (x+y) with hp | hn
  · have hs : 2 * (x+y) < y+z := by
      apply (mul_lt_mul_iff_right₀ (neg_pos.mpr hy)).mp
      linarith only [l, u', mul_nonneg hx.le hp]
    have hs' : 0 ≤ 2 * (x+y) := by omega
    constructor
    · linarith only [((sq_le_sq₀ hs' (by omega : 0 ≤ y+z)).mpr hs.le)]
    · omega
  · have hs : y+z ≤ 2 * (x+y) := by
      have hu : t + 1 ≤ x * (x-y) + x := by omega
      have hp := mul_nonpos_of_nonneg_of_nonpos hx.le (show x+y+1 ≤ 0 by omega)
      by_contra! hbad
      have hb := mul_le_mul_of_nonneg_left
        (show 2 * (x+y) + 1 ≤ y+z by omega) (neg_pos.mpr hy).le
      linarith only [l', hu, hp, hb]
    constructor
    · have hq := (sq_le_sq₀ (show 0 ≤ -(2 * (x+y)) by omega)
        (show 0 ≤ -(y+z) by omega)).mpr (neg_le_neg hs)
      linarith only [hq]
    · omega

private lemma up {t x y z : ℤ} (hx : x < 0) (hy : 0 < y)
    (h : y = x - t.fdiv x) (g : z = y - (t+1).fdiv y) :
    4 * (x+y)^2 ≤ (y+z)^2 := by
  obtain ⟨l,u⟩ := neg_step hx h
  obtain ⟨l',u'⟩ := pos_step hy g
  rcases lt_trichotomy 0 (x+y) with hp | he | hn
  · have hs : 2 * (x+y) ≤ y+z := by
      apply (mul_le_mul_iff_right₀ hy).mp
      have h₁ := mul_nonpos_of_nonpos_of_nonneg hx.le (show 0 ≤ x+y-1 by omega)
      have h₂ : x ≤ -1 := by omega
      linarith only [l', u, h₁, h₂]
    have hq := (sq_le_sq₀ (show 0 ≤ 2 * (x+y) by omega)
      (show 0 ≤ y+z by omega)).mpr hs
    linarith only [hq]
  · rw [← he, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact sq_nonneg _
  · have hs : y+z ≤ 2 * (x+y) := by
      have hp := mul_nonneg_of_nonpos_of_nonpos hx.le (show x+y+1 ≤ 0 by omega)
      by_contra! hbad
      have hb := mul_le_mul_of_nonneg_left
        (show 2 * (x+y) + 1 ≤ y+z by omega) hy.le
      linarith only [u', l, hp, hb]
    have hq := (sq_le_sq₀ (show 0 ≤ -(2 * (x+y)) by omega)
      (show 0 ≤ -(y+z) by omega)).mpr (neg_le_neg hs)
    linarith only [hq]

/-- A same-sign pair has second magnitude b at most a/3+1. The next
division then forces the third magnitude beyond the allowed radius. -/
private lemma same_sign {t a b c : ℤ} (ht : 576 ≤ t) (ha : 0 < a) (hb : 0 < b)
    (h : t ≤ a * (a-b) + a) (g : t+1 ≤ b * (b+c) + b)
    (h₁ : 2 * a^2 ≤ 3 * t) (h₃ : 2 * c^2 ≤ 3 * (t+2)) : False := by
  have hsmall : 3 * b ≤ a + 3 := by
    apply (mul_le_mul_iff_right₀ ha).mp
    linarith only [h, h₁]
  have hsq := (sq_le_sq₀ (show 0 ≤ 3*b by omega) (show 0 ≤ a+3 by omega)).mpr hsmall
  have hbound : 4 * b^2 ≤ t := by
    linarith only [hsq, sq_nonneg (a-12), h₁, ht]
  linarith only [hbound, g, h₃, ht, sq_nonneg (3*b-c), sq_nonneg (b-3)]

private lemma grow {t x y z : ℤ} (ht : 576 ≤ t) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y = x - t.fdiv x) (g : z = y - (t+1).fdiv y)
    (h₁ : 2 * x^2 ≤ 3 * t) (h₃ : 2 * z^2 ≤ 3 * (t+2)) :
    4 * (x+y)^2 ≤ (y+z)^2 ∧ (0 < x → y+z ≠ 0) := by
  rcases lt_or_gt_of_ne hx with nx | px
  · rcases lt_or_gt_of_ne hy with ny | py
    · have l := (neg_step nx h).2
      have u := (neg_step ny g).2
      exact (same_sign (c := z) ht (neg_pos.mpr nx) (neg_pos.mpr ny)
        (by linarith only [l, nx]) (by linarith only [u, ny])
        (by linarith only [h₁]) h₃).elim
    · exact ⟨up nx py h g, fun hh => (not_lt.mpr nx.le hh).elim⟩
  · rcases lt_or_gt_of_ne hy with ny | py
    · have hd := down px ny h g
      exact ⟨hd.1, fun _ => hd.2⟩
    · have l := (pos_step px h).2
      have u := (pos_step py g).2
      exact (same_sign (c := -z) ht px py l.le (by linarith only [u])
        h₁ (by linarith only [h₃])).elim

end SignedEscape

theorem OMA.solution : OMA.R_oeis_a074636_R2.H1 := by
  intro k hk x orbit alive
  by_contra! small
  let m := Nat.log 4 k
  let s (i : ℕ) := x i + x (i+1)
  have step (i : ℕ) (hi : i ≤ m+5) :
      4 * (s i)^2 ≤ (s (i+1))^2 ∧ (0 < x i → s (i+1) ≠ 0) := by
    have hg : x (i+2) = x (i+1) - ((k:ℤ)+i+1).fdiv (x (i+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using orbit (i+1)
    have h₃ : 2 * x (i+2)^2 ≤ 3 * ((k:ℤ)+i+2) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc] using
        small (i+2) (show i+2 ≤ m+7 by omega)
    exact SignedEscape.grow (by omega) (alive i (show i ≤ m+6 by omega))
      (alive (i+1) (show i+1 ≤ m+6 by omega)) (orbit i) hg
      (small i (show i ≤ m+7 by omega)) h₃
  have start : s 2 ≠ 0 := by
    by_cases h₁ : 0 < x 1
    · exact (step 1 (by omega)).2 h₁
    have hne : s 1 ≠ 0 := by
      by_cases h₀ : 0 < x 0
      · exact (step 0 (by omega)).2 h₀
      have h := alive 0 (by omega)
      have hn : s 0 ≠ 0 := by change x 0 + x 1 ≠ 0; omega
      have hp : 0 < (s 0)^2 := sq_pos_of_ne_zero hn
      intro hz
      have hle := (step 0 (by omega)).1
      change 4 * (s 0)^2 ≤ (s 1)^2 at hle
      rw [hz] at hle
      linarith only [hle, hp]
    have hp : 0 < (s 1)^2 := sq_pos_of_ne_zero hne
    intro hz
    have hle := (step 1 (by omega)).1
    change 4 * (s 1)^2 ≤ (s 2)^2 at hle
    rw [hz] at hle
    linarith only [hle, hp]
  have growth (j : ℕ) (hj : j ≤ m+3) : (4 : ℤ)^j ≤ (s (j+2))^2 := by
    induction j with
    | zero =>
      have hp : 0 < (s 2)^2 := sq_pos_of_ne_zero start
      rw [pow_zero]
      change (1 : ℤ) ≤ (s 2)^2
      omega
    | succ j ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by decide : (0 : ℤ) ≤ 4)).trans
        (step (j+2) (by omega)).1
  have large : 16 * (k:ℤ) < (s (m+5))^2 := by
    have hpow : (k : ℤ) < (4 : ℤ)^(m+1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 4) k
    have h := growth (m+3) (by omega)
    rw [show m+3 = (m+1)+2 by omega, pow_add] at h
    change (4 : ℤ)^(m+1) * 4^2 ≤ (s (m+5))^2 at h
    linarith only [h, hpow]
  have h₅ := small (m+5) (show m+5 ≤ m+7 by omega)
  have h₆ := small (m+6) (show m+6 ≤ m+7 by omega)
  have hm : m ≤ k := Nat.log_le_self _ _
  have hi : 3 * ((k:ℤ) + (↑(m+5) : ℤ)) + 3 * ((k:ℤ) + (↑(m+6) : ℤ)) ≤ 16 * k := by
    omega
  change 16 * (k:ℤ) < (x (m+5) + x (m+6))^2 at large
  linarith only [large, h₅, h₆, hi, sq_nonneg (x (m+5) - x (m+6))]
