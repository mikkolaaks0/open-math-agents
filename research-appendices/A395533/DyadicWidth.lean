import Mathlib

/-!
# OEIS A395533: first run of exactly n consecutive SRS with an odd number of parts

Source: https://oeis.org/A395533
Credit: Sudharsan Rajendiran

A395533(n) (offset 1) is the first k such that the symmetric representations of sigma SRS(i),
i = k .. k + n - 1, each have an odd number of parts (so they have center parts), while SRS(k-1)
and SRS(k+n) each have an even number of parts; equivalently (Sean A. Irvine) the index of the first
occurrence of exactly n consecutive odd numbers in A237271 (number of parts of SRS(n)).
Data: 4, 1, 48, 322, 1517, 3476, 45998, ... Hartmut F. W. Hoft conjectured: a(n) is increasing for
n > 1. We state a(n) < a(n+1) for all n >= 2.

Conventions. The widths of SRS(n) are taken from A249223 (alternating partial sums of row n of
A237048, of length rowLen n = floor((sqrt(8n+1) - 1)/2)), as in our A342594 statement. The number of
parts A237271(n) is 2 r - c, where r is the number of maximal runs of nonzero widths in the left half
and c = 1 if the width at the diagonal (k = rowLen n) is nonzero (the central run is joined to its
mirror image), else c = 0; this reproduces all listed terms of A237271 and the data above.
For k = 1 there is no SRS(0), so only the right neighbor condition applies (this gives a(2) = 1, as
in the entry). a(n) is the infimum of the admissible k (0 if there is none), so the statement also
asserts that these terms exist.
-/

namespace OMA.S_oeis_a395533

/-- The length of row `n` of A237048 and A249223. -/
def rowLen (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

/-- A237048(n, j). -/
def A237048 (n j : ℕ) : ℤ :=
  if j % 2 = 1 then (if j ∣ n then 1 else 0) else (if j ∣ n - j / 2 then 1 else 0)

/-- A249223(n, k): the width of SRS(n) at position k (alternating partial sum of A237048). -/
def T (n k : ℕ) : ℤ := ∑ j ∈ Finset.Icc 1 k, (-1) ^ (j + 1) * A237048 n j

/-- The number of maximal runs of nonzero widths in the left half of SRS(n). -/
def runs (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (rowLen n)).filter (fun k => T n k ≠ 0 ∧ (k = 1 ∨ T n (k - 1) = 0))).card

/-- A237271(n): the number of parts of SRS(n). -/
def parts (n : ℕ) : ℕ := 2 * runs n - (if T n (rowLen n) ≠ 0 then 1 else 0)

/-- k starts a run of exactly n consecutive SRS with an odd number of parts. -/
def IsStart (n k : ℕ) : Prop :=
  1 ≤ k ∧ (∀ i < n, Odd (parts (k + i))) ∧ (k = 1 ∨ Even (parts (k - 1))) ∧ Even (parts (k + n))

/-- A395533(n): the least such k. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | IsStart n k}

end OMA.S_oeis_a395533


/-!
# When the central width reaches the divisor count

For odd positive m, the terminal width of the row for 2^s * m is nondecreasing
in s. It reaches the full number of divisors of m precisely when
Nat.log 2 m ≤ s. The main theorem is SRSPairs.dyadic_width_plateau.

The proof first identifies the width with the cardinality of a filtered set
of divisors of m. Its nonemptiness also yields the odd-factor-pair criterion
used to enumerate the runs in OEIS A395533. The parity characterization by
middle divisors is recorded at https://oeis.org/A347950.

The definitions above are from lefttosolve2/open-math-agents. None of the
proofs below invoke the conjecture in that file.
-/

namespace SRSVerification
open OMA.S_oeis_a395533

/-- First value of the input at which the row index j is active. -/
def start (j : ℕ) : ℕ := j * (j + 1) / 2

theorem active_iff (n j : ℕ) : j ≤ rowLen n ↔ start j ≤ n := by
  have hs : 1 ≤ (8 * n + 1).sqrt := Nat.le_sqrt.mpr (by omega)
  have he : j ≤ rowLen n ↔ 2*j + 1 ≤ (8 * n + 1).sqrt := by
    unfold rowLen
    omega
  rw [he, Nat.le_sqrt]
  have hp : Even (j * (j + 1)) := by
    rcases Nat.even_or_odd j with h | h
    · exact h.mul_right _
    · exact (show Even (j+1) by obtain ⟨k,hk⟩ := h; exact ⟨k+1,by omega⟩).mul_left _
  obtain ⟨z,hz⟩ := hp
  unfold start
  have hz' : j * (j+1) / 2 = z := by omega
  rw [hz']
  constructor <;> intro h <;> nlinarith

theorem odd_parts_iff (n : ℕ) : Odd (parts n) ↔ T n (rowLen n) ≠ 0 := by
  by_cases h : T n (rowLen n) = 0
  · simp [parts,h]
  · have ht : 1 ≤ rowLen n := by
      by_contra! hz
      have hr : rowLen n = 0 := by omega
      simp [hr,T] at h
    let P := fun k => 1 ≤ k ∧ T n k ≠ 0
    have hP : ∃ k, P k := ⟨rowLen n, ht, h⟩
    let k := Nat.find hP
    have hk : 1 ≤ k ∧ T n k ≠ 0 := Nat.find_spec hP
    have hkle : k ≤ rowLen n := Nat.find_min' hP ⟨ht,h⟩
    have hbefore : k = 1 ∨ T n (k-1) = 0 := by
      by_cases hk1 : k = 1
      · exact Or.inl hk1
      · right
        by_contra hn
        exact Nat.find_min hP (m := k-1) (by omega) ⟨by omega,hn⟩
    have hrun : 0 < runs n := by
      apply Finset.card_pos.mpr
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk.1,hkle⟩,hk.2,hbefore⟩⟩
    simp only [parts, if_pos h]
    exact ⟨fun _ => h,fun _ => ⟨runs n - 1,by omega⟩⟩

end SRSVerification

namespace A395533Certificate

open OMA.S_oeis_a395533

def weight (n j : ℕ) : ℤ :=
  if j%2=1 then (if j∣n then 1 else 0)
  else (if j∣n-j/2 then -1 else 0)

theorem weight_eq (n j : ℕ) : (-1 : ℤ)^(j+1)*A237048 n j = weight n j := by
  by_cases h : j%2=1
  · have he : Even (j+1) := Nat.even_iff.mpr (by omega)
    simp [A237048,weight,h,he.neg_one_pow]
  · have ho : Odd (j+1) := Nat.odd_iff.mpr (by omega)
    simp only [A237048,weight,h,if_false,ho.neg_one_pow]
    split <;> simp_all

end A395533Certificate

namespace SRSPairs
open OMA.S_oeis_a395533

private theorem cut {n j t : ℕ} (hj : 0 < j) (h : 2*n = j*t) :
    j ≤ rowLen n ↔ j < t := by
  rw [SRSVerification.active_iff]
  unfold SRSVerification.start
  have he : Even (j*(j+1)) := by
    rcases Nat.even_or_odd j with e | ⟨a,ha⟩
    · exact e.mul_right _
    · exact (show Even (j+1) from ⟨a+1,by omega⟩).mul_left _
  obtain ⟨z,hz⟩ := he
  have eq : j*(j+1)/2 = z := by omega
  rw [eq]
  constructor
  · intro hl
    have : j*(j+1) ≤ j*t := by omega
    exact Nat.le_of_mul_le_mul_left this hj
  · intro hl
    have := Nat.mul_le_mul_left j (show j+1 ≤ t by omega)
    omega

private theorem counts (n : ℕ) :
    T n (rowLen n) =
      (((Finset.Icc 1 (rowLen n)).filter fun j => Odd j ∧ j ∣ n).card : ℤ) -
      (((Finset.Icc 1 (rowLen n)).filter fun j => Even j ∧ j ∣ n - j/2).card : ℤ) := by
  unfold T
  simp_rw [A395533Certificate.weight_eq]
  rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold A395533Certificate.weight
  simp only [Nat.odd_iff, Nat.even_iff]
  split_ifs <;> omega

private theorem plus_set {s m : ℕ} (hm : Odd m) :
    (Finset.Icc 1 (rowLen (2^s*m))).filter (fun j => Odd j ∧ j ∣ 2^s*m) =
      m.divisors.filter (fun d => d < 2^(s+1)*(m/d)) := by
  ext j
  simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
  have hm0 : m ≠ 0 := by obtain ⟨k,h⟩ := hm; omega
  have active (hd : j ∣ m) :
      j ≤ rowLen (2^s*m) ↔ j < 2^(s+1)*(m/j) := by
    have hj : 0 < j := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm0)
    apply cut hj
    rw [pow_succ]
    calc
      2*(2^s*m) = 2*2^s*(j*(m/j)) := by rw [Nat.mul_div_cancel' hd]; ring
      _ = _ := by ring
  constructor
  · rintro ⟨⟨_,hl⟩, ho,hd⟩
    have d := ((Nat.coprime_two_right.mpr ho).pow_right s).dvd_of_dvd_mul_left hd
    exact ⟨⟨d,hm0⟩,(active d).mp hl⟩
  · rintro ⟨⟨hd,_⟩,hl⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm0),(active hd).mpr hl⟩,
      hm.of_dvd_nat hd,dvd_mul_of_dvd_right hd _⟩

private theorem minus_set {s m : ℕ} (hm : Odd m) :
    (Finset.Icc 1 (rowLen (2^s*m))).filter (fun j => Even j ∧ j ∣ 2^s*m - j/2) =
      (m.divisors.filter (fun d => 2^(s+1)*d < m/d)).image ((2^(s+1):ℕ)*·) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Finset.mem_image]
  have hm0 : m ≠ 0 := by obtain ⟨k,h⟩ := hm; omega
  have qpos : 0 < 2^s := by positivity
  constructor
  · rintro ⟨⟨hj,hl⟩,⟨h,jh⟩,⟨w,hw⟩⟩
    have hj' : j = 2*h := by omega
    have hs := (SRSVerification.active_iff _ _).mp hl
    unfold SRSVerification.start at hs
    have hle : j/2 ≤ 2^s*m := by
      have := Nat.mul_le_mul_left j (show 1 ≤ j+1 by omega)
      omega
    have hprod : 2^s*m = h*(2*w+1) := by
      have hjw : j*w = 2*(h*w) := by rw [hj']; ring
      have hh : j/2 = h := by omega
      rw [mul_add,mul_one,show h*(2*w)=2*(h*w) by ring]
      omega
    have ht : 2*w+1 ∣ 2^s*m := ⟨h,by simpa [mul_comm] using hprod⟩
    have ho : Odd (2*w+1) := ⟨w,by omega⟩
    have hdm := ((Nat.coprime_two_right.mpr ho).pow_right s).dvd_of_dvd_mul_left ht
    obtain ⟨d,hd⟩ := hdm
    have de : d*(2*w+1) = m := by simpa [mul_comm] using hd.symm
    have dh : 2^s*d = h := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 2*w+1 by omega)
      calc
        2^s*d*(2*w+1) = 2^s*m := by rw [mul_assoc,de]
        _ = _ := hprod
    have jd : 2^(s+1)*d = j := by rw [pow_succ]; nlinarith only [dh,jh]
    have dp : 0 < d := by by_contra! h; simp [show d=0 by omega] at de; omega
    have e : m/d = 2*w+1 := by rw [← de,Nat.mul_div_cancel_left _ dp]
    refine ⟨d,⟨⟨⟨2*w+1,de.symm⟩,hm0⟩,?_⟩,jd⟩
    rw [jd,e]
    apply (cut (by omega : 0 < j) ?_).mp hl
    rw [hprod,hj']; ring
  · rintro ⟨d,⟨⟨hd,_⟩,hl⟩,rfl⟩
    have hm' := Nat.mul_div_cancel' hd
    have dp := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm0)
    have jp : 0 < 2^(s+1)*d := by positivity
    have hprod : 2*(2^s*m) = (2^(s+1)*d)*(m/d) := by
      rw [mul_assoc (2^(s+1)) d _,hm',pow_succ]
      ring
    have ho := hm.of_dvd_nat (Nat.div_dvd_of_dvd hd)
    obtain ⟨w,hw⟩ := ho
    have e : 2^(s+1)*d = 2*(2^s*d) := by rw [pow_succ]; ring
    refine ⟨⟨jp,(cut jp hprod).mpr hl⟩,⟨2^s*d,by omega⟩,w,?_⟩
    have hprod' : 2^s*m = (2^s*d)*(m/d) := by rw [mul_assoc,hm']
    rw [hprod',hw,e]
    have e' : (2^s*d)*(2*w+1) = 2*(2^s*d)*w+(2^s*d) := by ring
    omega

theorem diag_count {s m : ℕ} (hm : Odd m) :
    T (2^s*m) (rowLen (2^s*m)) =
      ((m.divisors.filter fun d => d < 2^(s+1)*(m/d) ∧ m/d < 2^(s+1)*d).card : ℤ) := by
  let q := 2^(s+1)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by dsimp [q]; positivity)
  let P := m.divisors.filter fun d => d < q*(m/d)
  let N := m.divisors.filter fun d => q*d < m/d
  have sub : N ⊆ P := by
    intro d hd
    obtain ⟨hd,hl⟩ := Finset.mem_filter.mp hd
    have h₁ : d ≤ q*d := by simpa using Nat.mul_le_mul_right d hq
    have h₂ : m/d ≤ q*(m/d) := by simpa using Nat.mul_le_mul_right (m/d) hq
    exact Finset.mem_filter.mpr ⟨hd,lt_of_le_of_lt h₁ (lt_of_lt_of_le hl h₂)⟩
  have rem : m.divisors.filter (fun d => d < q*(m/d) ∧ m/d < q*d) = P \ N := by
    ext d
    simp only [P,N,Finset.mem_sdiff,Finset.mem_filter]
    by_cases hd : d ∈ m.divisors
    · have ho := hm.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      have he : Even (q*d) := by
        refine ⟨2^s*d,?_⟩
        dsimp [q]; rw [pow_succ]; ring
      have ne : m/d ≠ q*d := by
        intro bad
        exact (Nat.not_even_iff_odd.mpr ho) (bad ▸ he)
      simp only [hd, true_and]
      omega
    · simp [hd]
  have inj : Function.Injective (fun d : ℕ => q*d) := by
    intro a b h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  rw [counts,plus_set hm,minus_set hm]
  change (P.card : ℤ) - ((N.image (fun d => q*d)).card : ℤ) =
    ((m.divisors.filter (fun d => d < q*(m/d) ∧ m/d < q*d)).card : ℤ)
  rw [Finset.card_image_of_injective _ inj,rem,Finset.card_sdiff_of_subset sub,
    Nat.cast_sub (Finset.card_le_card sub)]

end SRSPairs

namespace SRSPairs

open OMA.S_oeis_a395533

/-- The odd-factor-pair test for an odd number of parts. -/
theorem odd_parts_iff_factor_pair
    {n : ℕ} (hn : 0 < n) :
    Odd (parts n) ↔ ∃ s a b : ℕ, n = 2^s*a*b ∧ Odd a ∧ Odd b ∧ a ≤ b ∧ b < 2^(s+1)*a := by
  rw [SRSVerification.odd_parts_iff]
  constructor
  · intro h
    obtain ⟨s, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    rw [diag_count hm] at h
    have hpos : 0 < (m.divisors.filter fun d => d < 2^(s+1)*(m/d) ∧ m/d < 2^(s+1)*d).card := by
      exact Nat.pos_of_ne_zero (fun z => h (by rw [z]; rfl))
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    obtain ⟨hd, hab, hba⟩ := Finset.mem_filter.mp ha
    have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    obtain ⟨oa, ob⟩ := Nat.odd_mul.mp (hmul.symm ▸ hm : Odd (a * (m / a)))
    by_cases leab : a ≤ m / a
    · exact ⟨s, a, m/a, by rw [Nat.mul_assoc, hmul], oa, ob, leab, hba⟩
    · exact ⟨s, m/a, a, by rw [Nat.mul_assoc, Nat.mul_comm (m/a) a, hmul],
        ob, oa, Nat.le_of_not_ge leab, hab⟩
  · rintro ⟨s, a, b, rfl, oa, ob, hab, hba⟩
    have ha : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at oa
    have hb : 0 < b := ha.trans_le hab
    have hm := oa.mul ob
    rw [Nat.mul_assoc, diag_count hm]
    have hdiv : a*b/a = b := Nat.mul_div_cancel_left b ha
    have hratio : 1 < 2^(s+1) := by simp
    have hlt : a < 2^(s+1)*b := hab.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_right hratio hb)
    have hmem : a ∈ (a*b).divisors.filter (fun d => d < 2^(s+1)*(a*b/d) ∧ a*b/d < 2^(s+1)*d) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right a b, Nat.mul_ne_zero ha.ne' hb.ne'⟩,
        by simpa [hdiv] using And.intro hlt hba⟩
    exact_mod_cast (Finset.card_pos.mpr ⟨a, hmem⟩).ne'

/-- Along successive doublings of an odd input, the central width increases
weakly. It equals the full divisor count for the first time at the binary
logarithm of the odd input and stays there afterwards. -/
theorem dyadic_width_plateau {m : ℕ} (hm : Odd m) :
    Monotone (fun s : ℕ => T (2^s*m) (rowLen (2^s*m))) ∧
      ∀ s : ℕ, T (2^s*m) (rowLen (2^s*m)) = (m.divisors.card : ℤ) ↔ Nat.log 2 m ≤ s := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  constructor
  · intro s t hst
    simp only [diag_count hm]
    apply Int.ofNat_le.mpr
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hd, h₁, h₂⟩ := Finset.mem_filter.mp hd
    have hpow : 2^(s+1) ≤ 2^(t+1) :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hst)
    exact Finset.mem_filter.mpr ⟨hd, h₁.trans_le (Nat.mul_le_mul_right _ hpow),
      h₂.trans_le (Nat.mul_le_mul_right _ hpow)⟩
  · intro s
    rw [diag_count hm, Nat.cast_inj, Finset.card_filter_eq_iff,
      ← Nat.lt_succ_iff, Nat.log_lt_iff_lt_pow (by decide) hm0]
    constructor
    · intro all
      simpa using (all 1 (Nat.one_mem_divisors.mpr hm0)).2
    · intro h d hd
      have hdPos := Nat.pos_of_mem_divisors hd
      have hdLe := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hd)
      have hqPos := Nat.div_pos hdLe hdPos
      have hqLe := Nat.div_le_self m d
      have lower (x : ℕ) (hx : 0 < x) : 2^(s+1) ≤ 2^(s+1)*x := by
        simpa using Nat.mul_le_mul_left (2^(s+1)) (show 1 ≤ x from hx)
      exact ⟨(hdLe.trans_lt h).trans_le (lower _ hqPos),
        (hqLe.trans_lt h).trans_le (lower _ hdPos)⟩

end SRSPairs

#print axioms SRSPairs.dyadic_width_plateau
