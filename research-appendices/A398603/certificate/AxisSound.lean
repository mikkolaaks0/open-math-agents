import AxisData
import Mathlib

namespace AxisCertificate

private theorem leftBound_safe {a s d n i q j prev : ℕ}
    (hi : i < n) (axis : a+i*d = s)
    (good : ∀ z < n, bad q (a+z*d) = false) (old : i < prev) :
    i < leftBound s d q j prev := by
  unfold leftBound
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    by_contra! hji
    have hmul : (i-j)*d+j*d = i*d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hji]
    have hz : s-j*d = a+(i-j)*d := by omega
    have hgood := good (i-j) (by omega)
    rcases h.2 with hlt | hbad
    · omega
    · rw [hz, hgood] at hbad
      contradiction
  · exact old

private theorem rightBound_safe {a s d n i q j prev : ℕ}
    (hi : i < n) (axis : a+i*d = s)
    (good : ∀ z < n, bad q (a+z*d) = false) (old : n-1-i < prev) :
    n-1-i < rightBound s d q j prev := by
  unfold rightBound
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    by_contra! hj
    have hgood := good (i+j) (by omega)
    rw [Nat.add_mul, ← Nat.add_assoc, axis] at hgood
    rw [hgood] at h
    simp at h
  · exact old

private theorem bounds_safe {a s d n i q inv lb rb : ℕ}
    (hi : i < n) (axis : a+i*d = s) (good : ∀ z < n, bad q (a+z*d) = false)
    (hl : i < lb) (hr : n-1-i < rb) :
    i < (bounds s d q inv lb rb).1 ∧ n-1-i < (bounds s d q inv lb rb).2 := by
  constructor
  · apply leftBound_safe hi axis good
    exact leftBound_safe hi axis good hl
  · apply rightBound_safe hi axis good
    exact rightBound_safe hi axis good hr

theorem checkPair_false {a s d n i : ℕ} (qs : List (ℕ × ℕ)) {lb rb : ℕ}
    (hn : 31 ≤ n) (hi : i < n) (axis : a+i*d = s)
    (good : ∀ p ∈ qs, ∀ z < n, bad p.1 (a+z*d) = false)
    (hl : i < lb) (hr : n-1-i < rb) : checkPair s d qs lb rb = false := by
  induction qs generalizing lb rb with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨hl',hr'⟩ := bounds_safe (inv := p.2) hi axis (good p (by simp)) hl hr
    have hsum : ¬ (bounds s d p.1 p.2 lb rb).1+(bounds s d p.1 p.2 lb rb).2 ≤ 31 := by
      omega
    obtain ⟨q, inv⟩ := p
    simp only [checkPair, decide_eq_false hsum, Bool.false_or]
    exact ih (fun r hr => good r (List.mem_cons_of_mem _ hr)) hl' hr'

theorem row_represented {t k a n i : ℕ} (qs : List (ℕ × ℕ)) (w : ℕ)
    (ht : primitive t = true) (hrow : checkRow t w qs = true)
    (hk : 0 < k) (hub : k ≤ 1202) (hn : 31 ≤ n) (hn' : n ≤ 33) (hi : i < n)
    (axis : a+i*(924*k) = t^2)
    (good : ∀ p ∈ qs, ∀ z < n, bad p.1 (a+z*(924*k)) = false) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^2+y^2=t^2 := by
  simp only [checkRow, ht, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hrow
  rcases hrow with hw | hh
  · unfold pythagorean at hw
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hw
    exact ⟨w%8192, w/8192, Nat.pos_of_ne_zero hw.1.1, Nat.pos_of_ne_zero hw.1.2,
      by simpa [pow_two] using hw.2⟩
  · have hb := List.all_eq_true.mp hh (k-1) (List.mem_range.mpr (by omega))
    have hk' : k-1+1 = k := by omega
    rw [hk'] at hb
    have hbad := checkPair_false qs hn hi (by simpa [pow_two] using axis) good
      (by omega : i < 34) (by omega : n-1-i < 34)
    rw [hbad] at hb
    exact Bool.noConfusion hb

end AxisCertificate
