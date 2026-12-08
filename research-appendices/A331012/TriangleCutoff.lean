import TriangleAreas

namespace TriangleRecords

def countTo (B x u : ℕ) : ℕ :=
  let k := x + 2*u
  if gapArea x u 0 > B then 0 else
  (((((x+k)^2 + 4*(B/(x*k))).sqrt - (x+k))/2 - k)/2)+1

theorem lt_countTo_iff {B x u v : ℕ} (hx : 0 < x) :
    v < countTo B x u ↔ gapArea x u v ≤ B := by
  let k := x+2*u
  let d := x+k
  let q := B/(x*k)
  let s := (d^2+4*q).sqrt
  have hk : 0 < x*k := by dsimp [k]; positivity
  have criterion (w : ℕ) : gapArea x u w ≤ B ↔ d+2*(k+2*w) ≤ s := by
    have hz : (k+2*w)*(d+(k+2*w)) ≤ q ↔ gapArea x u w ≤ B := by
      rw [Nat.le_div_iff_mul_le hk]
      dsimp [d,k,gapArea]
      ring_nf
    change _ ↔ d+2*(k+2*w) ≤ (d^2+4*q).sqrt
    rw [← hz, Nat.le_sqrt]
    constructor <;> intro h <;> nlinarith
  by_cases h : gapArea x u 0 > B
  · have h0 : ¬ d+2*k ≤ s := by simpa using (criterion 0).not.mp (not_le_of_gt h)
    rw [criterion]
    simp only [countTo, if_pos h]
    omega
  · have h0 : d+2*k ≤ s := by simpa using (criterion 0).mp (le_of_not_gt h)
    rw [criterion]
    simp only [countTo, if_neg h]
    change v < ((s-d)/2-k)/2+1 ↔ _
    omega

end TriangleRecords
