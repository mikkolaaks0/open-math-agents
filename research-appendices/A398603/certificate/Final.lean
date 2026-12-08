import AxisProof
import AxisBlocks

open AxisCertificate

private theorem axis_checked (t : ℕ) (ht : t ≤ 5774) : checked t = true := by
  have h := List.all_eq_true.mp (allBlocks (t/64) (by omega)) (t%64)
    (List.mem_range.mpr (by omega))
  change (decide (5774 < 64*(t/64) + t%64) || checked (64*(t/64) + t%64)) = true at h
  have ht' : 64*(t/64) + t%64 = t := by omega
  simpa [ht', not_lt.mpr ht] using h

theorem OMA.solution : OMA.R_oeis_a398603_R1_H1_R2_H2_R1.H1 :=
  axis_result_of_checked axis_checked
