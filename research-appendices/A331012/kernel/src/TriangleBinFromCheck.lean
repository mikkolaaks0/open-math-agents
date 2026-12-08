import TriangleCertGlue
import TriangleCertSound

namespace TriangleRecords

theorem bin_of_check {lo hi n cap : ℕ}
    (h : ∃ xs : List ℕ, validateCodes lo hi n cap xs = true)
    (hc : cap ≤ recordCap (lo+1)) : WitnessBin lo hi n := by
  obtain ⟨xs,h⟩ := h
  exact witness_bin_of_counts (validated_counts h) hc

end TriangleRecords
