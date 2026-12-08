import TriangleCertCheck

namespace TriangleRecords

theorem validated_counts {lo hi n cap : ℕ} {xs : List ℕ}
    (h : validateCodes lo hi n cap xs = true) :
    xs.length = n ∧ xs.Nodup ∧ (∀ c ∈ xs, lo < codeArea c ∧ codeArea c ≤ hi) ∧
    ∀ A, (xs.map codeArea).count A ≤ cap := by
  simp only [validateCodes, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.1, (ascending_sound xs 0 h.1.2).1, h.1.1.2, count_le_of_run h.2⟩

end TriangleRecords
