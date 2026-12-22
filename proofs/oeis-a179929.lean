import OMAStatements.S_oeis_a179929

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25156385657de2d5e8142a0fcb4236abd67dd814/proofs/oeis-a179929.lean (via LTS Wiki)

open OMA.S_oeis_a179929 Finset Nat

-- A shared prime absorbs one factor of the base and one exponent.
lemma pp (a n : ℕ) {k d : ℕ} (hk : 0 < k) (hn : k ≤ n) (hd : φ k ∣ d) :
    a ^ (n + d) ≡ a ^ n [MOD k] := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases h : a.Coprime k
    · obtain ⟨t, rfl⟩ := hd
      simpa [← pow_mul, pow_add] using ((ModEq.pow_totient h).pow t).mul_left (a ^ (n+1))
    obtain ⟨p, hp, ⟨b,rfl⟩, ⟨q,rfl⟩⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hq : 0 < q := Nat.pos_of_mul_pos_left hk
    have := Nat.mul_le_mul_right q hp.two_le
    convert ((ih hq (by omega) ((totient_dvd_of_dvd (dvd_mul_left q p)).trans hd)).mul_left' p).mul_left b using 1 <;> ring

lemma pz {k : ℕ} (hk : 0 < k) (a : ℤ) {n} (hn : k ≤ n) : a ^ (n + φ k) ≡ a ^ n [ZMOD k] := by
  have h := Int.mod_modEq a k
  rw [← Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))] at h
  have := Int.natCast_modEq_iff.2 (pp (a % k).toNat n hk hn dvd_rfl)
  push_cast at this
  exact (h.pow _).symm.trans (this.trans (h.pow _))

lemma sj (n j : ℕ) : (stirling2 n j * j ! : ℤ) =
    ∑ i ∈ range (j + 1), (-1 : ℤ) ^ (j + i) * j.choose i * (i : ℤ) ^ n := by
  induction n generalizing j with
  | zero =>
    simp_rw [pow_zero, mul_one, pow_add, mul_assoc, ← mul_sum, Int.alternating_sum_range_choose]
    cases j <;> simp [stirling2]
  | succ n ih =>
    rcases j with _ | j
    · simp [stirling2]
    have e : (stirling2 n j * j ! : ℤ) = ∑ i ∈ range (j + 2),
        (-1 : ℤ) ^ (j+i) * j.choose i * (i : ℤ) ^ n := by
      simp [sum_range_succ _ (j+1), ← ih]
    calc _ = (j + 1 : ℤ) * (stirling2 n (j + 1) * (j + 1)! + stirling2 n j * j !) := by
            rw [stirling2, factorial_succ]; push_cast; ring
      _ = _ := by
        rw [ih, e, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [pow_succ, show j + 1 + i = j + i + 1 by omega, pow_succ]
        rcases i with _ | m
        · simp
        have h1 := add_one_mul_choose_eq j m
        have h2 := choose_succ_succ' j m
        zify at h1 h2
        push_cast
        linear_combination ((-1 : ℤ) ^ (j + (m + 1)) * (m + 1 : ℤ) ^ n) * (-h1 - (j + 1) * h2)

theorem OMA.solution : type_of% @OMA.S_oeis_a179929.main := fun k hk => by
  refine ⟨2 * k, fun n hn => ?_⟩
  have tr (m) (v : ℕ → ℤ) (hm : k ≤ m) : ∑ j ∈ range (m + 1), v j *
      (stirling2 m j * j.factorial : ℤ) ≡ ∑ j ∈ range k, v j *
      (stirling2 m j * j.factorial : ℤ) [ZMOD k] := by
    rw [← sum_range_add_sum_Ico _ (by omega : k ≤ m + 1), Int.modEq_iff_dvd, sub_add_cancel_left]
    apply dvd_neg.2
    exact dvd_sum fun j hj => ((Int.natCast_dvd_natCast.2 (dvd_factorial hk (mem_Ico.1 hj).1)).mul_left _).mul_left _
  refine (tr _ _ (by omega)).trans (Int.ModEq.trans (Int.ModEq.sum fun j hj => ?_) (tr n _ (by omega)).symm)
  have := mem_range.1 hj
  rw [sj, sj, show n + k.totient + j = n + j + k.totient by omega,
    show n + k.totient - j = n - j + k.totient by omega]
  exact ((pz hk _ (by omega)).mul (pz hk _ (by omega))).mul_right _ |>.mul
    (Int.ModEq.sum fun i _ => (pz hk _ (by omega)).mul_left _)
