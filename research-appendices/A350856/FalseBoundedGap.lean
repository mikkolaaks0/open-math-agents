import OMAReductions.R_oeis_a350856_R1

theorem OMA.disproof : ¬ (OMA.R_oeis_a350856_R1.H1) := by
  rintro ⟨C, hC⟩
  let F := (C + 2).factorial
  obtain ⟨p, hlow, hhigh, hp, _, _⟩ := hC (F + 2)
  let d := p - F
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hdC : d ≤ C + 2 := by dsimp [d]; omega
  have hdF : d ∣ F := Nat.dvd_factorial (by omega) hdC
  have heq : p = F + d := by dsimp [d]; omega
  have hdp : d ∣ p := heq ▸ dvd_add hdF (dvd_refl d)
  have hF : 0 < F := Nat.factorial_pos _
  exact Nat.not_prime_of_dvd_of_lt hdp hd (by omega) hp
