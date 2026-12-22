import OMAReductions.R_oeis_a334339_R2

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ee35ca9f39adcbbe5a26498de537024feb95211f/proofs/oeis-a334339.R2.H2.lean (via LTS Wiki)
open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a334339_R2.H2 := by
  classical
  intro mix
  by_contra fail
  -- If no modulus works, fix one bad input n and one obstruction R for each b.
  have ex (b : ℕ) (hb : 0 < b) : ∃ n R : ℕ, 0 < n ∧ b.Coprime n ∧ 0 < R ∧
      ¬ ∃ x t : ℕ, 0 < x ∧ R.Coprime x ∧ sigma 1 x = sigma 1 n * t^3 := by
    by_contra h
    apply fail
    refine ⟨b,hb,?_⟩
    intro n hn cn R hR
    by_contra hx
    exact h ⟨n,R,hn,cn,hR,hx⟩
  choose! n R spec using ex
  let B : ℕ → ℕ := Nat.rec 1 (fun _ b => b * R b)
  have pos (i : ℕ) : 0 < B i := by
    induction i with
    | zero => exact Nat.zero_lt_one
    | succ i ih => exact mul_pos ih (spec _ ih).2.2.1
  have bad := fun i => spec _ (pos i)
  -- A later input avoids every earlier obstruction.
  have accum (i j : ℕ) (h : i < j) : R (B i) ∣ B j := by
    induction j, h using Nat.le_induction with
    | base => exact dvd_mul_left (R (B i)) (B i)
    | succ j _ ih => exact dvd_mul_of_dvd_left ih (R (B j))
  obtain ⟨i,j,hij,hm⟩ := mix (fun i => sigma 1 (n (B i)))
    (fun i => sigma_pos_iff.mpr (bad i).1)
  have hi := bad i
  have hj := bad j
  have avoid := Nat.Coprime.of_dvd_left (accum i j hij) hj.2.1
  obtain ⟨x,t,hx,hc,hs⟩ := hm (R (B i) * n (B j)) (mul_pos hi.2.2.1 hj.1)
  obtain ⟨cx,cn⟩ := Nat.coprime_mul_iff_left.mp hc
  apply hi.2.2.2
  refine ⟨n (B j) * x, sigma 1 (n (B j)) * t, mul_pos hj.1 hx, avoid.mul_right cx, ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime cn, hs]
  ring
