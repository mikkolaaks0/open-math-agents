import OMAStatements.S_oeis_a362528

namespace LucasTriples
open OMA.S_oeis_a362528

private def z (n : ℕ) : ℤ := lucas n

private lemma step (n : ℕ) : z (n+2) = z (n+1) + z n := by
  simp [z, lucas]

private theorem doubling (n : ℕ) :
    z (2*n) = (z n)^2-2*(-1:ℤ)^n ∧
    z (2*n+1) = z n*z (n+1)-(-1:ℤ)^n ∧
    z (2*n+2) = (z (n+1))^2+2*(-1:ℤ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨ha,hb,hc⟩ := ih
    have hd := step (2*n)
    have he := step (2*n+1)
    have hf := step (2*n+2)
    have h := step n
    change z (2*(n+1)) = _ ∧ z (2*(n+1)+1) = _ ∧ z (2*(n+1)+2) = _
    rw [show 2*(n+1) = 2*n+2 by omega]
    simp only [pow_succ, mul_neg, mul_one]
    rw [h]
    constructor
    · linear_combination hc
    constructor
    · linear_combination he + hb + hc
    · linear_combination hf + he + hc + hd + 2*hb + ha

private theorem even_three (n : ℕ) : 2 ∣ lucas (3*n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    rw [show 3*(n+1) = (3*n+1)+2 by omega, lucas]
    change 2 ∣ lucas (3*n+2) + lucas (3*n+1)
    rw [lucas, ha]
    exact ⟨lucas (3*n+1)+a, by omega⟩

private theorem pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain _ | _ | n := n
    · decide
    · decide
    · rw [lucas]
      exact Nat.add_pos_left (ih (n+1) (by omega)) _

theorem family (s : ℕ) :
    let m := 6*(s+1)
    let k := m+3
    let y := lucas k / 2
    let t := 1 + y^2
    lucas 1 + y^2 = t ∧ lucas k + (y-1)^2 = t ∧
      lucas (2*m+3) + (lucas m / 2)^2 = t ∧ 1 < k ∧ k < 2*m+3 := by
  dsimp only
  let m := 6*(s+1)
  change lucas 1 + (lucas (m+3)/2)^2 = _ ∧ _ ∧ _ ∧ _ ∧ _
  have hm : 2 ∣ lucas m := by simpa [m, show ∀ t : ℕ, 3*(2*t) = 6*t by intro t; omega] using even_three (2*(s+1))
  have hk : 2 ∣ lucas (m+3) := by
    have e : m+3 = 3*(2*(s+1)+1) := by dsimp [m]; omega
    rw [e]; exact even_three _
  have he : (-1:ℤ)^(m+1) = -1 := by
    have e : m+1 = 2*(3*(s+1))+1 := by dsimp [m]; omega
    rw [e,pow_succ,pow_mul]; norm_num
  have hh := (doubling (m+1)).2.1
  rw [he] at hh
  rw [show 2*(m+1)+1=2*m+3 by omega] at hh
  have id : lucas (2*m+3) = lucas (m+1)*lucas (m+2)+1 := by
    unfold z at hh
    rw [sub_neg_eq_add] at hh
    exact_mod_cast hh
  obtain ⟨u,hu⟩ := hk
  obtain ⟨v,hv⟩ := hm
  have hu' : 0 < u := by have p := pos (m+3); omega
  have hp : lucas (m+2)=lucas (m+1)+lucas m := rfl
  have hq : lucas (m+3)=lucas (m+2)+lucas (m+1) := rfl
  change lucas 1 + (lucas (m+3)/2)^2 = 1 + (lucas (m+3)/2)^2 ∧
    lucas (m+3)+(lucas (m+3)/2-1)^2 = 1+(lucas (m+3)/2)^2 ∧
    lucas (2*m+3)+(lucas m/2)^2=1+(lucas (m+3)/2)^2 ∧ 1 < m+3 ∧ m+3 < 2*m+3
  rw [hu,hv,id]
  simp only [Nat.mul_div_cancel_left _ (by decide : 0<2)]
  refine ⟨rfl, ?_, ?_, by omega, by dsimp [m]; omega⟩
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u≠0)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
  · have hrel : u = lucas (m+1) + v := by omega
    have hval : lucas (m+2) = lucas (m+1) + 2*v := by omega
    rw [hrel,hval]; ring

private theorem index_le (n : ℕ) : n ≤ lucas n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain _ | _ | n := n
    · decide
    · decide
    · rw [lucas]
      have := ih (n+1) (by omega)
      have := pos n
      omega

theorem arbitrarily_large (B : ℕ) :
    ∃ T > B, 3 ≤ {xy : ℕ × ℕ | lucas xy.1 + xy.2^2 = T}.ncard := by
  let m := 6*(B+1)
  let k := m+3
  let y := lucas k / 2
  let T := 1+y^2
  let j := 2*m+3
  let z := lucas m/2
  obtain ⟨h₁,h₂,h₃,hk,hj⟩ := family B
  change lucas 1+y^2=T at h₁
  change lucas k+(y-1)^2=T at h₂
  change lucas j+z^2=T at h₃
  change 1 < k at hk
  change k < j at hj
  have hy : B < y := by
    have := index_le k
    dsimp [y,k,m] at *
    omega
  have sq (a : ℕ) : a ≤ a^2 := by nlinarith [Nat.mul_self_le_mul_self (Nat.zero_le a)]
  refine ⟨T, by dsimp [T]; have := sq y; omega, ?_⟩
  let F : Finset (ℕ × ℕ) := {(1,y),(k,y-1),(j,z)}
  have hF : F.card = 3 := by
    simp [F, show 1 ≠ k by omega, show 1 ≠ j by omega, show k ≠ j by omega]
  let S := {xy : ℕ × ℕ | lucas xy.1 + xy.2^2 = T}
  have hsub : (F : Set (ℕ × ℕ)) ⊆ S := by
    intro p hp
    simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃
  have finite : S.Finite := by
    apply ((Finset.range (T+1) ×ˢ Finset.range (T+1)).finite_toSet).subset
    rintro ⟨a,b⟩ hab
    change lucas a + b^2 = T at hab
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    have := index_le a
    have := sq b
    omega
  simpa only [Set.ncard_coe_finset, hF] using Set.ncard_le_ncard hsub finite

end LucasTriples

#print axioms LucasTriples.arbitrarily_large
