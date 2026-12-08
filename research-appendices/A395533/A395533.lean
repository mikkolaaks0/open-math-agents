import OMAStatements.S_oeis_a395533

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

/-- Increment j visits exactly the numbers in its residue class, beginning at start j. -/
theorem contribution (n j : ℕ) (hjn : j ≤ rowLen n) :
    A237048 n j = (if start j ≡ n [MOD j] then 1 else 0) := by
  have hstart := (active_iff n j).mp hjn
  rcases Nat.even_or_odd j with ⟨k,hk⟩ | ⟨k,hk⟩
  · have he : j = 2*k := by omega
    have hs : start j = j*k+k := by
      unfold start
      rw [he,show (2*k)*(2*k+1) = 2*((2*k)*k+k) by ring]
      omega
    have hk' : k ≤ n := by omega
    have hmod : start j ≡ k [MOD j] := by simp [hs,Nat.ModEq, Nat.add_mod]
    have same : start j ≡ n [MOD j] ↔ j ∣ n - j/2 := by
      rw [show j/2=k by omega, ← Nat.modEq_iff_dvd' hk']
      exact ⟨fun e => hmod.symm.trans e, fun e => hmod.trans e⟩
    simp [A237048,show j % 2 ≠ 1 by omega,same]
  · have he : j = 2*k+1 := by omega
    have hs : start j = j*(k+1) := by
      unfold start
      rw [he,show (2*k+1)*(2*k+1+1) = 2*((2*k+1)*(k+1)) by ring]
      omega
    have hmod : start j ≡ 0 [MOD j] := Nat.modEq_zero_iff_dvd.mpr ⟨k+1,hs⟩
    have same : start j ≡ n [MOD j] ↔ j ∣ n := by
      rw [← Nat.modEq_zero_iff_dvd]
      exact ⟨fun e => e.symm.trans hmod, fun e => hmod.trans e.symm⟩
    simp [A237048,show j % 2 = 1 by omega,same]

theorem diagonal_sieve (n : ℕ) :
    T n (rowLen n) =
        ∑ j ∈ Finset.Icc 1 (rowLen n), (-1 : ℤ)^(j+1) *
          (if start j ≡ n [MOD j] then 1 else 0) := by
  unfold T
  apply Finset.sum_congr rfl
  intro j hj
  rw [contribution n j (Finset.mem_Icc.mp hj).2]

theorem run_start_iff (r k : ℕ) :
    IsStart r k ↔ 1 ≤ k ∧ (∀ i < r, T (k+i) (rowLen (k+i)) ≠ 0) ∧
      (k = 1 ∨ T (k-1) (rowLen (k-1)) = 0) ∧ T (k+r) (rowLen (k+r)) = 0 := by
  simp [IsStart,← Nat.not_odd_iff_even,odd_parts_iff]

/-- A single witnessed run of length 14 plus a certified length-13 gap suffice.
The later length-13 run ensures the natural infimum has the intended meaning. -/
theorem refute_of_gap {k₁₄ k₁₃ : ℕ} (h₁₄ : IsStart 14 k₁₄) (h₁₃ : IsStart 13 k₁₃)
    (hgap : ∀ k ≤ k₁₄, ¬ IsStart 13 k) :
    ¬ (∀ n : ℕ, 2 ≤ n → a n < a (n+1)) := by
  intro mono
  have hlo : a 14 ≤ k₁₄ := Nat.sInf_le (s := {k | IsStart 14 k}) h₁₄
  have hstart : IsStart 13 (a 13) :=
    Nat.sInf_mem (s := {k | IsStart 13 k}) ⟨k₁₃,h₁₃⟩
  exact hgap (a 13) (le_trans (mono 13 (by decide)).le hlo) hstart

end SRSVerification

namespace A395533Bridge

open OMA.S_oeis_a395533

/-- A start of length fourteen beats all earlier possible starts of length
thirteen. If thirteen never occurs, monotonicity at twelve already fails. -/
theorem disproof_of_gap {t : ℕ} (h14 : IsStart 14 t)
    (h13 : ∀ k < t, ¬ IsStart 13 k) : ¬ (type_of% @OMA.S_oeis_a395533.main) := by
  intro rising
  have pos : 0 < a 13 := (Nat.zero_le (a 12)).trans_lt (rising 12 (by decide))
  have exists13 : {k : ℕ | IsStart 13 k}.Nonempty := by
    by_contra hn
    have empty := Set.not_nonempty_iff_eq_empty.mp hn
    simp [a, empty] at pos
  have smallest : IsStart 13 (a 13) := Nat.sInf_mem exists13
  have bound : a 14 ≤ t := Nat.sInf_le h14
  exact h13 (a 13) ((rising 13 (by decide)).trans_le bound) smallest

end A395533Bridge

namespace A395533Certificate
open OMA.S_oeis_a395533

def products : List ℕ → List ℕ
  | [] => [1]
  | p::ps => let ds := products ps; ds ++ ds.map (p*·)

theorem mem_products_of_dvd (ps : List ℕ) (hp : ∀ p∈ps, Nat.Prime p) {d : ℕ}
    (hd : d ∣ ps.prod) : d ∈ products ps := by
  induction ps generalizing d with
  | nil => simpa [products] using Nat.dvd_one.mp hd
  | cons p ps ih =>
    have prime := hp p (by simp)
    have rest : ∀ q∈ps, Nat.Prime q := fun q hq => hp q (by simp [hq])
    rw [List.prod_cons] at hd
    simp only [products, List.mem_append, List.mem_map]
    by_cases he : p ∣ d
    · obtain ⟨e,rfl⟩ := he
      exact Or.inr ⟨e,ih rest ((Nat.dvd_of_mul_dvd_mul_left prime.pos) hd),rfl⟩
    · exact Or.inl (ih rest ((prime.coprime_iff_not_dvd.mpr he).symm.dvd_of_dvd_mul_left hd))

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

theorem support (n j : ℕ) (hj : j ≤ n) (hw : weight n j ≠ 0) : j ∣ 2*n := by
  unfold weight at hw
  split at hw
  · rename_i h
    by_cases hd : j∣n
    · exact dvd_mul_of_dvd_right hd _
    · simp [hd] at hw
  · rename_i h
    by_cases hd : j∣n-j/2
    · obtain ⟨k,hk⟩ := hd
      have evenj : 2*(j/2)=j := by omega
      have hsum : n = j*k+j/2 := by omega
      refine ⟨2*k+1,?_⟩
      calc 2*n = 2*(j*k + j/2) := congrArg (2*·) hsum
           _ = j*(2*k+1) := by rw [mul_add,evenj]; ring
    · simp [hd] at hw

def tally (n L : ℕ) (ps : List ℕ) : ℤ :=
  ∑ j ∈ (products ps).toFinset, if 1 ≤ j ∧ j ≤ L then weight n j else 0

theorem tally_eq {n L : ℕ} {ps : List ℕ} (hl : L ≤ n)
    (he : ps.prod = 2*n) (hp : ∀ p∈ps, Nat.Prime p) :
    T n L = tally n L ps := by
  classical
  unfold T tally
  simp_rw [weight_eq]
  rw [← Finset.sum_filter]
  apply Eq.symm
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
  · intro j hj hnot
    by_contra h
    have hd := support n j ((Finset.mem_Icc.mp hj).2.trans hl) h
    rw [← he] at hd
    exact hnot (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_products_of_dvd ps hp hd),
      Finset.mem_Icc.mp hj⟩)

end A395533Certificate

namespace A395533Certificate
open OMA.S_oeis_a395533

set_option maxRecDepth 16000 in
private theorem width5591723859 : T 5591723859 (rowLen 5591723859) = 0 := by
  rw [show rowLen 5591723859 = 105751 by decide +kernel,
    tally_eq (n := 5591723859) (L := 105751) (ps := [2,3,3,31,1259,15919]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width5591723860 : T 5591723860 (rowLen 5591723860) = 2 := by
  rw [show rowLen 5591723860 = 105751 by decide +kernel,
    tally_eq (n := 5591723860) (L := 105751) (ps := [2,2,2,5,10093,27701]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width5591723861 : T 5591723861 (rowLen 5591723861) = 2 := by
  rw [show rowLen 5591723861 = 105751 by decide +kernel,
    tally_eq (n := 5591723861) (L := 105751) (ps := [2,17,73,83,54287]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width5591723862 : T 5591723862 (rowLen 5591723862) = 2 := by
  rw [show rowLen 5591723862 = 105751 by decide +kernel,
    tally_eq (n := 5591723862) (L := 105751) (ps := [2,2,3,89,181,57853]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width5591723863 : T 5591723863 (rowLen 5591723863) = 2 := by
  rw [show rowLen 5591723863 = 105751 by decide +kernel,
    tally_eq (n := 5591723863) (L := 105751) (ps := [2,11,5519,92107]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width5591723864 : T 5591723864 (rowLen 5591723864) = 4 := by
  rw [show rowLen 5591723864 = 105751 by decide +kernel,
    tally_eq (n := 5591723864) (L := 105751) (ps := [2,2,2,2,19,37,809,1229]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width5591723865 : T 5591723865 (rowLen 5591723865) = 2 := by
  rw [show rowLen 5591723865 = 105751 by decide +kernel,
    tally_eq (n := 5591723865) (L := 105751) (ps := [2,3,5,7,13,131,31271]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width5591723866 : T 5591723866 (rowLen 5591723866) = 2 := by
  rw [show rowLen 5591723866 = 105751 by decide +kernel,
    tally_eq (n := 5591723866) (L := 105751) (ps := [2,2,113,113,347,631]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width5591723867 : T 5591723867 (rowLen 5591723867) = 2 := by
  rw [show rowLen 5591723867 = 105751 by decide +kernel,
    tally_eq (n := 5591723867) (L := 105751) (ps := [2,23,2543,95603]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width5591723868 : T 5591723868 (rowLen 5591723868) = 2 := by
  rw [show rowLen 5591723868 = 105751 by decide +kernel,
    tally_eq (n := 5591723868) (L := 105751) (ps := [2,2,2,3,3,3,3,439,39313]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width5591723869 : T 5591723869 (rowLen 5591723869) = 2 := by
  rw [show rowLen 5591723869 = 105751 by decide +kernel,
    tally_eq (n := 5591723869) (L := 105751) (ps := [2,41,1913,71293]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width5591723870 : T 5591723870 (rowLen 5591723870) = 2 := by
  rw [show rowLen 5591723870 = 105751 by decide +kernel,
    tally_eq (n := 5591723870) (L := 105751) (ps := [2,2,5,43,1979,6571]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width5591723871 : T 5591723871 (rowLen 5591723871) = 2 := by
  rw [show rowLen 5591723871 = 105751 by decide +kernel,
    tally_eq (n := 5591723871) (L := 105751) (ps := [2,3,109,211,81043]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width5591723872 : T 5591723872 (rowLen 5591723872) = 4 := by
  rw [show rowLen 5591723872 = 105751 by decide +kernel,
    tally_eq (n := 5591723872) (L := 105751) (ps := [2,2,2,2,2,2,7,53,449,1049]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width5591723873 : T 5591723873 (rowLen 5591723873) = 2 := by
  rw [show rowLen 5591723873 = 105751 by decide +kernel,
    tally_eq (n := 5591723873) (L := 105751) (ps := [2,60017,93169]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width5591723874 : T 5591723874 (rowLen 5591723874) = 0 := by
  rw [show rowLen 5591723874 = 105751 by decide +kernel,
    tally_eq (n := 5591723874) (L := 105751) (ps := [2,2,3,11,11,7702099]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

theorem witness14 : IsStart 14 5591723860 := by
  refine ⟨by decide, ?_, Or.inr ?_, ?_⟩
  · intro i hi
    apply (SRSVerification.odd_parts_iff _).mpr
    interval_cases i
    · exact ne_of_eq_of_ne width5591723860 (by decide)
    · exact ne_of_eq_of_ne width5591723861 (by decide)
    · exact ne_of_eq_of_ne width5591723862 (by decide)
    · exact ne_of_eq_of_ne width5591723863 (by decide)
    · exact ne_of_eq_of_ne width5591723864 (by decide)
    · exact ne_of_eq_of_ne width5591723865 (by decide)
    · exact ne_of_eq_of_ne width5591723866 (by decide)
    · exact ne_of_eq_of_ne width5591723867 (by decide)
    · exact ne_of_eq_of_ne width5591723868 (by decide)
    · exact ne_of_eq_of_ne width5591723869 (by decide)
    · exact ne_of_eq_of_ne width5591723870 (by decide)
    · exact ne_of_eq_of_ne width5591723871 (by decide)
    · exact ne_of_eq_of_ne width5591723872 (by decide)
    · exact ne_of_eq_of_ne width5591723873 (by decide)
  · exact Nat.not_odd_iff_even.mp (fun h => (SRSVerification.odd_parts_iff _).mp h width5591723859)
  · exact Nat.not_odd_iff_even.mp (fun h => (SRSVerification.odd_parts_iff _).mp h width5591723874)

end A395533Certificate

namespace A395533Certificate
open OMA.S_oeis_a395533

set_option maxRecDepth 16000 in
private theorem width11890646439 : T 11890646439 (rowLen 11890646439) = 0 := by
  rw [show rowLen 11890646439 = 154211 by decide +kernel,
    tally_eq (n := 11890646439) (L := 154211) (ps := [2,3,7,29,19524871]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width11890646440 : T 11890646440 (rowLen 11890646440) = 4 := by
  rw [show rowLen 11890646440 = 154211 by decide +kernel,
    tally_eq (n := 11890646440) (L := 154211) (ps := [2,2,2,2,5,31,457,20983]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width11890646441 : T 11890646441 (rowLen 11890646441) = 4 := by
  rw [show rowLen 11890646441 = 154211 by decide +kernel,
    tally_eq (n := 11890646441) (L := 154211) (ps := [2,89,139,881,1091]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width11890646442 : T 11890646442 (rowLen 11890646442) = 2 := by
  rw [show rowLen 11890646442 = 154211 by decide +kernel,
    tally_eq (n := 11890646442) (L := 154211) (ps := [2,2,3,3,11213,58913]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width11890646443 : T 11890646443 (rowLen 11890646443) = 2 := by
  rw [show rowLen 11890646443 = 154211 by decide +kernel,
    tally_eq (n := 11890646443) (L := 154211) (ps := [2,13,19,4421,10889]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width11890646444 : T 11890646444 (rowLen 11890646444) = 2 := by
  rw [show rowLen 11890646444 = 154211 by decide +kernel,
    tally_eq (n := 11890646444) (L := 154211) (ps := [2,2,2,23,1093,118249]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width11890646445 : T 11890646445 (rowLen 11890646445) = 4 := by
  rw [show rowLen 11890646445 = 154211 by decide +kernel,
    tally_eq (n := 11890646445) (L := 154211) (ps := [2,3,5,67,439,26951]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width11890646446 : T 11890646446 (rowLen 11890646446) = 2 := by
  rw [show rowLen 11890646446 = 154211 by decide +kernel,
    tally_eq (n := 11890646446) (L := 154211) (ps := [2,2,7,7,821,147787]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width11890646447 : T 11890646447 (rowLen 11890646447) = 2 := by
  rw [show rowLen 11890646447 = 154211 by decide +kernel,
    tally_eq (n := 11890646447) (L := 154211) (ps := [2,17,41,3217,5303]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width11890646448 : T 11890646448 (rowLen 11890646448) = 4 := by
  rw [show rowLen 11890646448 = 154211 by decide +kernel,
    tally_eq (n := 11890646448) (L := 154211) (ps := [2,2,2,2,2,3,79,97,32327]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width11890646449 : T 11890646449 (rowLen 11890646449) = 2 := by
  rw [show rowLen 11890646449 = 154211 by decide +kernel,
    tally_eq (n := 11890646449) (L := 154211) (ps := [2,11,13781,78439]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width11890646450 : T 11890646450 (rowLen 11890646450) = 2 := by
  rw [show rowLen 11890646450 = 154211 by decide +kernel,
    tally_eq (n := 11890646450) (L := 154211) (ps := [2,2,5,5,2069,114941]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width11890646451 : T 11890646451 (rowLen 11890646451) = 2 := by
  rw [show rowLen 11890646451 = 154211 by decide +kernel,
    tally_eq (n := 11890646451) (L := 154211) (ps := [2,3,3,3,37,2473,4813]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width11890646452 : T 11890646452 (rowLen 11890646452) = 2 := by
  rw [show rowLen 11890646452 = 154211 by decide +kernel,
    tally_eq (n := 11890646452) (L := 154211) (ps := [2,2,2,20717,143489]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

set_option maxRecDepth 16000 in
private theorem width11890646453 : T 11890646453 (rowLen 11890646453) = 0 := by
  rw [show rowLen 11890646453 = 154211 by decide +kernel,
    tally_eq (n := 11890646453) (L := 154211) (ps := [2,7,151,11249429]) (by decide) (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num1)]
  decide +kernel

theorem witness13 : IsStart 13 11890646440 := by
  refine ⟨by decide, ?_, Or.inr ?_, ?_⟩
  · intro i hi
    apply (SRSVerification.odd_parts_iff _).mpr
    interval_cases i
    · exact ne_of_eq_of_ne width11890646440 (by decide)
    · exact ne_of_eq_of_ne width11890646441 (by decide)
    · exact ne_of_eq_of_ne width11890646442 (by decide)
    · exact ne_of_eq_of_ne width11890646443 (by decide)
    · exact ne_of_eq_of_ne width11890646444 (by decide)
    · exact ne_of_eq_of_ne width11890646445 (by decide)
    · exact ne_of_eq_of_ne width11890646446 (by decide)
    · exact ne_of_eq_of_ne width11890646447 (by decide)
    · exact ne_of_eq_of_ne width11890646448 (by decide)
    · exact ne_of_eq_of_ne width11890646449 (by decide)
    · exact ne_of_eq_of_ne width11890646450 (by decide)
    · exact ne_of_eq_of_ne width11890646451 (by decide)
    · exact ne_of_eq_of_ne width11890646452 (by decide)
  · exact Nat.not_odd_iff_even.mp (fun h => (SRSVerification.odd_parts_iff _).mp h width11890646439)
  · exact Nat.not_odd_iff_even.mp (fun h => (SRSVerification.odd_parts_iff _).mp h width11890646453)

end A395533Certificate

namespace A395533Certificate

open OMA.S_oeis_a395533

/-- The finite exclusion is verified by the accompanying exhaustive programs. -/
theorem refutation_of_finite_exclusion
    (noEarly13 : ∀ k < 5591723860, ¬ IsStart 13 k) :
    ¬ (type_of% @OMA.S_oeis_a395533.main) :=
  A395533Bridge.disproof_of_gap witness14 noEarly13

end A395533Certificate
