import OMAReductions.R_mo_479382_R1
import Mathlib.Data.Nat.ChineseRemainder

open Finset

private theorem count_shift (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (w : ℕ → ℕ) (hw : ∀ p ∈ S, w p < p) (j : ℕ) :
    (∏ p ∈ S, w p) ≤ ((range (∏ p ∈ S, p)).filter
      fun a => ∀ p ∈ S, 1 ≤ (a+j)%p ∧ (a+j)%p ≤ w p).card := by
  classical
  let V := (p : S) → Fin (w p)
  let target := fun (f : V) (p : ℕ) => if h : p ∈ S then
    (f ⟨p,h⟩).val + 1 + (p - j%p) else 0
  have hn : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).ne_zero
  have hc : Set.Pairwise (S : Set ℕ) Nat.Coprime := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hne
  let witness := fun f : V => (Nat.chineseRemainderOfFinset (target f) id S hn hc).val
  have hres (f : V) (p : ℕ) (hp : p ∈ S) :
      (witness f + j)%p = (f ⟨p,hp⟩).val+1 := by
    have h := (Nat.chineseRemainderOfFinset (target f) id S hn hc).property p hp
    change witness f ≡ target f p [MOD p] at h
    simp only [target, dif_pos hp] at h
    let b := (f ⟨p,hp⟩).val+1
    have hj : j ≡ j%p [MOD p] := by simp [Nat.ModEq]
    have hmp : j%p ≤ p := (Nat.mod_lt _ (hS p hp).pos).le
    have HH : witness f + j ≡ b [MOD p] := calc
      witness f + j ≡ (b + (p - j%p)) + (j%p) [MOD p] := h.add hj
      _ = b+p := by omega
      _ ≡ b [MOD p] := by simp [Nat.ModEq]
    have hb : b < p := by
      have hv : (f ⟨p,hp⟩).val < w p := (f ⟨p,hp⟩).isLt
      have := hw p hp
      dsimp [b]
      omega
    exact (show (witness f + j)%p = b%p from HH).trans (Nat.mod_eq_of_lt hb)
  let good := (range (∏ p ∈ S, p)).filter
    fun a => ∀ p ∈ S, 1 ≤ (a+j)%p ∧ (a+j)%p ≤ w p
  let assign (f : V) : good := ⟨witness f, by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.chineseRemainderOfFinset_lt_prod (target f) id hn hc), ?_⟩
    intro p hp
    rw [hres f p hp]
    exact ⟨by omega, (f ⟨p,hp⟩).isLt⟩⟩
  have hi : Function.Injective assign := by
    intro f g he
    have hfg : witness f = witness g := congrArg Subtype.val he
    funext p
    apply Fin.ext
    have ha : (witness f + j)%p.val = (f p).val+1 := hres f p.val p.property
    have hb : (witness g + j)%p.val = (g p).val+1 := hres g p.val p.property
    rw [hfg] at ha
    omega
  have H := Fintype.card_le_of_injective assign hi
  simpa only [V, Fintype.card_pi, Fintype.card_fin, prod_coe_sort, Fintype.card_coe] using H

private theorem count_box (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (w : ℕ → ℕ) (hw : ∀ p ∈ S, w p < p) (L : ℕ) :
    L * (∏ p ∈ S, w p) ≤ ∑ a ∈ range (∏ p ∈ S, p),
      ((range L).filter (fun j => ∀ p ∈ S, 1 ≤ (a+j)%p ∧ (a+j)%p ≤ w p)).card := by
  classical
  let g := fun a j : ℕ => ∀ p ∈ S, 1 ≤ (a+j)%p ∧ (a+j)%p ≤ w p
  calc
    _ = ∑ _j ∈ range L, (∏ p ∈ S, w p) := by simp
    _ ≤ ∑ j ∈ range L, ((range (∏ p ∈ S, p)).filter (fun a => g a j)).card := by
      exact sum_le_sum (fun j _ => count_shift S hS w hw j)
    _ = _ := by
      simp only [card_filter]
      exact sum_comm

theorem OMA.solution : OMA.R_mo_479382_R1.H2 := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro k _
  let S := OMA.S_mo_479382.bigPrimes k
  let M := ∏ p ∈ S, p
  let W := fun (p : ℕ) => ⌊((p : ℝ) ^ (1-min (ε/2) (1/8)) - 1)/2⌋
  let L := ⌊(M : ℝ)^ε/2⌋.toNat
  let w := fun p => (W p).toNat
  have hpS : ∀ p ∈ S, Nat.Prime p := fun p hp => (mem_filter.mp hp).2.1
  have sizes (p : ℕ) (hp : p ∈ S) : 0 ≤ W p ∧ W p < (p : ℤ) := by
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (hpS p hp).one_le
    have he0 : 0 ≤ 1 - min (ε/2) (1/8) := by
      linarith [min_le_right (ε/2) (1/8 : ℝ)]
    have he1 : 1 - min (ε/2) (1/8) ≤ 1 := by
      have h := le_min (show 0 ≤ ε/2 by linarith) (show (0:ℝ) ≤ 1/8 by norm_num)
      linarith
    have hlo := Real.one_le_rpow hp1 he0
    have hhi := Real.rpow_le_rpow_of_exponent_le hp1 he1
    rw [Real.rpow_one] at hhi
    refine ⟨Int.floor_nonneg.mpr (by linarith), Int.floor_lt.mpr ?_⟩
    push_cast
    linarith
  have hcast (p : ℕ) (hp : p ∈ S) : (w p : ℤ) = W p := Int.toNat_of_nonneg (sizes p hp).1
  have hw (p : ℕ) (hp : p ∈ S) : w p < p := by
    have hal := (sizes p hp).2
    rw [← hcast p hp] at hal
    exact_mod_cast hal
  change (L:ℤ) * (∏ p ∈ S, W p) ≤ ∑ a ∈ range M,
    ((((range L).filter fun (j : ℕ) => ∀ p ∈ S, 1 ≤ ((a:ℤ) + (j:ℤ)) % p ∧
      ((a:ℤ) + (j:ℤ)) % p ≤ W p).card) : ℤ)
  calc
    _ = ((L * (∏ p ∈ S, w p) : ℕ) : ℤ) := by
      push_cast
      congr 1
      exact prod_congr rfl (fun p hp => (hcast p hp).symm)
    _ ≤ ((∑ a ∈ range M, ((range L).filter fun j =>
        ∀ p ∈ S, 1 ≤ (a+j)%p ∧ (a+j)%p ≤ w p).card : ℕ) : ℤ) := by
      exact_mod_cast count_box S hpS w hw L
    _ = _ := by
      rw [Nat.cast_sum]
      apply sum_congr rfl
      intro a _
      congr 2
      apply filter_congr
      intro j _
      constructor <;> intro h p hp
      · rw [← hcast p hp, ← Int.natCast_add, ← Int.natCast_mod]
        exact_mod_cast h p hp
      · have hv := h p hp
        rw [← hcast p hp, ← Int.natCast_add, ← Int.natCast_mod] at hv
        exact_mod_cast hv
