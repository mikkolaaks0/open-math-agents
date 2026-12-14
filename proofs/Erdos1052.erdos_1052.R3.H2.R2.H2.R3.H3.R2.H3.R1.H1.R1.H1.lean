import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1

-- The Euler product and divisor identities are supplied by the ancestors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72d818b89aabbf44cda3787fc7c941d319a81f23/reductions/Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H3.R1.H1.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72d818b89aabbf44cda3787fc7c941d319a81f23/reductions/Erdos1052.erdos_1052.R3.H2.R2.lean (via LTS Wiki)
namespace FourSimple

open Finset
open OMA.R_Erdos1052_erdos_1052_R3_H2_R2 (ucnt1052_formula ucnt1052_card_le)
open OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1
  (oddBound simple_collision mem_pf_of_pos euler)

private def fsS : Finset ℕ := {3,5,7,13}

private def fsCore (n : ℕ) : Prop :=
  ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)) = fsS

private def fsTail (n : ℕ) : Finset ℕ := (n.primeFactors.erase 2) \ fsS

private def fsMass (p e : ℕ) : ℚ := 1 + 1 / (p : ℚ) ^ e

private def fsSimpleMass : ℚ := ∏ p ∈ fsS, fsMass p 1

private def fsSquareMass : ℚ := ∏ p ∈ fsS, fsMass p 2

private theorem fsSmall {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)).card = 4)
    (ha : n.factorization 2 % 4 = 2) : 6 ≤ n.factorization 2 := by
  have two : 2 ∈ n.primeFactors := mem_pf_of_pos (by omega)
  have size := card_le_card (filter_subset (fun p => n.factorization p = 1)
    (n.primeFactors.erase 2))
  rw [hc, card_erase_of_mem two] at size
  have bound := ucnt1052_card_le n hn
  rw [← Nat.factorization_def _ Nat.prime_two] at bound
  omega

private theorem fsCoreEntry {n p : ℕ} (h : fsCore n) (hp : p ∈ fsS) :
    p ∈ n.primeFactors.erase 2 ∧ n.factorization p = 1 := by
  unfold fsCore at h
  rw [← h] at hp
  exact mem_filter.mp hp

private theorem fsTailEntry {n p : ℕ} (h : fsCore n) (hp : p ∈ fsTail n) :
    p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p := by
  obtain ⟨ho, ns⟩ := mem_sdiff.mp hp
  obtain ⟨ne, mem⟩ := mem_erase.mp ho
  have nz := Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support by
    rwa [Nat.support_factorization])
  have no : n.factorization p ≠ 1 := by
    intro eq
    apply ns
    unfold fsCore at h
    rw [← h]
    exact mem_filter.mpr ⟨ho,eq⟩
  exact ⟨Nat.prime_of_mem_primeFactors mem, ne, by omega⟩

private theorem fsMassPos (p e : ℕ) : 0 < fsMass p e := by
  unfold fsMass
  positivity

private theorem fsMassLe {p e b : ℕ} (hp : p.Prime) (hb : b ≤ e) :
    fsMass p e ≤ fsMass p b := by
  unfold fsMass
  have h : (1:ℚ) ≤ p := by exact_mod_cast hp.one_le
  exact add_le_add_right (one_div_le_one_div_of_le (by positivity : (0:ℚ) < (p:ℚ)^b)
    (pow_le_pow_right₀ h hb)) 1

-- The four simple odd primes contribute 128/65. Every other odd
-- prime enters with exponent at least two, if it enters at all.
private theorem fsBalance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h : fsCore n) (ha : 0 < n.factorization 2) :
    fsMass 2 (n.factorization 2) * fsSimpleMass *
      (∏ p ∈ fsTail n, fsMass p (n.factorization p)) = 2 := by
  let f (p : ℕ) := fsMass p (n.factorization p)
  have full : (∏ p ∈ n.primeFactors, f p) = 2 := by
    have num : (∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p)) = 2*(n:ℚ) := by
      exact_mod_cast ucnt1052_formula n hn
    have den : (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) = n := by
      exact_mod_cast (show ∏ p ∈ n.primeFactors, p^n.factorization p=n from
        Nat.prod_factorization_pow_eq_self hn.2.ne')
    have hq : (n:ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
    calc
      _ = ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
        refine prod_congr rfl fun p hp => ?_
        have h' : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
        unfold f fsMass
        field_simp
        ring
      _ = _ := by rw [prod_div_distrib, num, den]; field_simp
  have sub : fsS ⊆ n.primeFactors.erase 2 := fun _ hp => (fsCoreEntry h hp).1
  have fixed : (∏ p ∈ fsS, f p) = fsSimpleMass := by
    refine prod_congr rfl fun p hp => ?_
    unfold f
    rw [(fsCoreEntry h hp).2]
  rw [← mul_prod_erase _ f (mem_pf_of_pos ha), ← prod_sdiff sub, fixed] at full
  rw [mul_assoc, mul_comm fsSimpleMass]
  exact full

private theorem fsSix {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h : fsCore n) (ha : n.factorization 2 = 6) : n = 87360 := by
  have eq := fsBalance hn h (by omega)
  rw [ha, show fsMass 2 6 * fsSimpleMass = 2 by decide +kernel] at eq
  have empty : fsTail n = ∅ := by
    by_contra ht
    have strict : (∏ _ ∈ fsTail n, (1:ℚ)) <
        ∏ p ∈ fsTail n, fsMass p (n.factorization p) := by
      refine prod_lt_prod_of_nonempty (fun _ _ => one_pos) ?_ (nonempty_iff_ne_empty.mpr ht)
      intro p hp
      have := (fsTailEntry h hp).1.pos
      unfold fsMass
      exact lt_add_of_pos_right _ (by positivity)
    rw [prod_const_one] at strict
    linarith
  have support : n.primeFactors.erase 2 = fsS :=
    Subset.antisymm (sdiff_eq_empty_iff_subset.mp empty) fun _ hp => (fsCoreEntry h hp).1
  have prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn.2.ne'
  rw [← mul_prod_erase _ _ (mem_pf_of_pos (by omega : 0 < n.factorization 2)), ha, support] at prod
  have rest : (∏ p ∈ fsS, p ^ n.factorization p) = ∏ p ∈ fsS, p :=
    prod_congr rfl fun p hp => by rw [(fsCoreEntry h hp).2, pow_one]
  rw [rest] at prod
  exact prod.symm.trans (by decide +kernel)

-- If one summand has used the whole r-adic valuation of 2n,
-- none of the other local factors can be divisible by r.
private theorem fsNoMore {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) : ¬ r ^ (n.factorization r + 1) ∣ 2 * n := by
  intro hd
  have exp := (hr.pow_dvd_iff_le_factorization (by have := hn.2; omega : 2*n ≠ 0)).mp hd
  have nd : ¬r ∣ 2 := fun d => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d)
  rw [Nat.factorization_mul (by decide : 2≠0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd] at exp
  omega

private theorem fsUsed {n r j p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hj : j ∈ n.primeFactors)
    (dj : r ^ n.factorization r ∣ 1 + j ^ n.factorization j)
    (hp : p ∈ n.primeFactors) (ne : p ≠ j) : ¬ r ∣ 1 + p ^ n.factorization p := by
  intro dp
  apply fsNoMore hn hr hr2
  rw [← ucnt1052_formula n hn, pow_succ]
  let f (v : ℕ) := 1 + v ^ n.factorization v
  rw [← mul_prod_erase _ f hj, ← mul_prod_erase _ f (mem_erase.mpr ⟨ne,hp⟩)]
  exact mul_dvd_mul dj (dvd_mul_of_dvd_left dp _)

private theorem fsTen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h : fsCore n) (ha : n.factorization 2 = 10) : False := by
  apply fsNoMore hn (by decide : Nat.Prime 5) (by decide)
  rw [← ucnt1052_formula n hn, (fsCoreEntry h (by decide : 5 ∈ fsS)).2]
  have two : 2 ∈ n.primeFactors := mem_pf_of_pos (by omega)
  refine dvd_trans ?_ (dvd_prod_of_mem (fun p => 1+p^n.factorization p) two)
  rw [ha]
  decide

private theorem fsFive {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 1 + 2 ^ a := by
  rw [show a = 4 * (a / 4) + 2 by omega, pow_add, pow_mul]
  have h : (2^4:ℕ) ≡ 1 [MOD 5] := by decide
  apply Nat.modEq_zero_iff_dvd.mp
  exact ((((h.pow (a / 4)).mul_right (2^2)).add_left 1).trans (by rw [one_pow]; decide))


-- Adapt the finite support argument to exponent 6 using the sharper Euler bound.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72d818b89aabbf44cda3787fc7c941d319a81f23/reductions/Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H3.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72d818b89aabbf44cda3787fc7c941d319a81f23/reductions/Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H3.R1.H1.R1.lean (via LTS Wiki)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2600000 in
theorem force (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)).card = 4)
    (ha : 6 ≤ n.factorization 2) (hm : n.factorization 2 % 4 = 2) :
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)) = ({3,5,7,13} : Finset ℕ) := by
  let squareWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
  let small : Finset ℕ := {3,5,7,11,13,17,19,23}
  let bonus (p : ℕ) : ℚ := ((p:ℚ)^2+p)/((p:ℚ)^2+1)
  let Q (S : Finset ℕ) : ℚ := (12159/10000:ℚ)*(∏ p ∈ S,bonus p)*(24/23)^(4-S.card)
  have include_small (p : ℕ) (pr : p.Prime) (ne : p≠2) (bound : p≤23) : p∈small := by
    have check : ∀ t : Fin 24,t.val.Prime → t.val≠2 → t.val∈small := by decide +kernel
    exact check ⟨p,by omega⟩ pr ne

  have finite_cases (T : Finset ℕ) (sub : T⊆small) (hc : T.card≤4) (h : 128/65 ≤ Q T) :
      T={3,5,7,11} ∨ T={3,5,7,13} ∨ T={3,5,7,17} ∨ T={3,5,7,19} := by
    have cert : ∀ t ∈ small.powerset,t.card≤4 → 128/65 ≤ Q t →
      t={3,5,7,11} ∨ t={3,5,7,13} ∨ t={3,5,7,17} ∨ t={3,5,7,19} := by decide +kernel
    exact cert T (Finset.mem_powerset.mpr sub) hc h

  let abundance (n p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p
  have full (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
      (∏ p ∈ n.primeFactors,abundance n p)=2 := by
    have f := congrArg (fun m : ℕ => (m:ℚ)) (ucnt1052_formula n hn)
    push_cast at f
    have prod : (∏ p ∈ n.primeFactors,(p:ℚ)^n.factorization p) = n := by
      exact_mod_cast Nat.prod_factorization_pow_eq_self hn.2.ne'
    have div (p : ℕ) (h : p ∈ n.primeFactors) :
        abundance n p = (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
      have pp : (0:ℚ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
      dsimp only [abundance]
      field_simp
      ring
    rw [Finset.prod_congr rfl div,Finset.prod_div_distrib,f,prod]
    have nn : (0:ℚ)<n := by exact_mod_cast hn.2
    field_simp

  have odd_lower (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (a : 6≤n.factorization 2) :
      128/65 ≤ ∏ p ∈ n.primeFactors.erase 2,abundance n p := by
    have mem : 2∈n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
    have eq := full n hn
    rw [←Finset.mul_prod_erase n.primeFactors (abundance n) mem] at eq
    have lb : (64:ℚ) ≤ 2^n.factorization 2 :=
      (by norm_num : (64:ℚ)≤2^6).trans (pow_le_pow_right₀ (by norm_num) a)
    have wb : abundance n 2 ≤ 1+1/(64:ℚ) := by
      dsimp only [abundance]
      exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<64) lb)
    have non : 0≤∏ p ∈ n.primeFactors.erase 2,abundance n p :=
      Finset.prod_nonneg (fun p _ => by dsimp only [abundance]; positivity)
    have b := mul_le_mul_of_nonneg_right wb non
    rw [eq] at b
    linarith

  let oddPrimes (n : ℕ) := n.primeFactors.erase 2
  let simple (n : ℕ) := (oddPrimes n).filter (fun p => n.factorization p=1)

  have bonus_nonneg (p : ℕ) : 0≤bonus p := by dsimp only [bonus]; positivity

  have exact_bonus {p : ℕ} (pp : 0<p) : squareWeight p * bonus p = 1+1/(p:ℚ) := by
    have pos : (0:ℚ)<p := by exact_mod_cast pp
    dsimp only [squareWeight, bonus]
    field_simp


  have decompose (n : ℕ) :
      (∏ p ∈ oddPrimes n,abundance n p) ≤ (∏ p ∈ oddPrimes n,squareWeight p)*(∏ p ∈ simple n,bonus p) := by
    have eq : (∏ p ∈ simple n,bonus p) =
      ∏ p ∈ oddPrimes n,if n.factorization p=1 then bonus p else 1 := by simp only [simple,Finset.prod_filter]
    rw [eq,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun p _ => by dsimp [abundance]; positivity)
    intro p h
    have pf := Finset.mem_of_mem_erase (show p∈n.primeFactors.erase 2 from h)
    have pr := Nat.prime_of_mem_primeFactors pf
    have pp : (0:ℚ)<p := by exact_mod_cast pr.pos
    by_cases one : n.factorization p=1
    · simp only [one,if_true,exact_bonus pr.pos,abundance,pow_one,le_refl]
    · rw [if_neg one,mul_one]
      have ne : n.factorization p≠0 := Finsupp.mem_support_iff.mp pf
      have ee : 2≤n.factorization p := by omega
      dsimp [squareWeight,abundance]
      exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (by positivity : (0:ℚ)<(p:ℚ)^2)
        (pow_le_pow_right₀ (by exact_mod_cast pr.one_le) ee))

  have base_bound (m : ℕ) : (∏ p ∈ oddPrimes m, squareWeight p) ≤ 12159/10000 := by
    exact (oddBound _ fun p hp => ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp),
      ne_of_mem_erase hp⟩).le

  have screen (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (a : 6≤n.factorization 2)
      (hc : (simple n).card≤4) :
      simple n={3,5,7,11} ∨ simple n={3,5,7,13} ∨ simple n={3,5,7,17} ∨ simple n={3,5,7,19} := by
    let S := simple n
    change S.card≤4 at hc
    let T := S∩small
    have sub : T⊆S := Finset.inter_subset_left
    have ct := (Finset.card_le_card sub).trans hc
    have bound {p : ℕ} (m : p∈S\T) : bonus p ≤ 24/23 := by
      obtain ⟨ms,mt⟩ := Finset.mem_sdiff.mp m
      obtain ⟨hp,_⟩ := Finset.mem_filter.mp (show p∈simple n from ms)
      have pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have above : 23<p := lt_of_not_ge (fun le => mt (Finset.mem_inter.mpr
        ⟨ms,include_small p pr (Finset.ne_of_mem_erase hp) le⟩))
      have pos : (23:ℚ)<p := by exact_mod_cast above
      dsimp [bonus]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr pos.le) (show (0:ℚ)≤p by positivity)]
    have c : (S\T).card≤4-T.card := by rw [Finset.card_sdiff_of_subset sub]; omega
    have pro : (∏ p ∈ S\T,bonus p) ≤ (24/23:ℚ)^(4-T.card) := by
      calc
        _ ≤ ∏ _p ∈ S\T,(24/23:ℚ) := Finset.prod_le_prod (fun p _ => bonus_nonneg p) (fun _ m => bound m)
        _ = (24/23:ℚ)^(S\T).card := Finset.prod_const _
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) c
    have h := (odd_lower n hn a).trans (decompose n)
    change _ ≤ _*(∏ p ∈ S,bonus p) at h
    rw [←Finset.prod_sdiff (f:=bonus) sub] at h
    have lo : 128/65 ≤ Q T := by
      dsimp only [Q]
      rw [mul_assoc,mul_comm (∏ p ∈ T,bonus p)]
      exact h.trans (mul_le_mul (base_bound n) (mul_le_mul_of_nonneg_right pro
        (Finset.prod_nonneg (fun p _ => bonus_nonneg p)))
        (mul_nonneg (Finset.prod_nonneg (fun p _ => bonus_nonneg p))
          (Finset.prod_nonneg (fun p _ => bonus_nonneg p))) (by norm_num))
    have opts := finite_cases T Finset.inter_subset_right ct lo
    have four : T.card=4 := by rcases opts with z|z|z|z <;> rw [z] <;> decide
    have eq : S=T := (Finset.eq_of_subset_of_card_le sub (by omega)).symm
    rwa [show simple n=T from eq]

  -- Both 5 and a second prime congruent to -1 mod 3 would supply 3.
  have m {p : ℕ} (hp : p ∈ simple n) : p ∈ n.primeFactors ∧ n.factorization p = 1 := by
    obtain ⟨h, e⟩ := mem_filter.mp hp
    exact ⟨mem_of_mem_erase h, e⟩
  have exclude (p : ℕ) (ne : 5 ≠ p) (dp : 3 ∣ 1 + p)
      (t : 3 ∈ simple n) (f : 5 ∈ simple n) (u : p ∈ simple n) : False := by
    apply simple_collision hn Nat.prime_three (by decide) (m t).2 (m f).1 (m u).1 ne
    · rw [(m f).2]
      decide
    · rwa [(m u).2, pow_one]
  rcases screen n hn ha hc.le with z | z | z | z
  · exact (exclude 11 (by decide) (by decide) (z ▸ by decide) (z ▸ by decide) (z ▸ by decide)).elim
  · exact z
  · exact (exclude 17 (by decide) (by decide) (z ▸ by decide) (z ▸ by decide) (z ▸ by decide)).elim
  · -- The remaining rival 19 would supply 5 a second time.
    have h5 := m (p := 5) (z ▸ by decide)
    have h19 := m (p := 19) (z ▸ by decide)
    have h2 : 2 ∈ n.primeFactors := mem_pf_of_pos (by omega)
    exfalso
    apply simple_collision hn (by decide : Nat.Prime 5) (by decide) h5.2 h19.1 h2 (by decide)
    · rw [h19.2]
      decide
    · let k := n.factorization 2 / 4
      have e : n.factorization 2 = 4*k+2 := by dsimp [k]; omega
      rw [e, pow_add, pow_mul]
      have h : (2^4)^k ≡ 1 [MOD 5] := by
        simpa only [one_pow] using (show 2^4 ≡ 1 [MOD 5] by decide).pow k
      exact Nat.dvd_of_mod_eq_zero (show 1+(2^4)^k*2^2 ≡ 0 [MOD 5] from
        ((h.mul_right (2^2)).add_left 1).trans (by decide))



-- The certificate lists primes whose square cannot be an exact prime
-- power of n. A forbidden cube raises the minimum allowed exponent to four.
-- In the first pass we additionally forbid a single hypothetical missing
-- square. In the second pass 13 and 29 have been fully accounted for.
private def fsBlocked (late : Bool) (p e : ℕ) : Bool :=
  let v := 1 + p ^ e
  v % 3 == 0 || v % 5 == 0 || v % 7 == 0 ||
    (late && !(p == 31) && !(p == 41) && (v % 13 == 0 || v % 29 == 0))

private def fsExp (late : Bool) (p : ℕ) : ℕ :=
  if fsBlocked late p 3 then 4 else 3

private def fsTrial : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && fsTrial f x (d + 2))

private theorem fsTrialSound : ∀ f x d, fsTrial f x d = true →
    ∀ m, d ≤ m → m ≤ x.sqrt → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero => intro x d h; simp [fsTrial] at h
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [fsTrial, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact False.elim ((Nat.sqrt_lt.mpr h).not_ge (hm.trans hmx))
    · rcases hm.eq_or_lt with rfl | hlt
      · omega
      exact ih x (d + 2) h2 m (by omega) hmx (by omega)

private def fsPrime (x : ℕ) : Bool :=
  Nat.blt 2 x && Nat.blt 0 (x % 2) && fsTrial 100 x 3

private theorem fsPrimeSound {x : ℕ} (h : fsPrime x = true) : x.Prime := by
  simp only [fsPrime, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hx, odd⟩, ht⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨hx.le, ?_⟩
  intro m hm hs hd
  have hn : ¬ 2 ∣ m := fun e => odd.ne' (Nat.mod_eq_zero_of_dvd (e.trans hd))
  exact fsTrialSound _ _ _ ht m (by omega) hs (by omega) (Nat.mod_eq_zero_of_dvd hd)

private def fsCheck (late : Bool) (pin : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, p :: ps =>
    Nat.blt b p && fsPrime p && (p == pin || fsBlocked late p 2) && fsCheck late pin p ps

private theorem fsCheckSound {late : Bool} {pin b : ℕ} {l : List ℕ}
    (h : fsCheck late pin b l = true) :
    l.Nodup ∧ ∀ p ∈ l, b < p ∧ p.Prime ∧ (p = pin ∨ fsBlocked late p 2 = true) := by
  induction l generalizing b with
  | nil => simp
  | cons p l ih =>
    simp only [fsCheck, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hb, hp⟩, hf⟩, ht⟩ := h
    obtain ⟨nd, rest⟩ := ih ht
    refine ⟨List.nodup_cons.mpr ⟨fun hm => (lt_irrefl p) (rest p hm).1,nd⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ⟨hb, fsPrimeSound hp, hf⟩
    · exact ⟨hb.trans (rest x hm).1,(rest x hm).2⟩

-- All scores use directed upward rounding at each multiplication.
-- The proof below bounds the exact rational product by score / 10^12.
private def fsScore (late : Bool) : List ℕ → ℕ
  | [] => 1000000000000
  | p :: ps =>
    let m := p ^ fsExp late p
    fsScore late ps * p ^ 2 * (m + 1) / ((p ^ 2 + 1) * m) + 1

private def fsCertificate (late : Bool) (pin cap : ℕ) : Prop :=
  ∃ ps : List ℕ, fsCheck late pin 13 ps = true ∧ fsScore late ps ≤ cap

-- A tighter rational endpoint for the product from the parent reduction.
private theorem fsSharp (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    (∏ p ∈ S, fsMass p 2) ≤ (12158543:ℚ)/10000000 := by
  let P := (insert 2 S).subtype Nat.Prime
  have ha : (∏ p ∈ P, ((1:ℝ)+1/(p:ℝ)^2)) ≤ 15/Real.pi^2 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds euler
    filter_upwards [Filter.eventually_ge_atTop P] with T hT
    exact Finset.prod_le_prod_of_subset_of_one_le hT (fun p _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
  have eq : (∏ p ∈ P, (1+1/(p:ℝ)^2)) =
      ∏ p ∈ insert 2 S, (1+1/(p:ℝ)^2) := by
    apply Finset.prod_subtype_of_mem (fun p : ℕ => (1:ℝ)+1/(p:ℝ)^2)
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact Nat.prime_two
    · exact (hS p h).1
  rw [eq, Finset.prod_insert (by intro h; exact (hS 2 h).2 rfl)] at ha
  have hp := Real.pi_gt_d20
  have hp2 : (3.14159265 : ℝ)^2 < Real.pi^2 := by nlinarith [sq_nonneg (Real.pi-3.14159265)]
  have hb : 15 / Real.pi^2 < (5/4:ℝ)*(12158543/10000000) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hz := ha.trans_lt hb
  norm_num at hz
  unfold fsMass
  apply Rat.cast_le (K := ℝ) |>.mp
  push_cast
  linarith

private def fsLoss (late : Bool) (p : ℕ) : ℚ :=
  fsMass p (fsExp late p) / fsMass p 2

private theorem fsRound (late : Bool) (p v : ℕ) (hp : 0 < p) :
    fsLoss late p * (v : ℚ) ≤
    ((v * p ^ 2 * (p ^ fsExp late p + 1) / ((p ^ 2 + 1) * p ^ fsExp late p) + 1 : ℕ) : ℚ) := by
  let e := fsExp late p
  let V := v * p ^ 2 * (p ^ e + 1) / ((p ^ 2 + 1) * p ^ e) + 1
  have h : (v:ℚ) * p ^ 2 * ((p:ℚ) ^ e + 1) ≤
      ((p:ℚ) ^ 2 + 1) * (p:ℚ) ^ e * (V:ℚ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (v * p ^ 2 * (p ^ e + 1))
      (by positivity : 0 < (p ^ 2 + 1) * p ^ e)).le
  have id : fsLoss late p * (v:ℚ) =
      (v:ℚ) * p ^ 2 * ((p:ℚ) ^ e + 1) / (((p:ℚ) ^ 2 + 1) * (p:ℚ) ^ e) := by
    change (1 + 1 / (p:ℚ) ^ e) / (1 + 1 / (p:ℚ) ^ 2) * v = _
    field_simp
  rw [id, div_le_iff₀ (by positivity)]
  exact h.trans_eq (mul_comm _ _)

private theorem fsScoreBound (late : Bool) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 0 < p) :
    (ps.map (fsLoss late)).prod ≤ (fsScore late ps : ℚ) / 1000000000000 := by
  induction ps with
  | nil => norm_num [fsScore]
  | cons p ps ih =>
    rw [List.map_cons, List.prod_cons]
    have h := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have pos : 0 ≤ fsLoss late p := div_nonneg
      (fsMassPos _ _).le (fsMassPos _ _).le
    apply (mul_le_mul_of_nonneg_left h pos).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (fsRound late p _ (hp p (List.mem_cons_self ..))) (by norm_num)

private theorem fsSieve {n : ℕ} (h : fsCore n) (late : Bool)
    (D : Finset ℕ)
    (primeD : ∀ p ∈ D, 13 < p ∧ p.Prime)
    (exponent : ∀ p ∈ D, p ∈ fsTail n → fsExp late p ≤ n.factorization p) :
    (∏ p ∈ fsTail n, fsMass p (n.factorization p)) * fsSquareMass ≤
      (12158543/10000000 : ℚ) * ∏ p ∈ D, fsLoss late p := by
  let U := fsTail n ∪ D
  have data (p : ℕ) (hp : p ∈ U) : p.Prime ∧ p ≠ 2 ∧ p ∉ fsS := by
    rcases mem_union.mp hp with hT | hD
    · exact ⟨(fsTailEntry h hT).1, (fsTailEntry h hT).2.1, (mem_sdiff.mp hT).2⟩
    · obtain ⟨gt,pr⟩ := primeD p hD
      refine ⟨pr,by omega,?_⟩
      simp only [fsS, mem_insert, mem_singleton]
      omega
  have dis : Disjoint U fsS := disjoint_left.mpr fun p hp => (data p hp).2.2
  have odd : ∀ p ∈ U ∪ fsS, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases mem_union.mp hp with hu | hs
    · exact ⟨(data p hu).1,(data p hu).2.1⟩
    · exact (show ∀ x ∈ fsS, x.Prime ∧ x ≠ 2 by decide +kernel) p hs
  have squares := fsSharp _ odd
  rw [prod_union dis] at squares
  let W (p : ℕ) := fsMass p 2 * (if p ∈ D then fsLoss late p else 1)
  have ws (p : ℕ) : W p = fsMass p (if p ∈ D then fsExp late p else 2) := by
    unfold W fsLoss
    split_ifs
    · field_simp [(fsMassPos p 2).ne']
    · rw [mul_one]
  have hw (p : ℕ) : 1 ≤ W p := by
    rw [ws]
    unfold fsMass
    exact le_add_of_nonneg_right (by positivity)
  have localLe : (∏ p ∈ fsTail n, fsMass p (n.factorization p)) ≤ ∏ p ∈ U, W p := by
    refine le_trans ?_ (prod_mono_set_of_one_le hw (show fsTail n ⊆ U from subset_union_left))
    refine prod_le_prod (fun p _ => (fsMassPos _ _).le) fun p hp => ?_
    rw [ws]
    apply fsMassLe (fsTailEntry h hp).1
    split_ifs with hd
    · exact exponent p hd hp
    · exact (fsTailEntry h hp).2.2
  have filt : U.filter (fun p => p ∈ D) = D := by
    ext p
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_union_right _ h,h⟩⟩
  unfold W at localLe
  rw [prod_mul_distrib, ← prod_filter, filt] at localLe
  apply (mul_le_mul_of_nonneg_right localLe
    (show 0 ≤ fsSquareMass from prod_nonneg fun _ _ => (fsMassPos _ _).le)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right squares
    (prod_nonneg fun _ _ => div_nonneg (fsMassPos _ _).le (fsMassPos _ _).le)

private def fsLocks (n : ℕ) : Prop :=
  n.factorization 29 = 2 ∧ n.factorization 31 = 2 ∧ n.factorization 41 = 2

private theorem fsBlockedSound {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h : fsCore n) (ha : 0 < n.factorization 2) (hm : n.factorization 2 % 4 = 2)
    (hp : p ∈ fsTail n) (gt : 13 < p)
    {late : Bool} (hl : late = true → fsLocks n) :
    fsBlocked late p (n.factorization p) ≠ true := by
  intro hb
  obtain ⟨h5, e5⟩ := fsCoreEntry h (by decide : 5 ∈ fsS)
  obtain ⟨h13, e13⟩ := fsCoreEntry h (by decide : 13 ∈ fsS)
  have e3 := (fsCoreEntry h (by decide : 3 ∈ fsS)).2
  have e7 := (fsCoreEntry h (by decide : 7 ∈ fsS)).2
  have hp' := mem_of_mem_erase (mem_sdiff.mp hp).1
  simp only [fsBlocked, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
  rcases hb with ((d | d) | d) | ⟨⟨⟨hL,n31⟩,n41⟩, d⟩
  · exact fsUsed hn Nat.prime_three (by decide) (mem_of_mem_erase h5)
      (by rw [e3,e5]; decide) hp' (by omega) (Nat.dvd_of_mod_eq_zero d)
  · exact fsUsed hn (by decide : Nat.Prime 5) (by decide) (mem_pf_of_pos ha)
      (by rw [e5,pow_one]; exact fsFive hm) hp' (by omega) (Nat.dvd_of_mod_eq_zero d)
  · exact fsUsed hn (by decide : Nat.Prime 7) (by decide) (mem_of_mem_erase h13)
      (by rw [e7,e13]; decide) hp' (by omega) (Nat.dvd_of_mod_eq_zero d)
  · obtain ⟨e29,e31,e41⟩ := hl hL
    rcases d with d | d
    · have ne : p ≠ 31 := by intro eq; subst p; contradiction
      exact fsUsed hn (by decide : Nat.Prime 13) (by decide)
        (mem_pf_of_pos (by omega : 0 < n.factorization 31))
        (by rw [e13,e31]; decide) hp' ne (Nat.dvd_of_mod_eq_zero d)
    · have ne : p ≠ 41 := by intro eq; subst p; contradiction
      exact fsUsed hn (by decide : Nat.Prime 29) (by decide)
        (mem_pf_of_pos (by omega : 0 < n.factorization 41))
        (by rw [e29,e41]; decide) hp' ne (Nat.dvd_of_mod_eq_zero d)

private theorem fsContradiction {n b pin cap : ℕ} {late : Bool}
    (hn : Erdos1052.IsUnitaryPerfect n) (h : fsCore n)
    (ha : b ≤ n.factorization 2) (hm : n.factorization 2 % 4 = 2)
    (hl : late = true → fsLocks n)
    (miss : n.factorization pin ≠ 2)
    (cert : fsCertificate late pin cap)
    (small : fsMass 2 b * fsSimpleMass *
      ((12158543/10000000:ℚ) * ((cap:ℚ) / 1000000000000)) < 2 * fsSquareMass) : False := by
  obtain ⟨ps, chk, score⟩ := cert
  obtain ⟨nd, valid⟩ := fsCheckSound chk
  have hD (p : ℕ) (hp : p ∈ ps.toFinset) : 13 < p ∧ p.Prime :=
    let v := valid p (List.mem_toFinset.mp hp)
    ⟨v.1,v.2.1⟩
  have exponent (p : ℕ) (hp : p ∈ ps.toFinset) (ht : p ∈ fsTail n) :
      fsExp late p ≤ n.factorization p := by
    obtain ⟨gt,_,test⟩ := valid p (List.mem_toFinset.mp hp)
    have no := fsBlockedSound hn h (by omega) hm ht gt hl
    have low := (fsTailEntry h ht).2.2
    have ns : n.factorization p ≠ 2 := by
      intro eq
      rcases test with rfl | d
      · exact miss eq
      · rw [eq] at no
        exact no d
    unfold fsExp
    split_ifs with cb
    · have nc : n.factorization p ≠ 3 := by
        intro eq
        rw [eq] at no
        exact no cb
      omega
    · omega
  have sieve := fsSieve h late ps.toFinset hD exponent
  rw [List.prod_toFinset _ nd] at sieve
  have loss := fsScoreBound late ps (fun p hp => by have := (valid p hp).1; omega)
  have v : (fsScore late ps : ℚ) ≤ cap := by exact_mod_cast score
  have bound := sieve.trans (mul_le_mul_of_nonneg_left
    (loss.trans (div_le_div_of_nonneg_right v (by norm_num))) (by norm_num))
  have fac := mul_le_mul_of_nonneg_right (fsMassLe Nat.prime_two ha)
    (show 0 ≤ fsSimpleMass from prod_nonneg fun _ _ => (fsMassPos _ _).le)
  have pos : 0 ≤ fsMass 2 b * fsSimpleMass :=
    mul_nonneg (fsMassPos _ _).le (prod_nonneg fun _ _ => (fsMassPos _ _).le)
  have impossible := (mul_le_mul fac bound (mul_nonneg
      (prod_nonneg fun _ _ => (fsMassPos _ _).le)
      (prod_nonneg fun _ _ => (fsMassPos _ _).le)) pos).trans_lt small
  rw [← mul_assoc, fsBalance hn h (by omega)] at impossible
  exact lt_irrefl _ impossible


set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem fsTable29 : fsCertificate false 29 990700000000 := by
  refine ⟨[
    17, 23, 29, 37, 43, 47, 53, 67, 73, 83, 97, 103,
    107, 113, 127, 137, 157, 163, 167, 173, 193, 197, 223, 227,
    233, 257, 263, 277, 283, 293, 307, 313, 317, 337, 347, 353], ?_⟩
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem fsTable31 : fsCertificate false 31 990700000000 := by
  refine ⟨[
    17, 23, 31, 37, 43, 47, 53, 67, 73, 83, 97, 103,
    107, 113, 127, 137, 157, 163, 167, 173, 193, 197, 223, 227,
    233, 257, 263, 277, 283, 293, 307, 313, 317, 337, 347, 353], ?_⟩
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem fsTable41 : fsCertificate false 41 990700000000 := by
  refine ⟨[
    17, 23, 37, 41, 43, 47, 53, 67, 73, 83, 97, 103,
    107, 113, 127, 137, 157, 163, 167, 173, 193, 197, 223, 227,
    233, 257, 263, 277, 283, 293, 307, 313, 317, 337, 347, 353], ?_⟩
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem fsTable0 : fsCertificate true 0 990783100000 := by
  refine ⟨[
    17, 23, 37, 43, 47, 53, 67, 73, 83, 97, 103, 107,
    109, 113, 127, 137, 151, 157, 163, 167, 173, 191, 193, 197,
    223, 227, 229, 233, 239, 257, 263, 277, 281, 283, 293, 307,
    313, 317, 331, 337, 347, 353, 359, 367, 373, 383, 389, 397,
    421, 433, 443, 457, 463, 467, 487, 499, 503, 523, 541, 547,
    557, 563, 577, 587, 593, 607, 613, 617, 619, 643, 647, 653,
    673, 677, 683, 727, 733, 743, 757, 773, 787, 797, 811, 823,
    827, 829, 853, 857, 863, 877, 883, 887, 907, 911, 937, 941,
    947, 953, 967, 977, 983, 997, 1009, 1013, 1019, 1033, 1061, 1063,
    1087, 1093, 1097, 1103, 1117, 1123, 1153, 1163, 1187, 1193, 1201, 1213,
    1217, 1223, 1237, 1259, 1277, 1279, 1283, 1297, 1303, 1307, 1321, 1327,
    1367, 1373, 1399, 1409, 1423, 1427, 1433, 1447, 1451, 1453, 1483, 1487,
    1493, 1523, 1543, 1549, 1553, 1567, 1583, 1597, 1607, 1613, 1627, 1637,
    1657, 1663, 1667, 1669, 1693, 1697, 1699, 1721, 1723, 1733, 1747, 1753,
    1777, 1783, 1787, 1789, 1823, 1847, 1867, 1873, 1877, 1907, 1913, 1931,
    1933, 1973, 1987, 1993, 1997, 2003, 2017, 2027, 2053, 2063, 2083, 2087,
    2111, 2113, 2129, 2137, 2143, 2153, 2179, 2203, 2207, 2213, 2221, 2237,
    2243, 2267, 2273, 2287, 2293, 2297, 2309, 2333, 2347, 2357, 2371, 2377,
    2383, 2393, 2417, 2423, 2437, 2447, 2467, 2473, 2477, 2503, 2543, 2557,
    2579, 2593, 2617, 2621, 2633, 2647, 2657, 2663, 2677, 2683, 2687, 2693,
    2699, 2707, 2713, 2753, 2767, 2777, 2797, 2801, 2803, 2833, 2837, 2843,
    2857, 2887, 2897, 2903, 2917, 2927, 2953, 2957, 2963, 2969, 2999, 3011,
    3023, 3037, 3067, 3083, 3089, 3137, 3163, 3167, 3187, 3203, 3217, 3229,
    3253, 3257, 3271, 3307, 3313, 3323, 3343, 3347, 3359, 3373, 3407, 3413,
    3433, 3457, 3463, 3467, 3517, 3527, 3533, 3541, 3547, 3557, 3583, 3593,
    3607, 3613, 3617, 3623, 3637, 3643, 3671, 3673, 3677, 3697, 3727, 3733,
    3739, 3767, 3793, 3797, 3803, 3823, 3833, 3847, 3853, 3863, 3877, 3907,
    3917, 3923, 3931, 3943, 3947, 3967, 4003, 4007, 4013, 4019, 4027, 4051,
    4057, 4073, 4093, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4217,
    4243, 4253, 4259, 4273, 4283, 4297, 4327, 4337, 4357, 4363, 4373, 4391,
    4397, 4423, 4441, 4447, 4451, 4457, 4463, 4483, 4493, 4507, 4513, 4517,
    4519, 4523, 4547, 4567, 4583, 4597, 4603, 4637, 4643, 4649, 4657, 4663,
    4673, 4703, 4723, 4733, 4783, 4787, 4789, 4793, 4813, 4817, 4831, 4877,
    4889, 4903, 4909, 4919, 4933, 4937, 4943, 4957, 4967, 4973, 4987, 4993,
    5003, 5023, 5039, 5077, 5087, 5101, 5107, 5113, 5147, 5153, 5167, 5179,
    5197, 5227, 5231, 5233, 5237, 5261, 5273, 5297, 5303, 5309, 5323, 5333,
    5347, 5351, 5387, 5393, 5407, 5413, 5417, 5437, 5443, 5477, 5483, 5503,
    5507, 5527, 5557, 5563, 5569, 5573, 5623, 5647, 5653, 5657, 5683, 5689,
    5693, 5701, 5717, 5737, 5741, 5743, 5783, 5807, 5813, 5827, 5843, 5857,
    5867, 5881, 5897, 5903, 5923, 5927, 5953, 5987, 6007, 6011, 6037, 6043,
    6047, 6053, 6067, 6073, 6079, 6089, 6113, 6131, 6133, 6143, 6163, 6173,
    6197, 6203, 6217, 6247, 6257, 6263, 6271, 6277, 6287, 6317, 6323, 6337,
    6343, 6353, 6367, 6373, 6397, 6421, 6427, 6469, 6473, 6521, 6547, 6553,
    6563, 6571, 6577, 6599, 6607, 6637, 6653, 6661, 6673, 6703, 6733, 6737,
    6763, 6781, 6791, 6793, 6803, 6823, 6827, 6833, 6857, 6863, 6869, 6883,
    6907, 6911, 6917, 6947, 6967, 6977, 6983, 6997, 7001, 7013, 7027, 7043,
    7057, 7103, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7237, 7243,
    7247, 7253, 7283, 7297, 7307, 7333, 7349, 7393, 7417, 7433, 7457, 7477,
    7487, 7499, 7507, 7517, 7523, 7537, 7547, 7561, 7573, 7577, 7583, 7603,
    7607, 7639, 7643, 7649, 7673, 7687, 7691, 7703, 7717, 7723, 7727, 7753,
    7757, 7789, 7793, 7817, 7823, 7853, 7867, 7873, 7877, 7883, 7907, 7927,
    7933, 7937, 7951, 7963, 7993, 8017, 8039, 8053, 8081, 8087, 8093, 8117,
    8123, 8147, 8161, 8167, 8219, 8221, 8233, 8237, 8243, 8263, 8273, 8287,
    8293, 8297, 8311, 8317, 8353, 8363, 8369, 8377, 8387, 8419, 8423, 8429,
    8443, 8447, 8467, 8513, 8527, 8537, 8543, 8563, 8573, 8597, 8623, 8627,
    8647, 8663, 8677, 8689, 8693, 8707, 8713, 8731, 8737, 8741, 8747, 8753,
    8783, 8803, 8807, 8819, 8837, 8861, 8863, 8867, 8887, 8893, 8923, 8933,
    8963, 9001, 9007, 9013, 9043, 9067, 9103, 9127, 9133, 9137, 9157, 9173,
    9181, 9187, 9199, 9203, 9209, 9227, 9239, 9257, 9277, 9283, 9293, 9323,
    9337, 9343, 9377, 9391, 9397, 9403, 9413, 9433, 9437, 9463, 9467, 9473,
    9497, 9511, 9521, 9533, 9547, 9587, 9613, 9623, 9643, 9677, 9697, 9719,
    9733, 9743, 9767, 9781, 9787, 9803, 9817, 9833, 9857, 9859, 9883, 9887,
    9901, 9907, 9923, 9967, 9973, 10007, 10037, 10067, 10093, 10103, 10133, 10163,
    10177, 10193, 10223, 10243, 10247, 10253, 10267, 10273, 10301, 10303, 10313, 10333,
    10337, 10343, 10357, 10369, 10399, 10427, 10433, 10453, 10457, 10463, 10477, 10487,
    10499, 10513, 10567, 10597, 10607, 10613, 10627, 10631, 10639, 10657, 10663, 10667,
    10687, 10691, 10723, 10733, 10753, 10771, 10837, 10847, 10853, 10867, 10883, 10889,
    10903, 10937, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11071,
    11083, 11087, 11093, 11113, 11117, 11119, 11149, 11159, 11173, 11177, 11197, 11213,
    11243, 11257, 11273, 11279, 11287, 11317, 11351, 11353, 11383, 11393, 11423, 11437,
    11443, 11447, 11467, 11471, 11483, 11497, 11503, 11527, 11549, 11587, 11593, 11597,
    11617, 11633, 11657, 11677, 11699, 11717, 11731, 11743, 11777, 11783, 11807, 11813,
    11827, 11833, 11863, 11867, 11887, 11897, 11903, 11923, 11927, 11933, 11939, 11953,
    11981, 11987, 12007, 12037, 12043, 12073, 12097, 12107, 12113, 12143, 12157, 12163,
    12197, 12203, 12227, 12241, 12251, 12253, 12263, 12277, 12323, 12329, 12343, 12347,
    12373, 12377, 12413, 12433, 12437, 12457, 12473, 12487, 12497, 12503, 12511, 12517,
    12527, 12547, 12553, 12569, 12577, 12583, 12589, 12613, 12637, 12641, 12647, 12653,
    12697, 12703, 12713, 12743, 12757, 12763, 12823, 12853, 12893, 12907, 12917, 12923,
    12953, 12967, 12973, 12979, 12983, 13003, 13007, 13009, 13033, 13037, 13043, 13063,
    13093, 13099, 13103, 13109, 13127, 13147, 13151, 13163, 13177, 13183, 13187, 13217,
    13229, 13241, 13267, 13291, 13297, 13313, 13327, 13337, 13367, 13381, 13397, 13411,
    13417, 13421, 13457, 13463, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567,
    13577, 13597, 13613, 13619, 13627, 13633, 13681, 13687, 13693, 13697, 13723, 13729,
    13757, 13759, 13763, 13807, 13873, 13877, 13879, 13883, 13903, 13907, 13913, 13931,
    13933, 13963, 13967, 13997, 14009, 14033, 14057, 14071, 14083, 14087, 14107, 14143,
    14149, 14153, 14173, 14177, 14197, 14207, 14243, 14251, 14293, 14303, 14321, 14323,
    14327, 14347, 14387, 14401, 14407, 14423, 14437, 14447, 14461, 14503, 14533, 14537,
    14543, 14557, 14563, 14591, 14593, 14627, 14633, 14653, 14657, 14669, 14683, 14713,
    14717, 14723, 14737, 14747, 14753, 14767, 14783, 14797, 14813, 14827, 14831, 14843,
    14851, 14867, 14887, 14897, 14923, 14929, 14947, 14957, 14983, 15013, 15017, 15053,
    15073, 15077, 15083, 15101, 15107, 15121, 15137, 15173, 15187, 15193, 15217, 15227,
    15233, 15241, 15263, 15271, 15277, 15287, 15307, 15313, 15319, 15329, 15361, 15373,
    15377, 15383, 15413, 15427, 15439, 15443, 15467, 15473, 15493, 15497, 15527, 15569,
    15583, 15607, 15619, 15643, 15647, 15667, 15683, 15727, 15733, 15737, 15761, 15767,
    15773, 15787, 15797, 15803, 15817, 15823, 15877, 15881, 15887, 15907, 15913, 15923,
    15937, 15959, 15973, 15991, 16007, 16033, 16057, 16063, 16067, 16073, 16087, 16097,
    16103, 16127, 16141, 16183, 16187, 16193, 16217, 16223, 16229, 16253, 16267, 16273,
    16333, 16339, 16349, 16363, 16411, 16417, 16427, 16433, 16447, 16453, 16477, 16487,
    16493, 16547, 16553, 16567, 16573, 16603, 16607, 16619, 16633, 16657, 16661, 16673,
    16693, 16703, 16747, 16763, 16787, 16823, 16843, 16879, 16883, 16903, 16921, 16927,
    16931, 16937, 16943, 16963, 16987, 16993, 17011, 17027, 17033, 17047, 17053, 17077,
    17093, 17107, 17117, 17123, 17137, 17167, 17183, 17191, 17203, 17207, 17209, 17257,
    17293, 17317, 17321, 17327, 17333, 17359, 17377, 17383, 17387, 17389, 17393, 17417,
    17443, 17467, 17477, 17483, 17497, 17519, 17573, 17581, 17597, 17623, 17627, 17657,
    17659, 17683, 17707, 17713, 17737, 17747, 17783, 17789, 17807, 17827, 17837, 17863,
    17881, 17903, 17909, 17923, 17939, 17957, 17971, 17977, 17987, 18013, 18043, 18047,
    18049, 18077, 18097, 18127, 18133, 18143, 18169, 18217, 18223, 18229, 18233, 18253,
    18257, 18287, 18307, 18311, 18313, 18353, 18367, 18397, 18413, 18427, 18433, 18439,
    18443, 18457, 18461, 18481, 18493, 18503, 18517, 18523, 18553, 18583, 18587, 18593,
    18617, 18637, 18713, 18743, 18757, 18773, 18787, 18793, 18797, 18803, 18913, 18917,
    18947, 18959, 18973, 19001, 19013, 19037, 19073, 19079, 19087, 19141, 19157, 19163,
    19181, 19183, 19207, 19213, 19219, 19237, 19267, 19273, 19333, 19373, 19387, 19391,
    19403, 19417, 19423, 19427, 19433, 19447, 19457, 19463, 19469, 19471, 19477, 19483,
    19507, 19531, 19543, 19553, 19577, 19583, 19597, 19603, 19609, 19661, 19687, 19697,
    19717, 19727, 19739, 19753, 19763, 19777, 19793, 19813, 19819, 19843, 19853, 19867,
    19913, 19927, 19937, 19963, 19973, 19993, 19997, 20023, 20047, 20051, 20063, 20107,
    20113, 20117, 20123, 20129, 20143, 20147, 20173, 20177, 20183, 20201, 20233, 20249,
    20287, 20297, 20323, 20327, 20333, 20341, 20347, 20353, 20357, 20389, 20393, 20399,
    20407, 20431, 20441, 20443, 20477, 20483, 20507, 20509, 20533, 20543, 20549, 20563,
    20593, 20627, 20639, 20663, 20693, 20707, 20717, 20743, 20747, 20753, 20773, 20807,
    20857, 20873, 20887, 20897, 20899, 20903, 20921, 20947, 20963, 20983, 21013, 21017,
    21023, 21067, 21107, 21143, 21157, 21163, 21169, 21187, 21193, 21211, 21221, 21227,
    21247, 21269, 21277, 21283, 21313, 21317, 21323, 21341, 21347, 21377, 21383, 21397,
    21407, 21419, 21433, 21467, 21481, 21487, 21493, 21503, 21517, 21523, 21557, 21559,
    21563, 21577, 21587, 21601, 21611, 21613, 21617, 21647, 21673, 21683, 21713, 21727,
    21737, 21757, 21767, 21773, 21787, 21803, 21817, 21863, 21871, 21893, 21937, 21943,
    21977, 21991, 21997, 22003, 22013, 22027, 22037, 22063, 22067, 22073, 22079, 22093,
    22123, 22133, 22147, 22153, 22157, 22193, 22247, 22273, 22277, 22283], ?_⟩
  decide +kernel


-- Excluding a single one of these three squares already makes the
-- product too small, even before exploiting the extra local restrictions.
private theorem fsSquares {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h : fsCore n) (ha : 14 ≤ n.factorization 2) (hm : n.factorization 2 % 4 = 2) :
    fsLocks n := by
  have early : false = true → fsLocks n := by simp
  have tight : fsMass 2 14 * fsSimpleMass *
      ((12158543/10000000:ℚ) * (990700000000 / 1000000000000)) < 2 * fsSquareMass := by
    decide +kernel
  exact ⟨Classical.byContradiction fun miss => fsContradiction hn h ha hm early miss fsTable29 tight,
    Classical.byContradiction fun miss => fsContradiction hn h ha hm early miss fsTable31 tight,
    Classical.byContradiction fun miss => fsContradiction hn h ha hm early miss fsTable41 tight⟩

private theorem fsLarge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h : fsCore n) (ha : 14 ≤ n.factorization 2) (hm : n.factorization 2 % 4 = 2) : False := by
  have locks := fsSquares hn h ha hm
  obtain ⟨e29,e31,e41⟩ := locks
  have two : 2 ∈ n.primeFactors := mem_pf_of_pos (by omega)
  -- 41² + 1 = 2·29² and 31² + 1 = 2·13·37. There is no room left
  -- for a second supplier in the binary term at a = 14 or 18.
  have n14 : n.factorization 2 ≠ 14 := by
    intro eq
    exact fsUsed hn (by decide : Nat.Prime 29) (by decide)
      (mem_pf_of_pos (by omega : 0 < n.factorization 41))
      (by rw [e29,e41]; decide) two (by decide) (by rw [eq]; decide)
  have n18 : n.factorization 2 ≠ 18 := by
    intro eq
    have e13 := (fsCoreEntry h (by decide : 13 ∈ fsS)).2
    exact fsUsed hn (by decide : Nat.Prime 13) (by decide)
      (mem_pf_of_pos (by omega : 0 < n.factorization 31))
      (by rw [e13,e31]; decide) two (by decide) (by rw [eq]; decide)
  have big : 22 ≤ n.factorization 2 := by omega
  exact fsContradiction hn h big hm (fun _ => ⟨e29,e31,e41⟩)
    (by simp : n.factorization 0 ≠ 2) fsTable0 (by decide +kernel)

end FourSimple

open FourSimple in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1.H1 := by
  intro n hn hc hm
  have ha := fsSmall hn hc hm
  have core : fsCore n := force n hn hc ha hm
  rcases (show n.factorization 2 = 6 ∨ n.factorization 2 = 10 ∨
      14 ≤ n.factorization 2 by omega) with six | ten | large
  · exact fsSix hn core six
  · exact (fsTen hn core ten).elim
  · exact (fsLarge hn core large hm).elim
