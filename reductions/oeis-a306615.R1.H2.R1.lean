import OMAReductions.R_oeis_a306615_R1

/-!
# A306615 above 300

The observation in desk notes 671543 and 797143 can be made reversible.
The two primes in a valid partition must be different, and the smaller
prime p always permits the exponent p - 1 < n. The exponent and the
divisibility condition can thus be eliminated altogether.

A finite sieve proves every case from 301 through 8192. For the remaining
centers it suffices to look at those for which no prime at most 173 works.
Composite centers only need an ordinary Goldbach partition. Prime centers
need a partition different from the diagonal.

Source: https://oeis.org/A306615
-/
namespace OMA.R_oeis_a306615_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 8192 < n → ¬ n.Prime →
    (∀ p : ℕ, p.Prime → p ≤ 173 → ¬ (2 * n - p).Prime) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 8192 < n → n.Prime →
    (∀ p : ℕ, p.Prime → p ≤ 173 → ¬ (2 * n - p).Prime) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * n

/-- Either prime of a non-diagonal partition is coprime to its center. -/
theorem smaller_works {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p < q) (e : p + q = 2 * n) :
    1 ≤ p - 1 ∧ p - 1 < n ∧ p ∣ n ^ (p - 1) - 1 ∧ (2 * n - p).Prime := by
  have cop : n.Coprime p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have d : p ∣ q := by
      rw [show q = 2 * n - p by omega]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right h 2) (dvd_refl _)
    exact lt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d)
  have := hp.two_le
  exact ⟨by omega, by omega, (Nat.ModEq.pow_card_sub_one_eq_one hp cop).symm.dvd',
    by rwa [show 2 * n - p = q by omega]⟩

theorem distinct_iff {n : ℕ} (hn : 4 ≤ n) :
    (∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ p ∣ n ^ k - 1 ∧ (2 * n - p).Prime) ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * n := by
  constructor
  · rintro ⟨k, p, hk, hp, hd, hq⟩
    have := hq.two_le
    rcases lt_trichotomy p (2 * n - p) with lt | eq | gt
    · exact ⟨p, _, hp, hq, lt, by omega⟩
    · have he : p = n := by omega
      subst p
      have hpow : n ∣ n ^ k := dvd_pow_self _ (by omega)
      have hpos : 1 ≤ n ^ k := Nat.one_le_pow _ _ (by omega)
      have h1 := Nat.dvd_sub hpow hd
      rw [show n ^ k - (n ^ k - 1) = 1 by omega] at h1
      exact (hp.not_dvd_one h1).elim
    · exact ⟨_, p, hq, hp, gt, by omega⟩
  · rintro ⟨p, q, hp, hq, lt, e⟩
    obtain ⟨h, -, d, r⟩ := smaller_works hp hq lt e
    exact ⟨_, p, h, hp, d, r⟩

/-- A common product suffices for the primality tests on the large summands. -/
private theorem certify {q : ℕ} (hq : 1 < q) (hb : q < 129^2)
    (h : Nat.gcd q (Nat.factorial 128) = 1) : q.Prime := by
  have t := (Nat.coprime_factorial_iff (ne_of_gt hq)).mp
    (Nat.coprime_iff_gcd_eq_one.mpr h)
  by_contra hn
  have k := Nat.minFac_sq_le_self (by omega : 0 < q) hn
  exact (not_lt_of_ge (Nat.pow_le_pow_left (show 129 ≤ q.minFac from t) 2)) (k.trans_lt hb)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem small {n : ℕ} (hn : 300 < n) (hu : n ≤ 8192) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 173 ∧ (2 * n - p).Prime := by
  let ps : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,
    79,83,89,97,103,109,127,139,151,157,173]
  have ok : ∀ p ∈ ps, Nat.Prime p ∧ p ≤ 173 := by unfold ps; decide +kernel
  have test : ∀ i : Fin 32, ∀ j : Fin 256, 300 < 256*i.val+j.val+1 →
      ps.any (fun p => Nat.gcd (2*(256*i.val+j.val+1) - p) (Nat.factorial 128) == 1) = true := by
    unfold ps
    decide +kernel
  have a : (n-1)/256 < 32 := by omega
  have b : (n-1)%256 < 256 := by omega
  specialize test ⟨_,a⟩ ⟨_,b⟩
  dsimp only at test
  rw [show 256*((n-1)/256)+(n-1)%256+1 = n by omega] at test
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp (test hn)
  obtain ⟨pr,lim⟩ := ok p hp
  exact ⟨p,pr,lim,certify (by omega) (by omega) (eq_of_beq h)⟩

/-- No strength is lost by the split. -/
theorem necessary (h : OMA.R_oeis_a306615_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn _ _
    obtain ⟨p,q,hp,hq,-,e⟩ := (distinct_iff (by omega : 4 ≤ n)).mp (h n (by omega) (by omega))
    exact ⟨p,q,hp,hq,e⟩
  · intro n hn _ _
    exact (distinct_iff (by omega : 4 ≤ n)).mp (h n (by omega) (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a306615_R1.H2 := by
  intro hc hp n hn hn4
  apply (distinct_iff hn4).mpr
  by_cases good : ∃ p : ℕ, p.Prime ∧ p ≤ 173 ∧ (2 * n - p).Prime
  · obtain ⟨p,pr,lim,h⟩ := good
    exact ⟨p,_,pr,h,by omega,by omega⟩
  have big : 8192 < n := lt_of_not_ge fun h => good (small hn h)
  have none : ∀ p : ℕ, p.Prime → p ≤ 173 → ¬ (2 * n - p).Prime :=
    fun p h l s => good ⟨p,h,l,s⟩
  by_cases pr : n.Prime
  · exact hp n big pr none
  obtain ⟨p,q,pp,pq,e⟩ := hc n big pr none
  rcases lt_trichotomy p q with l | h | g
  · exact ⟨p,q,pp,pq,l,e⟩
  · exact (pr (by rwa [show n = p by omega])).elim
  · exact ⟨q,p,pq,pp,g,by omega⟩

end OMA.R_oeis_a306615_R1_H2_R1
