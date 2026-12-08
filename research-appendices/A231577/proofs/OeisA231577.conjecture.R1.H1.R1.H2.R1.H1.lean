import OMAReductions.R_OeisA231577_conjecture_R1_H1_R1_H2_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
For every 481 ≤ n ≤ 3873, the witness x yields a prime
2^x + (n-x)(n-x+1)/2. The kernel checks the small primes with a gcd
against lcm(1,...,3200), uses Pratt certificates for larger easy primes,
and checks elliptic-curve certificates for the remaining eight inputs.
The elliptic chains were generated using PARI/GP primecert. The kernel
checks affine points of prime order directly using the A038771 checker.
-/

-- Modular powering and the Lucas certificate soundness lemma adapted from the adjacent
-- A231577 proof by @ehsanmok, under the project Apache-2.0 license.
namespace OMA.A231577Range

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf (p.log2 + 1) a (p - 1) p == 1 &&
    L.all (fun qk => pmf (p.log2 + 1) a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2



/-- The least common multiple of the integers from 1 through 3200. -/
def multiple : ℕ := 0x887d28a2b0b1fdd56c7bf7354f29de8f92c716d20c7db27b86f9c34031c4f0dc30892953f56899010b5a298ae7d3fde5144dff4c27e767a3ee3588c20f0d3de50753b32a123cb01c28973e04afd73c499813792461f34b433bc37024736be4b6475cf4d41f77645de348a5db3c2ce96da4d414190227164046dd75a3697f4a60ad670e10c38d0539fe2acc3455eacf18dcc9d8bb5b93eab324311477fcae26446931c511752f625402985a61f969109a307e7aecffbb65b02c2621fa01fe02c195b017775cca4a9765c7907cfdd9e916177332c5ce873fe5fb68138a215c47963ec8bfec47146f2ea2184067e3dd0318d67c22bf6d72f27d59a3d4409ac23cfec45f45c70f3381815a373cce7eb43c9f959d39bcbd3b5b62e9fd229a7d99d58b6a3c252dd6ff362d5651648e96be5ce4d83d08ca7bdac490f200dd9b577ef6796bb8947fbd0b21b88a730a9fdb92336c66af5d45a719aaefaa1134489a01d28d470f3271a97a884abeb5d32526fae13222ea560364b38145756aa776360ab8719f039a718a8e51b1ede961270f3032fc55b65e9f5cd49ae3b5fad01340367d901bf32b4e93a5684d2348f4a9a6d4e0d0ef932150c0c9121108bb0c9d4f4a4af863b575c2aa097f9aaf9c373abec64519cf643bec9dea2389730ea832e20919e51e7bda127d1ad95596bc0841ad3c9a33efce7bd0cf01c1e59742b7460d4e34d0dfc6306b4febc1443d18334400e063077e0765d8f836c71ad4bf2e6f752f7380b77e3a50073dad8491ef0cd375bd134f7d75cf2c8e1320be4ca402db800

def allDvd : ℕ → Bool
  | 0 => true
  | k + 1 => multiple % (k + 1) == 0 && allDvd k

theorem allDvd_spec (k : ℕ) (hk : allDvd k = true) (q : ℕ) (hq : 0 < q)
    (hb : q ≤ k) : q ∣ multiple := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨hmod,prev⟩ := Bool.and_eq_true_iff.mp hk
    by_cases h : q = k+1
    · subst q
      exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
    · exact ih prev (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem allDvd_3200 : allDvd 3200 = true := by decide +kernel

/-- Above 3200, one gcd suffices up to the square of 3200. -/
def screened (p : ℕ) : Bool :=
  if p ≤ 3200 then decide p.Prime
  else decide (p ≤ 10240000 ∧ Nat.gcd p multiple = 1)

theorem screened_prime (p : ℕ) (h : screened p = true) : p.Prime := by
  unfold screened at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hlo
    obtain ⟨upper, cop⟩ := of_decide_eq_true h
    by_contra hp
    have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hp
    have hq := Nat.minFac_prime (show p ≠ 1 by omega)
    have bound : p.minFac ≤ 3200 := by nlinarith
    have d := Nat.dvd_gcd (Nat.minFac_dvd p) (allDvd_spec 3200 allDvd_3200 _ hq.pos bound)
    rw [cop] at d
    exact hq.not_dvd_one d


inductive Cert where
  | small
  | lucas (g : ℕ) (factors : List (ℕ × ℕ × Cert))

def factorList (fs : List (ℕ × ℕ × Cert)) := fs.map (fun f => (f.1, f.2.1))

def valid : ℕ → ℕ → Cert → Bool
  | 0, _, _ => false
  | _ + 1, p, .small => screened p
  | d + 1, p, .lucas g fs =>
    decide (1 < p) && chk p g (factorList fs) && fs.all (fun f => valid d f.1 f.2.2)

theorem valid_prime (d p : ℕ) (c : Cert) (h : valid d p c = true) : p.Prime := by
  induction d generalizing p c with
  | zero => simp [valid] at h
  | succ d ih =>
    cases c with
    | small => exact screened_prime p h
    | lucas g fs =>
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      apply pratt p g (factorList fs) h.1.2 h.1.1
      intro q hq
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
      exact ih f.1 f.2.2 (h.2 f hf)

def represented (n : ℕ) : Prop :=
  ∃ x : ℕ, 1 ≤ x ∧ x < n ∧ (2 ^ x + (n - x) * (n - x + 1) / 2).Prime

def row (n : ℕ) (item : ℕ × Cert) : Bool :=
  let x := item.1
  decide (1 ≤ x ∧ x < n) &&
    valid 64 (2 ^ x + (n - x) * (n - x + 1) / 2) item.2

def rows (n : ℕ) : List (ℕ × Cert) → Bool
  | [] => true
  | r :: rs => row n r && rows (n + 1) rs

theorem rows_spec (start : ℕ) (data : List (ℕ × Cert)) (hc : rows start data = true)
    (n : ℕ) (hl : start ≤ n) (hu : n < start + data.length) : represented n := by
  induction data generalizing start with
  | nil => simp at hu; omega
  | cons r tail ih =>
    obtain ⟨hr, ht⟩ := Bool.and_eq_true_iff.mp hc
    rcases eq_or_lt_of_le hl with rfl | hs
    · simp only [row, Bool.and_eq_true, decide_eq_true_eq] at hr
      exact ⟨r.1, hr.1.1, hr.1.2, valid_prime _ _ _ hr.2⟩
    · apply ih (start + 1) ht (by omega)
      simp only [List.length_cons] at hu
      omega





def data481 : List (ℕ × Cert) :=
  [(12,.small),
    (8,.small),
    (6,.small),
    (22,.small),
    (3,.small),
    (13,.small),
    (1,.small),
    (14,.small),
    (7,.small),
    (24,.lucas 2 [(2,1,.small),(103,1,.small),(81971,1,.small)]),
    (2,.small),
    (2,.small),
    (12,.small),
    (21,.small),
    (1,.small),
    (34,.lucas 10 [(2,3,.small),(3,1,.small),(131,1,.small),(5464369,1,.small)]),
    (3,.small),
    (8,.small),
    (2,.small),
    (11,.small),
    (7,.small),
    (1,.small),
    (6,.small),
    (2,.small),
    (24,.lucas 3 [(2,4,.small),(13,1,.small),(241,1,.small),(337,1,.small)]),
    (16,.small),
    (1,.small),
    (6,.small),
    (4,.small),
    (4,.small),
    (1,.small),
    (3,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block481 (n : ℕ) (hl : 481 ≤ n) (hu : n < 513) : represented n :=
  rows_spec 481 data481 (by decide +kernel) n hl hu

def data513 : List (ℕ × Cert) :=
  [(7,.small),
    (12,.small),
    (5,.small),
    (3,.small),
    (8,.small),
    (4,.small),
    (9,.small),
    (7,.small),
    (4,.small),
    (4,.small),
    (6,.small),
    (10,.small),
    (3,.small),
    (1,.small),
    (2,.small),
    (31,.lucas 6 [(2,3,.small),(5,2,.small),(829,1,.small),(12953,1,.small)]),
    (8,.small),
    (4,.small),
    (1,.small),
    (19,.small),
    (60,.lucas 5 [(2,2,.small),(3,1,.small),(11,1,.small),(37,1,.small),(236060914129189,1,.lucas 2 [(2,2,.small),(3,1,.small),(379,1,.small),(13633,1,.small),(3807257,1,.small)])]),
    (4,.small),
    (6,.small),
    (3,.small),
    (4,.small),
    (12,.small),
    (10,.small),
    (3,.small),
    (7,.small),
    (4,.small),
    (9,.small),
    (34,.lucas 57 [(2,8,.small),(3,2,.small),(47,1,.small),(59,1,.small),(2689,1,.small)])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block513 (n : ℕ) (hl : 513 ≤ n) (hu : n < 545) : represented n :=
  rows_spec 513 data513 (by decide +kernel) n hl hu

def data545 : List (ℕ × Cert) :=
  [(8,.small),
    (12,.small),
    (1,.small),
    (3,.small),
    (12,.small),
    (5,.small),
    (2,.small),
    (7,.small),
    (4,.small),
    (5,.small),
    (21,.small),
    (2,.small),
    (3,.small),
    (12,.small),
    (13,.small),
    (15,.small),
    (8,.small),
    (8,.small),
    (9,.small),
    (3,.small),
    (7,.small),
    (8,.small),
    (2,.small),
    (7,.small),
    (4,.small),
    (32,.lucas 5 [(2,1,.small),(2147556143,1,.lucas 5 [(2,1,.small),(1073778071,1,.lucas 7 [(2,1,.small),(5,1,.small),(29,1,.small),(1201,1,.small),(3083,1,.small)])])]),
    (17,.small),
    (2,.small),
    (15,.small),
    (4,.small),
    (6,.small),
    (7,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block545 (n : ℕ) (hl : 545 ≤ n) (hu : n < 577) : represented n :=
  rows_spec 545 data545 (by decide +kernel) n hl hu

def data577 : List (ℕ × Cert) :=
  [(12,.small),
    (4,.small),
    (21,.small),
    (6,.small),
    (3,.small),
    (9,.small),
    (13,.small),
    (2,.small),
    (3,.small),
    (13,.small),
    (10,.small),
    (7,.small),
    (8,.small),
    (8,.small),
    (1,.small),
    (18,.small),
    (20,.small),
    (1,.small),
    (6,.small),
    (3,.small),
    (20,.small),
    (5,.small),
    (5,.small),
    (6,.small),
    (20,.small),
    (12,.small),
    (6,.small),
    (10,.small),
    (15,.small),
    (1,.small),
    (2,.small),
    (15,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block577 (n : ℕ) (hl : 577 ≤ n) (hu : n < 609) : represented n :=
  rows_spec 577 data577 (by decide +kernel) n hl hu

def data609 : List (ℕ × Cert) :=
  [(8,.small),
    (1,.small),
    (2,.small),
    (3,.small),
    (8,.small),
    (12,.small),
    (21,.small),
    (6,.small),
    (24,.lucas 5 [(2,3,.small),(3,2,.small),(41,1,.small),(5743,1,.small)]),
    (12,.small),
    (2,.small),
    (6,.small),
    (4,.small),
    (1,.small),
    (6,.small),
    (2,.small),
    (4,.small),
    (5,.small),
    (9,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block609 (n : ℕ) (hl : 609 ≤ n) (hu : n < 628) : represented n :=
  rows_spec 609 data609 (by decide +kernel) n hl hu

def data629 : List (ℕ × Cert) :=
  [(8,.small),
    (21,.small),
    (2,.small),
    (2,.small),
    (7,.small),
    (24,.lucas 2 [(2,1,.small),(5,1,.small),(13,1,.small),(130489,1,.small)]),
    (18,.small),
    (6,.small),
    (8,.small),
    (8,.small),
    (1,.small),
    (6,.small),
    (12,.small),
    (1,.small),
    (5,.small),
    (2,.small),
    (3,.small),
    (1,.small),
    (9,.small),
    (6,.small),
    (19,.small),
    (4,.small),
    (2,.small),
    (7,.small),
    (3,.small),
    (1,.small),
    (10,.small),
    (2,.small),
    (15,.small),
    (16,.small),
    (2,.small),
    (7,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block629 (n : ℕ) (hl : 629 ≤ n) (hu : n < 661) : represented n :=
  rows_spec 629 data629 (by decide +kernel) n hl hu

def data661 : List (ℕ × Cert) :=
  [(11,.small),
    (9,.small),
    (6,.small),
    (50,.lucas 2 [(2,2,.small),(3,1,.small),(271,1,.small),(346217683589,1,.lucas 2 [(2,2,.small),(7,2,.small),(59,1,.small),(271,1,.small),(110477,1,.small)])]),
    (11,.small),
    (1,.small),
    (1,.small),
    (3,.small),
    (4,.small),
    (4,.small),
    (6,.small),
    (19,.small),
    (4,.small),
    (8,.small),
    (26,.lucas 2 [(2,2,.small),(29,1,.small),(580343,1,.small)]),
    (11,.small),
    (4,.small),
    (13,.small),
    (2,.small),
    (10,.small),
    (3,.small),
    (12,.small),
    (5,.small),
    (2,.small),
    (7,.small),
    (4,.small),
    (2,.small),
    (11,.small),
    (12,.small),
    (1,.small),
    (1,.small),
    (15,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block661 (n : ℕ) (hl : 661 ≤ n) (hu : n < 693) : represented n :=
  rows_spec 661 data661 (by decide +kernel) n hl hu

def data693 : List (ℕ × Cert) :=
  [(8,.small),
    (1,.small),
    (9,.small),
    (2,.small),
    (11,.small),
    (5,.small),
    (1,.small),
    (6,.small),
    (8,.small),
    (8,.small),
    (17,.small),
    (11,.small),
    (12,.small),
    (1,.small),
    (2,.small),
    (6,.small),
    (23,.small),
    (16,.small),
    (13,.small),
    (2,.small),
    (12,.small),
    (8,.small),
    (25,.lucas 2 [(2,1,.small),(16896413,1,.lucas 2 [(2,2,.small),(13,1,.small),(324931,1,.small)])]),
    (2,.small),
    (4,.small),
    (16,.small),
    (2,.small),
    (26,.lucas 2 [(2,2,.small),(79,1,.small),(213133,1,.small)]),
    (7,.small),
    (8,.small),
    (9,.small),
    (10,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block693 (n : ℕ) (hl : 693 ≤ n) (hu : n < 725) : represented n :=
  rows_spec 693 data693 (by decide +kernel) n hl hu

def data725 : List (ℕ × Cert) :=
  [(3,.small),
    (13,.small),
    (18,.small),
    (3,.small),
    (3,.small),
    (12,.small),
    (2,.small),
    (3,.small),
    (7,.small),
    (5,.small),
    (30,.lucas 11 [(2,5,.small),(3,1,.small),(59,1,.small),(189617,1,.small)]),
    (2,.small),
    (12,.small),
    (4,.small),
    (1,.small),
    (11,.small),
    (4,.small),
    (8,.small),
    (89,.lucas 3 [(2,3,.small),(111191,1,.small),(695840962446027710707,1,.lucas 3 [(2,1,.small),(3,1,.small),(17,1,.small),(6821970220059095203,1,.lucas 5 [(2,1,.small),(3,1,.small),(23,1,.small),(373,1,.small),(132532350702473,1,.lucas 3 [(2,3,.small),(7,1,.small),(2366649119687,1,.lucas 5 [(2,1,.small),(29,1,.small),(415823,1,.small),(98129,1,.small)])])])])]),
    (2,.small),
    (12,.small),
    (4,.small),
    (2,.small),
    (7,.small),
    (3,.small),
    (9,.small),
    (1,.small),
    (3,.small),
    (12,.small),
    (4,.small),
    (6,.small),
    (14,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block725 (n : ℕ) (hl : 725 ≤ n) (hu : n < 757) : represented n :=
  rows_spec 725 data725 (by decide +kernel) n hl hu

def data757 : List (ℕ × Cert) :=
  [(8,.small),
    (4,.small),
    (14,.small),
    (26,.lucas 17 [(2,4,.small),(3,3,.small),(11,2,.small),(1289,1,.small)]),
    (3,.small),
    (12,.small),
    (29,.lucas 3 [(2,4,.small),(13,1,.small),(2582407,1,.small)]),
    (2,.small),
    (3,.small),
    (5,.small),
    (18,.small),
    (6,.small),
    (12,.small),
    (8,.small),
    (13,.small),
    (7,.small),
    (3,.small),
    (9,.small),
    (6,.small),
    (15,.small),
    (3,.small),
    (4,.small),
    (21,.small),
    (3,.small),
    (16,.small),
    (12,.small),
    (6,.small),
    (2,.small),
    (15,.small),
    (1,.small),
    (1,.small),
    (11,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block757 (n : ℕ) (hl : 757 ≤ n) (hu : n < 789) : represented n :=
  rows_spec 757 data757 (by decide +kernel) n hl hu

def data789 : List (ℕ × Cert) :=
  [(4,.small),
    (5,.small),
    (2,.small),
    (15,.small),
    (8,.small),
    (5,.small),
    (1,.small),
    (6,.small),
    (12,.small),
    (4,.small),
    (2,.small),
    (15,.small),
    (3,.small),
    (1,.small),
    (5,.small),
    (14,.small),
    (8,.small),
    (8,.small),
    (2,.small),
    (6,.small),
    (3,.small),
    (1,.small),
    (13,.small),
    (10,.small),
    (4,.small),
    (8,.small),
    (10,.small),
    (3,.small),
    (4,.small),
    (12,.small),
    (1,.small),
    (6,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block789 (n : ℕ) (hl : 789 ≤ n) (hu : n < 821) : represented n :=
  rows_spec 789 data789 (by decide +kernel) n hl hu

def data821 : List (ℕ × Cert) :=
  [(8,.small),
    (4,.small),
    (17,.small),
    (10,.small),
    (12,.small),
    (4,.small),
    (29,.lucas 3 [(2,4,.small),(43,1,.small),(780799,1,.small)]),
    (15,.small),
    (16,.small),
    (5,.small),
    (2,.small),
    (35,.lucas 6 [(2,1,.small),(5,1,.small),(29,1,.small),(118482953,1,.lucas 3 [(2,3,.small),(7,1,.small),(2115767,1,.small)])]),
    (3,.small),
    (21,.small),
    (10,.small),
    (15,.small),
    (8,.small),
    (12,.small),
    (14,.small),
    (3,.small),
    (4,.small),
    (8,.small),
    (6,.small),
    (11,.small),
    (3,.small),
    (1,.small),
    (10,.small),
    (15,.small),
    (3,.small),
    (1,.small),
    (5,.small),
    (2,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block821 (n : ℕ) (hl : 821 ≤ n) (hu : n < 853) : represented n :=
  rows_spec 821 data821 (by decide +kernel) n hl hu

def data853 : List (ℕ × Cert) :=
  [(12,.small),
    (12,.small),
    (9,.small),
    (2,.small),
    (12,.small),
    (9,.small),
    (1,.small),
    (26,.lucas 2 [(2,1,.small),(3,1,.small),(11242843,1,.lucas 3 [(2,1,.small),(3,1,.small),(13,1,.small),(144139,1,.small)])]),
    (7,.small),
    (24,.lucas 2 [(2,2,.small),(197,1,.small),(21737,1,.small)]),
    (38,.lucas 2 [(2,2,.small),(3,1,.small),(22906520639,1,.lucas 7 [(2,1,.small),(29,1,.small),(394940011,1,.lucas 3 [(2,1,.small),(3,1,.small),(5,1,.small),(13164667,1,.lucas 2 [(2,1,.small),(3,1,.small),(29,1,.small),(75659,1,.small)])])])]),
    (2,.small),
    (8,.small),
    (12,.small),
    (1,.small),
    (43,.lucas 2 [(2,2,.small),(142211,1,.small),(15463103,1,.lucas 5 [(2,1,.small),(1637,1,.small),(4723,1,.small)])]),
    (39,.lucas 3 [(2,5,.small),(271,1,.small),(2687,1,.small),(23593,1,.small)]),
    (12,.small),
    (2,.small),
    (3,.small),
    (3,.small),
    (4,.small),
    (9,.small),
    (3,.small),
    (7,.small),
    (4,.small),
    (9,.small),
    (7,.small),
    (8,.small),
    (4,.small),
    (13,.small),
    (3,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block853 (n : ℕ) (hl : 853 ≤ n) (hu : n < 885) : represented n :=
  rows_spec 853 data853 (by decide +kernel) n hl hu

def data885 : List (ℕ × Cert) :=
  [(12,.small),
    (12,.small),
    (2,.small),
    (14,.small),
    (7,.small),
    (4,.small),
    (13,.small),
    (18,.small),
    (4,.small),
    (1,.small),
    (1,.small),
    (2,.small),
    (7,.small),
    (12,.small),
    (2,.small),
    (3,.small),
    (4,.small),
    (8,.small),
    (6,.small),
    (2,.small),
    (12,.small),
    (1,.small),
    (82,.lucas 2 [(2,2,.small),(3,2,.small),(261134129,1,.lucas 3 [(2,4,.small),(3391,1,.small),(4813,1,.small)]),(514391173542437,1,.lucas 2 [(2,2,.small),(215317,1,.small),(597248677,1,.lucas 6 [(2,2,.small),(3,2,.small),(1063,1,.small),(15607,1,.small)])])]),
    (6,.small),
    (15,.small),
    (1,.small),
    (5,.small),
    (7,.small),
    (7,.small),
    (4,.small),
    (1,.small),
    (42,.lucas 7 [(2,1,.small),(7,1,.small),(6599,1,.small),(47605123,1,.lucas 3 [(2,1,.small),(3,2,.small),(2644729,1,.small)])])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block885 (n : ℕ) (hl : 885 ≤ n) (hu : n < 917) : represented n :=
  rows_spec 885 data885 (by decide +kernel) n hl hu

def data917 : List (ℕ × Cert) :=
  [(12,.small),
    (9,.small),
    (25,.lucas 3 [(2,6,.small),(530539,1,.small)]),
    (6,.small),
    (4,.small),
    (12,.small),
    (6,.small),
    (15,.small),
    (4,.small),
    (4,.small),
    (18,.small),
    (7,.small),
    (11,.small),
    (4,.small),
    (6,.small),
    (3,.small),
    (3,.small),
    (4,.small),
    (18,.small),
    (2,.small),
    (8,.small),
    (16,.small),
    (1,.small),
    (7,.small),
    (3,.small),
    (12,.small),
    (13,.small),
    (14,.small),
    (4,.small),
    (5,.small),
    (9,.small),
    (14,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block917 (n : ℕ) (hl : 917 ≤ n) (hu : n < 949) : represented n :=
  rows_spec 917 data917 (by decide +kernel) n hl hu

def data949 : List (ℕ × Cert) :=
  [(4,.small),
    (12,.small),
    (21,.small),
    (23,.small),
    (15,.small),
    (8,.small),
    (1,.small),
    (22,.small),
    (15,.small),
    (12,.small),
    (2,.small),
    (6,.small),
    (16,.small),
    (4,.small),
    (9,.small),
    (2,.small),
    (15,.small),
    (4,.small),
    (1,.small),
    (11,.small),
    (12,.small),
    (8,.small),
    (2,.small),
    (15,.small),
    (23,.small),
    (8,.small),
    (10,.small),
    (6,.small),
    (4,.small),
    (48,.lucas 2 [(2,1,.small),(3,1,.small),(5,1,.small),(7,1,.small),(179,1,.small),(7488028123,1,.lucas 3 [(2,1,.small),(3,1,.small),(1248004687,1,.lucas 3 [(2,1,.small),(3,1,.small),(227,1,.small),(337,1,.small),(2719,1,.small)])])]),
    (5,.small),
    (10,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block949 (n : ℕ) (hl : 949 ≤ n) (hu : n < 981) : represented n :=
  rows_spec 949 data949 (by decide +kernel) n hl hu

def data981 : List (ℕ × Cert) :=
  [(3,.small),
    (1,.small),
    (5,.small),
    (7,.small),
    (12,.small),
    (17,.small),
    (2,.small),
    (6,.small),
    (12,.small),
    (1,.small),
    (13,.small),
    (2,.small),
    (4,.small),
    (1,.small),
    (5,.small),
    (2,.small),
    (11,.small),
    (16,.small),
    (2,.small),
    (19,.small),
    (8,.small),
    (1,.small),
    (25,.lucas 2 [(2,1,.small),(101,1,.small),(168481,1,.small)]),
    (2,.small),
    (16,.small),
    (12,.small),
    (10,.small),
    (3,.small),
    (7,.small),
    (4,.small),
    (2,.small),
    (7,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block981 (n : ℕ) (hl : 981 ≤ n) (hu : n < 1013) : represented n :=
  rows_spec 981 data981 (by decide +kernel) n hl hu

def data1013 : List (ℕ × Cert) :=
  [(16,.small),
    (1,.small),
    (61,.lucas 10 [(2,1,.small),(17,2,.small),(3011,1,.small),(23029,1,.small),(57532873,1,.lucas 7 [(2,3,.small),(3,1,.small),(2397203,1,.small)])]),
    (6,.small),
    (7,.small),
    (4,.small),
    (5,.small),
    (6,.small),
    (7,.small),
    (9,.small),
    (6,.small),
    (2,.small),
    (3,.small),
    (24,.lucas 7 [(2,1,.small),(3,1,.small),(17,1,.small),(169409,1,.small)]),
    (1,.small),
    (14,.small),
    (3,.small),
    (24,.lucas 3 [(2,3,.small),(37,1,.small),(58391,1,.small)]),
    (2,.small),
    (2,.small),
    (11,.small),
    (24,.lucas 3 [(2,1,.small),(3,1,.small),(5,1,.small),(29,1,.small),(31,1,.small),(641,1,.small)]),
    (6,.small),
    (2,.small),
    (3,.small),
    (9,.small),
    (54,.lucas 2 [(2,2,.small),(4503599627491897,1,.lucas 5 [(2,3,.small),(3,1,.small),(187649984478829,1,.lucas 2 [(2,2,.small),(3,1,.small),(15637498706569,1,.lucas 14 [(2,3,.small),(3,1,.small),(651562446107,1,.lucas 2 [(2,1,.small),(11,1,.small),(13,1,.small),(2278190371,1,.lucas 10 [(2,1,.small),(3,1,.small),(5,1,.small),(75939679,1,.lucas 3 [(2,1,.small),(3,2,.small),(101,1,.small),(41771,1,.small)])])])])])])]),
    (6,.small),
    (19,.small),
    (8,.small),
    (6,.small),
    (2,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1013 (n : ℕ) (hl : 1013 ≤ n) (hu : n < 1045) : represented n :=
  rows_spec 1013 data1013 (by decide +kernel) n hl hu

def data1045 : List (ℕ × Cert) :=
  [(11,.small),
    (33,.lucas 5 [(2,1,.small),(72253,1,.small),(59447,1,.small)]),
    (1,.small),
    (7,.small),
    (12,.small),
    (8,.small),
    (6,.small),
    (3,.small),
    (7,.small),
    (5,.small),
    (6,.small),
    (15,.small),
    (12,.small),
    (8,.small),
    (1,.small),
    (26,.lucas 3 [(2,1,.small),(3,1,.small),(11273993,1,.lucas 3 [(2,3,.small),(17,1,.small),(19,1,.small),(4363,1,.small)])]),
    (12,.small),
    (4,.small),
    (5,.small),
    (2,.small),
    (16,.small),
    (12,.small),
    (2,.small),
    (3,.small),
    (4,.small),
    (8,.small),
    (22,.small),
    (38,.lucas 11 [(2,1,.small),(3,1,.small),(67,1,.small),(683777219,1,.lucas 2 [(2,1,.small),(341888609,1,.lucas 3 [(2,5,.small),(10684019,1,.lucas 2 [(2,1,.small),(331,1,.small),(16139,1,.small)])])])]),
    (3,.small),
    (1,.small),
    (10,.small),
    (2,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1045 (n : ℕ) (hl : 1045 ≤ n) (hu : n < 1077) : represented n :=
  rows_spec 1045 data1045 (by decide +kernel) n hl hu

def data1077 : List (ℕ × Cert) :=
  [(4,.small),
    (12,.small),
    (5,.small),
    (19,.small),
    (11,.small),
    (4,.small),
    (13,.small),
    (7,.small),
    (3,.small),
    (4,.small),
    (2,.small),
    (3,.small),
    (8,.small),
    (1,.small),
    (6,.small),
    (3,.small),
    (16,.small),
    (16,.small),
    (1,.small),
    (7,.small),
    (3,.small),
    (4,.small),
    (2,.small),
    (15,.small),
    (4,.small),
    (1,.small),
    (6,.small),
    (3,.small),
    (28,.lucas 6 [(2,1,.small),(3,3,.small),(23,1,.small),(167,1,.small),(1297,1,.small)]),
    (4,.small),
    (1,.small),
    (19,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1077 (n : ℕ) (hl : 1077 ≤ n) (hu : n < 1109) : represented n :=
  rows_spec 1077 data1077 (by decide +kernel) n hl hu

def data1109 : List (ℕ × Cert) :=
  [(4,.small),
    (1,.small),
    (13,.small),
    (15,.small),
    (27,.lucas 3 [(2,5,.small),(23,1,.small),(151,1,.small),(1213,1,.small)]),
    (13,.small),
    (17,.small),
    (2,.small),
    (8,.small),
    (36,.lucas 6 [(2,1,.small),(3,1,.small),(19,1,.small),(97,1,.small),(6214511,1,.small)]),
    (10,.small),
    (19,.small),
    (3,.small),
    (24,.lucas 6 [(2,1,.small),(3,2,.small),(7,1,.small),(137941,1,.small)]),
    (6,.small),
    (27,.lucas 2 [(2,2,.small),(5,1,.small),(6740999,1,.small)]),
    (12,.small),
    (1,.small),
    (2,.small),
    (3,.small),
    (8,.small),
    (5,.small),
    (22,.small),
    (23,.small),
    (12,.small),
    (8,.small),
    (1,.small),
    (3,.small),
    (3,.small),
    (17,.small),
    (2,.small),
    (10,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1109 (n : ℕ) (hl : 1109 ≤ n) (hu : n < 1141) : represented n :=
  rows_spec 1109 data1109 (by decide +kernel) n hl hu

def data1141 : List (ℕ × Cert) :=
  [(12,.small),
    (4,.small),
    (9,.small),
    (2,.small),
    (8,.small),
    (12,.small),
    (1,.small),
    (11,.small),
    (8,.small),
    (8,.small),
    (33,.lucas 3 [(2,4,.small),(536910007,1,.lucas 3 [(2,1,.small),(3,1,.small),(41,1,.small),(2182561,1,.small)])]),
    (3,.small),
    (11,.small),
    (9,.small),
    (1,.small),
    (2,.small),
    (11,.small),
    (9,.small),
    (1,.small),
    (26,.lucas 17 [(2,3,.small),(3,1,.small),(157,1,.small),(17981,1,.small)]),
    (12,.small),
    (12,.small),
    (5,.small),
    (7,.small),
    (7,.small),
    (20,.small),
    (61,.lucas 2 [(2,1,.small),(11,1,.small),(5501,1,.small),(19053089597051,1,.lucas 2 [(2,1,.small),(5,2,.small),(83,1,.small),(37159,1,.small),(123553,1,.small)])]),
    (7,.small),
    (11,.small),
    (4,.small),
    (17,.small),
    (2,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1141 (n : ℕ) (hl : 1141 ≤ n) (hu : n < 1173) : represented n :=
  rows_spec 1141 data1141 (by decide +kernel) n hl hu

def data1173 : List (ℕ × Cert) :=
  [(7,.small),
    (4,.small),
    (9,.small),
    (6,.small),
    (8,.small),
    (44,.lucas 11 [(2,3,.small),(3,1,.small),(5,1,.small),(31,1,.small),(37,1,.small),(211,1,.small),(257,1,.small),(2357,1,.small)]),
    (2,.small),
    (6,.small),
    (11,.small),
    (1,.small),
    (6,.small),
    (2,.small),
    (7,.small),
    (1,.small),
    (10,.small),
    (6,.small),
    (4,.small),
    (4,.small),
    (1,.small),
    (19,.small),
    (12,.small),
    (9,.small),
    (1,.small),
    (14,.small),
    (4,.small),
    (16,.small),
    (9,.small),
    (3,.small),
    (8,.small),
    (20,.small),
    (9,.small),
    (19,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1173 (n : ℕ) (hl : 1173 ≤ n) (hu : n < 1205) : represented n :=
  rows_spec 1173 data1173 (by decide +kernel) n hl hu

def data1205 : List (ℕ × Cert) :=
  [(8,.small),
    (8,.small),
    (1,.small),
    (3,.small),
    (15,.small),
    (1,.small),
    (6,.small),
    (22,.small),
    (7,.small),
    (16,.small),
    (1,.small),
    (2,.small),
    (15,.small),
    (8,.small),
    (5,.small),
    (23,.small),
    (16,.small),
    (1,.small),
    (14,.small),
    (82,.lucas 2 [(2,2,.small),(3,1,.small),(19,1,.small),(29,1,.small),(449,1,.small),(2203,1,.small),(6949,1,.small),(106400495321,1,.lucas 6 [(2,3,.small),(5,1,.small),(7,2,.small),(54285967,1,.lucas 3 [(2,1,.small),(3,2,.small),(7,1,.small),(430841,1,.small)])])]),
    (4,.small),
    (16,.small),
    (2,.small),
    (26,.lucas 2 [(2,1,.small),(3,2,.small),(113,1,.small),(33349,1,.small)]),
    (8,.small),
    (16,.small),
    (1,.small),
    (27,.lucas 5 [(2,1,.small),(13,1,.small),(5190167,1,.small)]),
    (8,.small),
    (13,.small),
    (6,.small),
    (3,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1205 (n : ℕ) (hl : 1205 ≤ n) (hu : n < 1237) : represented n :=
  rows_spec 1205 data1205 (by decide +kernel) n hl hu

def data1237 : List (ℕ × Cert) :=
  [(32,.lucas 11 [(2,1,.small),(3,1,.small),(5,1,.small),(137,1,.small),(179,1,.small),(5839,1,.small)]),
    (12,.small),
    (1,.small),
    (19,.small),
    (11,.small),
    (1,.small),
    (6,.small),
    (3,.small),
    (12,.small),
    (12,.small),
    (2,.small),
    (7,.small),
    (12,.small),
    (8,.small),
    (14,.small),
    (19,.small),
    (3,.small),
    (8,.small),
    (1,.small),
    (2,.small),
    (7,.small),
    (4,.small),
    (9,.small),
    (6,.small),
    (28,.lucas 10 [(2,3,.small),(3,1,.small),(71,1,.small),(239,1,.small),(661,1,.small)]),
    (4,.small),
    (14,.small),
    (7,.small),
    (11,.small),
    (4,.small),
    (10,.small),
    (14,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1237 (n : ℕ) (hl : 1237 ≤ n) (hu : n < 1269) : represented n :=
  rows_spec 1237 data1237 (by decide +kernel) n hl hu

def data1269 : List (ℕ × Cert) :=
  [(3,.small),
    (4,.small),
    (21,.small),
    (2,.small),
    (8,.small),
    (20,.small),
    (9,.small),
    (2,.small),
    (3,.small),
    (4,.small),
    (54,.lucas 2 [(2,2,.small),(7,1,.small),(211,1,.small),(2393,1,.small),(6899,1,.small),(184693,1,.small)]),
    (38,.lucas 5 [(2,1,.small),(3,1,.small),(3881,1,.small),(11804461,1,.lucas 2 [(2,2,.small),(3,1,.small),(5,1,.small),(17,1,.small),(71,1,.small),(163,1,.small)])]),
    (4,.small),
    (8,.small),
    (33,.lucas 2 [(2,1,.small),(31,1,.small),(163,1,.small),(850061,1,.small)]),
    (2,.small),
    (7,.small),
    (5,.small),
    (9,.small),
    (19,.small),
    (3,.small),
    (1,.small),
    (2,.small),
    (11,.small),
    (3,.small),
    (1,.small),
    (30,.lucas 17 [(2,3,.small),(3,1,.small),(11,1,.small),(19,1,.small),(29,1,.small),(83,1,.small),(89,1,.small)]),
    (15,.small),
    (8,.small),
    (9,.small),
    (13,.small),
    (6,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1269 (n : ℕ) (hl : 1269 ≤ n) (hu : n < 1301) : represented n :=
  rows_spec 1269 data1269 (by decide +kernel) n hl hu

def data1301 : List (ℕ × Cert) :=
  [(15,.small),
    (1,.small),
    (14,.small),
    (10,.small),
    (7,.small),
    (1,.small),
    (82,.lucas 2 [(2,2,.small),(1208925819614629174893907,1,.lucas 5 [(2,1,.small),(3,1,.small),(17,1,.small),(19,1,.small),(53,1,.small),(337,1,.small),(34925297156670317,1,.lucas 2 [(2,2,.small),(11,1,.small),(53,1,.small),(619613,1,.small),(24170801,1,.lucas 6 [(2,4,.small),(5,2,.small),(60427,1,.small)])])])]),
    (7,.small),
    (11,.small),
    (5,.small),
    (1,.small),
    (2,.small),
    (3,.small),
    (13,.small),
    (6,.small),
    (2,.small),
    (7,.small),
    (8,.small),
    (81,.lucas 2 [(2,2,.small),(7,1,.small),(11,1,.small),(7850167659835254383699,1,.lucas 2 [(2,1,.small),(19,1,.small),(11411,1,.small),(10567,1,.small),(1713246774583,1,.lucas 3 [(2,1,.small),(3,1,.small),(7,1,.small),(40791589871,1,.lucas 7 [(2,1,.small),(5,1,.small),(2591,1,.small),(1574357,1,.small)])])])]),
    (7,.small),
    (11,.small),
    (8,.small),
    (57,.lucas 2 [(2,1,.small),(7,1,.small),(2557,1,.small),(4025788817159,1,.lucas 7 [(2,1,.small),(2012894408579,1,.lucas 2 [(2,1,.small),(387503,1,.small),(2597263,1,.small)])])]),
    (10,.small),
    (11,.small),
    (12,.small),
    (17,.small),
    (6,.small),
    (8,.small),
    (4,.small),
    (6,.small),
    (15,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1301 (n : ℕ) (hl : 1301 ≤ n) (hu : n < 1333) : represented n :=
  rows_spec 1301 data1301 (by decide +kernel) n hl hu

def data1333 : List (ℕ × Cert) :=
  [(19,.small),
    (8,.small),
    (18,.small),
    (14,.small),
    (11,.small),
    (8,.small),
    (30,.lucas 2 [(2,1,.small),(7,1,.small),(11,1,.small),(1237,1,.small),(5641,1,.small)]),
    (18,.small),
    (3,.small),
    (12,.small),
    (9,.small),
    (7,.small),
    (8,.small),
    (4,.small),
    (2,.small),
    (7,.small),
    (3,.small),
    (1,.small),
    (6,.small),
    (3,.small),
    (15,.small),
    (12,.small),
    (5,.small),
    (15,.small),
    (7,.small),
    (9,.small),
    (2,.small),
    (7,.small),
    (15,.small),
    (1,.small),
    (6,.small),
    (15,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1333 (n : ℕ) (hl : 1333 ≤ n) (hu : n < 1365) : represented n :=
  rows_spec 1333 data1333 (by decide +kernel) n hl hu

def data1365 : List (ℕ × Cert) :=
  [(20,.small),
    (8,.small),
    (17,.small),
    (3,.small),
    (7,.small),
    (4,.small),
    (61,.lucas 3 [(2,4,.small),(14947,1,.small),(9641746710103,1,.lucas 5 [(2,1,.small),(3,1,.small),(13,1,.small),(2287,1,.small),(54049907,1,.lucas 2 [(2,1,.small),(47,1,.small),(709,1,.small),(811,1,.small)])])]),
    (19,.small),
    (28,.lucas 3 [(2,5,.small),(5,1,.small),(229,1,.small),(7351,1,.small)]),
    (16,.small),
    (5,.small),
    (11,.small),
    (12,.small),
    (8,.small),
    (29,.lucas 2 [(2,2,.small),(47,1,.small),(431,1,.small),(6637,1,.small)]),
    (6,.small),
    (12,.small),
    (9,.small),
    (13,.small),
    (2,.small),
    (4,.small),
    (12,.small),
    (2,.small),
    (146,.lucas 5 [(2,1,.small),(3,1,.small),(121711,1,.small),(412820141,1,.lucas 2 [(2,2,.small),(5,1,.small),(20641007,1,.lucas 5 [(2,1,.small),(1153,1,.small),(8951,1,.small)])]),(295894851109143586497824913511,1,.lucas 3 [(2,1,.small),(3,1,.small),(5,1,.small),(7,1,.small),(47,1,.small),(257,1,.small),(116650641652432433502389,1,.lucas 2 [(2,2,.small),(19,1,.small),(31,1,.small),(49512156898315973473,1,.lucas 5 [(2,5,.small),(3,3,.small),(13,1,.small),(53,1,.small),(83172332584657,1,.lucas 5 [(2,4,.small),(3,2,.small),(7,2,.small),(197,1,.small),(59834833,1,.lucas 10 [(2,4,.small),(3,1,.small),(17,1,.small),(73327,1,.small)])])])])])]),
    (7,.small),
    (1,.small),
    (6,.small),
    (18,.small),
    (7,.small),
    (8,.small),
    (9,.small),
    (2,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1365 (n : ℕ) (hl : 1365 ≤ n) (hu : n < 1397) : represented n :=
  rows_spec 1365 data1365 (by decide +kernel) n hl hu

def data1397 : List (ℕ × Cert) :=
  [(8,.small),
    (24,.lucas 13 [(2,4,.small),(3,1,.small),(5,1,.small),(41,1,.small),(1801,1,.small)]),
    (5,.small),
    (147,.lucas 7 [(2,1,.small),(7,1,.small),(17,1,.small),(685319,1,.small),(1014571,1,.small),(1209583183,1,.lucas 3 [(2,1,.small),(3,1,.small),(201597197,1,.lucas 2 [(2,2,.small),(50399299,1,.lucas 2 [(2,1,.small),(3,2,.small),(61,1,.small),(197,1,.small),(233,1,.small)])])]),(891294955233266829923,1,.lucas 2 [(2,1,.small),(89,1,.small),(5007275029400375449,1,.lucas 17 [(2,3,.small),(3,7,.small),(19,1,.small),(31,1,.small),(485900539517,1,.lucas 3 [(2,2,.small),(7,1,.small),(311,1,.small),(389,1,.small),(143443,1,.small)])])])]),
    (7,.small),
    (1,.small),
    (9,.small),
    (30,.lucas 13 [(2,4,.small),(3,1,.small),(11,1,.small),(2035391,1,.small)]),
    (4,.small),
    (4,.small),
    (1,.small),
    (18,.small),
    (11,.small),
    (9,.small),
    (25,.lucas 5 [(2,1,.small),(17257811,1,.lucas 7 [(2,1,.small),(5,1,.small),(1725781,1,.small)])]),
    (11,.small),
    (7,.small),
    (8,.small),
    (18,.small),
    (2,.small),
    (4,.small),
    (5,.small),
    (2,.small),
    (19,.small),
    (4,.small),
    (4,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1397 (n : ℕ) (hl : 1397 ≤ n) (hu : n < 1423) : represented n :=
  rows_spec 1397 data1397 (by decide +kernel) n hl hu

def data1424 : List (ℕ × Cert) :=
  [(14,.small),
    (12,.small),
    (1,.small),
    (9,.small),
    (3,.small),
    (44,.lucas 2 [(2,2,.small),(3,1,.small),(5,1,.small),(17,1,.small),(17247242161,1,.lucas 13 [(2,4,.small),(3,2,.small),(5,1,.small),(37,1,.small),(271,1,.small),(2389,1,.small)])]),
    (8,.small),
    (1,.small),
    (7,.small),
    (3,.small),
    (28,.lucas 10 [(2,6,.small),(3,3,.small),(23,1,.small),(6779,1,.small)]),
    (6,.small),
    (6,.small),
    (3,.small),
    (5,.small),
    (30,.lucas 11 [(2,6,.small),(3,1,.small),(13,1,.small),(23,1,.small),(97,1,.small),(193,1,.small)]),
    (10,.small),
    (7,.small),
    (8,.small),
    (9,.small),
    (2,.small),
    (3,.small),
    (1,.small),
    (1,.small),
    (15,.small),
    (3,.small),
    (5,.small),
    (17,.small),
    (2,.small),
    (11,.small),
    (4,.small),
    (18,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1424 (n : ℕ) (hl : 1424 ≤ n) (hu : n < 1456) : represented n :=
  rows_spec 1424 data1424 (by decide +kernel) n hl hu

def data1456 : List (ℕ × Cert) :=
  [(6,.small),
    (4,.small),
    (8,.small),
    (1,.small),
    (11,.small),
    (3,.small),
    (4,.small),
    (14,.small),
    (3,.small),
    (7,.small),
    (12,.small),
    (10,.small),
    (6,.small),
    (8,.small),
    (1,.small),
    (6,.small),
    (11,.small),
    (15,.small),
    (20,.small),
    (6,.small),
    (22,.small),
    (19,.small),
    (4,.small),
    (30,.lucas 17 [(2,2,.small),(3,3,.small),(7,1,.small),(811,1,.small),(1753,1,.small)]),
    (10,.small),
    (3,.small),
    (1,.small),
    (14,.small),
    (15,.small),
    (7,.small),
    (8,.small),
    (9,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1456 (n : ℕ) (hl : 1456 ≤ n) (hu : n < 1488) : represented n :=
  rows_spec 1456 data1456 (by decide +kernel) n hl hu

def data1488 : List (ℕ × Cert) :=
  [(6,.small),
    (4,.small),
    (9,.small),
    (2,.small),
    (7,.small),
    (3,.small),
    (1,.small),
    (10,.small),
    (6,.small),
    (8,.small),
    (16,.small),
    (2,.small),
    (3,.small),
    (7,.small),
    (8,.small),
    (6,.small),
    (22,.small),
    (3,.small),
    (4,.small),
    (13,.small),
    (14,.small),
    (8,.small),
    (4,.small),
    (17,.small),
    (30,.lucas 3 [(2,1,.small),(3,1,.small),(179140121,1,.lucas 3 [(2,3,.small),(5,1,.small),(241,1,.small),(18583,1,.small)])]),
    (16,.small),
    (9,.small),
    (1,.small),
    (7,.small),
    (11,.small),
    (8,.small),
    (10,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1488 (n : ℕ) (hl : 1488 ≤ n) (hu : n < 1520) : represented n :=
  rows_spec 1488 data1488 (by decide +kernel) n hl hu

def data1520 : List (ℕ × Cert) :=
  [(27,.lucas 7 [(2,1,.small),(67666499,1,.lucas 2 [(2,1,.small),(33833249,1,.lucas 3 [(2,5,.small),(743,1,.small),(1423,1,.small)])])]),
    (12,.small),
    (4,.small),
    (34,.lucas 3 [(2,3,.small),(157,1,.small),(163,1,.small),(83921,1,.small)]),
    (2,.small),
    (7,.small),
    (8,.small),
    (1,.small),
    (7,.small),
    (11,.small),
    (1,.small),
    (13,.small),
    (15,.small),
    (8,.small),
    (1,.small),
    (10,.small),
    (3,.small),
    (7,.small),
    (33,.lucas 3 [(2,4,.small),(7,1,.small),(76705963,1,.lucas 2 [(2,1,.small),(3,1,.small),(241,1,.small),(53047,1,.small)])]),
    (10,.small),
    (7,.small),
    (4,.small),
    (9,.small),
    (26,.lucas 17 [(2,1,.small),(3,3,.small),(79,1,.small),(16001,1,.small)]),
    (10,.small),
    (12,.small),
    (13,.small),
    (9,.small),
    (3,.small),
    (12,.small),
    (12,.small),
    (1,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1520 (n : ℕ) (hl : 1520 ≤ n) (hu : n < 1552) : represented n :=
  rows_spec 1520 data1520 (by decide +kernel) n hl hu

def data1552 : List (ℕ × Cert) :=
  [(2,.small),
    (4,.small),
    (4,.small),
    (1,.small),
    (2,.small),
    (3,.small),
    (5,.small),
    (2,.small),
    (6,.small),
    (4,.small),
    (21,.small),
    (33,.lucas 5 [(2,1,.small),(41,1,.small),(307,1,.small),(341269,1,.small)]),
    (19,.small),
    (3,.small),
    (1,.small),
    (30,.lucas 3 [(2,8,.small),(4198921,1,.small)]),
    (15,.small),
    (15,.small),
    (4,.small),
    (2,.small),
    (30,.lucas 2 [(2,2,.small),(3,1,.small),(89577623,1,.lucas 5 [(2,1,.small),(44788811,1,.lucas 2 [(2,1,.small),(5,1,.small),(11,1,.small),(41,1,.small),(9931,1,.small)])])]),
    (11,.small),
    (4,.small),
    (46,.lucas 10 [(2,2,.small),(3,1,.small),(7,1,.small),(23,1,.small),(36422746039,1,.lucas 3 [(2,1,.small),(3,3,.small),(7,1,.small),(96356471,1,.lucas 7 [(2,1,.small),(5,1,.small),(7,1,.small),(911,1,.small),(1511,1,.small)])])]),
    (2,.small),
    (3,.small),
    (13,.small),
    (1,.small),
    (3,.small),
    (12,.small),
    (4,.small),
    (5,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1552 (n : ℕ) (hl : 1552 ≤ n) (hu : n < 1584) : represented n :=
  rows_spec 1552 data1552 (by decide +kernel) n hl hu

def data1584 : List (ℕ × Cert) :=
  [(7,.small),
    (11,.small),
    (16,.small),
    (49,.lucas 2 [(2,1,.small),(43,1,.small),(89,1,.small),(73549771963,1,.lucas 2 [(2,1,.small),(3,1,.small),(227,1,.small),(54001301,1,.lucas 10 [(2,2,.small),(5,2,.small),(307,1,.small),(1759,1,.small)])])]),
    (6,.small),
    (12,.small),
    (9,.small),
    (2,.small),
    (3,.small),
    (3,.small),
    (16,.small),
    (5,.small),
    (6,.small),
    (8,.small),
    (8,.small),
    (2,.small),
    (19,.small),
    (11,.small),
    (8,.small),
    (13,.small),
    (2,.small),
    (4,.small),
    (1,.small),
    (9,.small),
    (3,.small),
    (4,.small),
    (9,.small),
    (13,.small),
    (31,.lucas 2 [(2,1,.small),(1074367109,1,.lucas 2 [(2,2,.small),(59,1,.small),(4552403,1,.small)])]),
    (15,.small),
    (1,.small),
    (6,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1584 (n : ℕ) (hl : 1584 ≤ n) (hu : n < 1616) : represented n :=
  rows_spec 1584 data1584 (by decide +kernel) n hl hu

def data1616 : List (ℕ × Cert) :=
  [(34,.lucas 3 [(2,3,.small),(19,1,.small),(113033693,1,.lucas 2 [(2,2,.small),(28258423,1,.lucas 3 [(2,1,.small),(3,1,.small),(31,1,.small),(139,1,.small),(1093,1,.small)])])]),
    (7,.small),
    (4,.small),
    (2,.small),
    (18,.small),
    (12,.small),
    (16,.small),
    (13,.small),
    (2,.small),
    (3,.small),
    (13,.small),
    (10,.small),
    (26,.lucas 2 [(2,1,.small),(3,1,.small),(137,1,.small),(83203,1,.small)]),
    (4,.small),
    (4,.small),
    (33,.lucas 3 [(2,5,.small),(268475381,1,.lucas 2 [(2,2,.small),(5,1,.small),(41,1,.small),(327409,1,.small)])]),
    (2,.small),
    (11,.small),
    (9,.small),
    (1,.small),
    (23,.small),
    (71,.lucas 3 [(2,4,.small),(11,1,.small),(43,1,.small),(30497,1,.small),(10230372542773,1,.lucas 2 [(2,2,.small),(3,2,.small),(284177015077,1,.lucas 5 [(2,2,.small),(3,1,.small),(19,1,.small),(1246390417,1,.lucas 15 [(2,4,.small),(3,4,.small),(83,1,.small),(11587,1,.small)])])])]),
    (24,.lucas 22 [(2,3,.small),(3,1,.small),(5,1,.small),(17,1,.small),(8863,1,.small)]),
    (1,.small),
    (15,.small),
    (19,.small),
    (1,.small),
    (6,.small),
    (14,.small),
    (4,.small),
    (5,.small),
    (1,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1616 (n : ℕ) (hl : 1616 ≤ n) (hu : n < 1648) : represented n :=
  rows_spec 1616 data1616 (by decide +kernel) n hl hu

def data1648 : List (ℕ × Cert) :=
  [(7,.small),
    (11,.small),
    (12,.small),
    (5,.small),
    (10,.small),
    (4,.small),
    (12,.small),
    (58,.lucas 2 [(2,1,.small),(144115188076493873,1,.lucas 3 [(2,4,.small),(7,1,.small),(1286742750682981,1,.lucas 10 [(2,2,.small),(3,1,.small),(5,1,.small),(37,1,.small),(313,1,.small),(22853,1,.small),(81031,1,.small)])])]),
    (26,.lucas 3 [(2,4,.small),(11,1,.small),(239,1,.small),(1627,1,.small)]),
    (7,.small),
    (20,.small),
    (1,.small),
    (7,.small),
    (16,.small),
    (9,.small),
    (6,.small),
    (15,.small),
    (4,.small),
    (1,.small),
    (2,.small),
    (3,.small),
    (11,.small),
    (4,.small),
    (2,.small),
    (10,.small),
    (3,.small),
    (1,.small),
    (1,.small),
    (2,.small),
    (7,.small),
    (12,.small),
    (21,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1648 (n : ℕ) (hl : 1648 ≤ n) (hu : n < 1680) : represented n :=
  rows_spec 1648 data1648 (by decide +kernel) n hl hu

def data1680 : List (ℕ × Cert) :=
  [(3,.small),
    (4,.small),
    (4,.small),
    (14,.small),
    (22,.small),
    (3,.small),
    (4,.small),
    (10,.small),
    (6,.small),
    (12,.small),
    (12,.small),
    (6,.small),
    (2,.small),
    (4,.small),
    (9,.small),
    (10,.small),
    (2,.small),
    (15,.small),
    (12,.small),
    (1,.small),
    (15,.small),
    (3,.small),
    (8,.small),
    (65,.lucas 2 [(2,2,.small),(193,1,.small),(47789492418938401,1,.lucas 7 [(2,5,.small),(3,1,.small),(5,2,.small),(13,1,.small),(103,1,.small),(14871014569,1,.lucas 7 [(2,3,.small),(3,2,.small),(101,1,.small),(2044969,1,.small)])])]),
    (3,.small),
    (7,.small),
    (5,.small),
    (13,.small),
    (19,.small),
    (4,.small),
    (4,.small),
    (25,.lucas 2 [(2,2,.small),(8744143,1,.small)])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1680 (n : ℕ) (hl : 1680 ≤ n) (hu : n < 1712) : represented n :=
  rows_spec 1680 data1680 (by decide +kernel) n hl hu

def data1712 : List (ℕ × Cert) :=
  [(10,.small),
    (4,.small),
    (20,.small),
    (21,.small),
    (14,.small),
    (8,.small),
    (12,.small),
    (13,.small),
    (11,.small),
    (16,.small),
    (1,.small),
    (18,.small),
    (2,.small),
    (4,.small),
    (4,.small),
    (10,.small),
    (14,.small),
    (7,.small),
    (8,.small),
    (1,.small),
    (7,.small),
    (4,.small),
    (12,.small),
    (1,.small),
    (15,.small),
    (31,.lucas 11 [(2,1,.small),(1074469859,1,.lucas 2 [(2,1,.small),(7,1,.small),(11,1,.small),(31,1,.small),(225067,1,.small)])]),
    (8,.small),
    (2,.small),
    (7,.small),
    (12,.small),
    (4,.small),
    (6,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1712 (n : ℕ) (hl : 1712 ≤ n) (hu : n < 1744) : represented n :=
  rows_spec 1712 data1712 (by decide +kernel) n hl hu

def data1744 : List (ℕ × Cert) :=
  [(7,.small),
    (12,.small),
    (13,.small),
    (1,.small),
    (3,.small),
    (7,.small),
    (16,.small),
    (5,.small),
    (15,.small),
    (44,.lucas 11 [(2,1,.small),(3,1,.small),(5,1,.small),(373,1,.small),(1572134719,1,.lucas 3 [(2,1,.small),(3,1,.small),(7,2,.small),(11,1,.small),(29,1,.small),(16763,1,.small)])]),
    (12,.small),
    (10,.small),
    (47,.lucas 2 [(2,1,.small),(41,1,.small),(43,1,.small),(89,1,.small),(448474223,1,.lucas 5 [(2,1,.small),(7,1,.small),(59,1,.small),(542947,1,.small)])]),
    (4,.small),
    (16,.small),
    (2,.small),
    (6,.small),
    (16,.small),
    (12,.small),
    (14,.small),
    (3,.small),
    (8,.small),
    (17,.small),
    (1,.small),
    (18,.small),
    (4,.small),
    (12,.small),
    (2,.small),
    (2,.small),
    (3,.small),
    (16,.small),
    (66,.lucas 3 [(2,1,.small),(3,4,.small),(769,1,.small),(1429,1,.small),(414482435009,1,.lucas 3 [(2,6,.small),(421,1,.small),(15383107,1,.lucas 2 [(2,1,.small),(3,2,.small),(854617,1,.small)])])])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1744 (n : ℕ) (hl : 1744 ≤ n) (hu : n < 1776) : represented n :=
  rows_spec 1744 data1744 (by decide +kernel) n hl hu

def data1776 : List (ℕ × Cert) :=
  [(7,.small),
    (8,.small),
    (16,.small),
    (1,.small),
    (18,.small),
    (3,.small),
    (8,.small),
    (14,.small),
    (27,.lucas 6 [(2,1,.small),(5,1,.small),(7,1,.small),(983,1,.small),(1973,1,.small)]),
    (3,.small),
    (16,.small),
    (9,.small),
    (15,.small),
    (19,.small),
    (5,.small),
    (21,.small),
    (2,.small),
    (8,.small),
    (1,.small),
    (26,.lucas 2 [(2,2,.small),(3,2,.small),(1907623,1,.small)]),
    (6,.small),
    (3,.small),
    (4,.small),
    (21,.small),
    (3,.small),
    (8,.small),
    (16,.small),
    (9,.small),
    (2,.small),
    (15,.small),
    (8,.small),
    (1,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1776 (n : ℕ) (hl : 1776 ≤ n) (hu : n < 1808) : represented n :=
  rows_spec 1776 data1776 (by decide +kernel) n hl hu

def data1808 : List (ℕ × Cert) :=
  [(3,.small),
    (12,.small),
    (1,.small),
    (21,.small),
    (18,.small),
    (4,.small),
    (5,.small),
    (45,.lucas 5 [(2,1,.small),(7,1,.small),(17,1,.small),(2087,1,.small),(70835411,1,.lucas 6 [(2,1,.small),(5,1,.small),(7083541,1,.small)])]),
    (2,.small),
    (12,.small),
    (4,.small),
    (1,.small),
    (11,.small),
    (19,.small),
    (8,.small),
    (5,.small),
    (7,.small),
    (7,.small),
    (5,.small),
    (1,.small),
    (14,.small),
    (8,.small),
    (9,.small),
    (5,.small),
    (2,.small),
    (8,.small),
    (8,.small),
    (10,.small),
    (7,.small),
    (19,.small),
    (5,.small),
    (1,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1808 (n : ℕ) (hl : 1808 ≤ n) (hu : n < 1840) : represented n :=
  rows_spec 1808 data1808 (by decide +kernel) n hl hu

def data1840 : List (ℕ × Cert) :=
  [(31,.lucas 5 [(2,3,.small),(7,2,.small),(13,1,.small),(421727,1,.small)]),
    (12,.small),
    (4,.small),
    (17,.small),
    (2,.small),
    (3,.small),
    (4,.small),
    (38,.lucas 7 [(2,3,.small),(3,1,.small),(83,1,.small),(4271,1,.small),(32309,1,.small)]),
    (27,.lucas 2 [(2,1,.small),(29,1,.small),(31,1,.small),(75571,1,.small)]),
    (8,.small),
    (21,.small),
    (1,.small),
    (7,.small),
    (4,.small),
    (9,.small),
    (6,.small),
    (3,.small),
    (4,.small),
    (25,.lucas 2 [(2,2,.small),(239,1,.small),(36857,1,.small)]),
    (21,.small),
    (15,.small),
    (12,.small),
    (8,.small),
    (26,.lucas 2 [(2,1,.small),(13,1,.small),(2646041,1,.small)]),
    (19,.small),
    (11,.small),
    (1,.small),
    (1,.small),
    (15,.small),
    (12,.small),
    (8,.small),
    (2,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1840 (n : ℕ) (hl : 1840 ≤ n) (hu : n < 1872) : represented n :=
  rows_spec 1840 data1840 (by decide +kernel) n hl hu

def data1872 : List (ℕ × Cert) :=
  [(2,.small),
    (4,.small),
    (12,.small),
    (1,.small),
    (7,.small),
    (3,.small),
    (8,.small),
    (13,.small),
    (3,.small),
    (16,.small),
    (12,.small),
    (9,.small),
    (3,.small),
    (11,.small),
    (5,.small),
    (1,.small),
    (31,.lucas 6 [(2,5,.small),(5,2,.small),(43,1,.small),(62477,1,.small)]),
    (8,.small),
    (4,.small),
    (1,.small),
    (15,.small),
    (12,.small),
    (1,.small),
    (18,.small),
    (26,.lucas 3 [(2,3,.small),(8607281,1,.small)]),
    (16,.small),
    (8,.small),
    (2,.small),
    (18,.small),
    (8,.small),
    (1,.small),
    (14,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1872 (n : ℕ) (hl : 1872 ≤ n) (hu : n < 1904) : represented n :=
  rows_spec 1872 data1872 (by decide +kernel) n hl hu

def data1904 : List (ℕ × Cert) :=
  [(2,.small),
    (4,.small),
    (1,.small),
    (17,.small),
    (38,.lucas 3 [(2,3,.small),(31,1,.small),(1108385711,1,.lucas 11 [(2,1,.small),(5,1,.small),(19,1,.small),(5833609,1,.small)])]),
    (7,.small),
    (5,.small),
    (2,.small),
    (47,.lucas 2 [(2,2,.small),(35184372523843,1,.lucas 3 [(2,1,.small),(3,1,.small),(5864062087307,1,.lucas 2 [(2,1,.small),(511583,1,.small),(5731291,1,.small)])])]),
    (15,.small),
    (9,.small),
    (1,.small),
    (3,.small),
    (4,.small),
    (8,.small),
    (2,.small),
    (15,.small),
    (23,.small),
    (4,.small),
    (14,.small),
    (7,.small),
    (8,.small),
    (8,.small),
    (10,.small),
    (15,.small),
    (4,.small),
    (5,.small),
    (17,.small),
    (3,.small),
    (4,.small),
    (21,.small),
    (1,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1904 (n : ℕ) (hl : 1904 ≤ n) (hu : n < 1936) : represented n :=
  rows_spec 1904 data1904 (by decide +kernel) n hl hu

def data1936 : List (ℕ × Cert) :=
  [(6,.small),
    (3,.small),
    (8,.small),
    (13,.small),
    (15,.small),
    (16,.small),
    (1,.small),
    (6,.small),
    (2,.small),
    (8,.small),
    (12,.small),
    (2,.small),
    (18,.small),
    (3,.small),
    (45,.lucas 3 [(2,3,.small),(97,1,.small),(3037,1,.small),(14929433,1,.lucas 3 [(2,3,.small),(7,1,.small),(29,2,.small),(317,1,.small)])]),
    (22,.small),
    (18,.small),
    (4,.small),
    (1,.small),
    (21,.small),
    (3,.small),
    (8,.small),
    (12,.small),
    (9,.small),
    (7,.small),
    (24,.lucas 11 [(2,3,.small),(3,1,.small),(13,1,.small),(17,1,.small),(3517,1,.small)]),
    (12,.small),
    (5,.small),
    (3,.small),
    (3,.small),
    (4,.small),
    (53,.lucas 5 [(2,1,.small),(19,1,.small),(237031559383517,1,.lucas 2 [(2,2,.small),(127291,1,.small),(465530869,1,.lucas 2 [(2,2,.small),(3,3,.small),(11,1,.small),(391861,1,.small)])])])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1936 (n : ℕ) (hl : 1936 ≤ n) (hu : n < 1968) : represented n :=
  rows_spec 1936 data1936 (by decide +kernel) n hl hu

def data1968 : List (ℕ × Cert) :=
  [(7,.small),
    (20,.small),
    (4,.small),
    (13,.small),
    (7,.small),
    (4,.small),
    (9,.small),
    (1,.small),
    (3,.small),
    (3,.small),
    (4,.small),
    (5,.small),
    (10,.small),
    (8,.small),
    (8,.small),
    (13,.small),
    (7,.small),
    (4,.small),
    (1,.small),
    (13,.small),
    (11,.small),
    (15,.small),
    (1,.small),
    (14,.small),
    (3,.small),
    (16,.small),
    (8,.small),
    (6,.small),
    (2,.small),
    (12,.small),
    (12,.small),
    (1,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block1968 (n : ℕ) (hl : 1968 ≤ n) (hu : n < 2000) : represented n :=
  rows_spec 1968 data1968 (by decide +kernel) n hl hu

def data2000 : List (ℕ × Cert) :=
  [(3,.small),
    (8,.small),
    (13,.small),
    (17,.small),
    (3,.small),
    (7,.small),
    (4,.small),
    (1,.small),
    (31,.lucas 2 [(2,2,.small),(5,2,.small),(7,2,.small),(438661,1,.small)]),
    (8,.small),
    (1,.small),
    (13,.small),
    (22,.small),
    (12,.small),
    (1,.small),
    (9,.small),
    (3,.small),
    (7,.small),
    (4,.small),
    (9,.small),
    (47,.lucas 7 [(2,1,.small),(163,1,.small),(617,1,.small),(699692209,1,.lucas 7 [(2,4,.small),(3,1,.small),(14576921,1,.lucas 3 [(2,3,.small),(5,1,.small),(364423,1,.small)])])]),
    (4,.small),
    (13,.small),
    (65,.lucas 2 [(2,2,.small),(79,1,.small),(2213,1,.small),(10747783,1,.lucas 5 [(2,1,.small),(3,3,.small),(199033,1,.small)]),(4908653,1,.small)]),
    (27,.lucas 10 [(2,1,.small),(5,1,.small),(271,1,.small),(50263,1,.small)]),
    (12,.small),
    (1,.small),
    (17,.small),
    (3,.small),
    (4,.small),
    (8,.small),
    (13,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2000 (n : ℕ) (hl : 2000 ≤ n) (hu : n < 2032) : represented n :=
  rows_spec 2000 data2000 (by decide +kernel) n hl hu

def data2032 : List (ℕ × Cert) :=
  [(59,.lucas 7 [(2,1,.small),(288230376152685419,1,.lucas 2 [(2,1,.small),(23,1,.small),(1409,1,.small),(4447038851987,1,.lucas 2 [(2,1,.small),(89,1,.small),(122839,1,.small),(203383,1,.small)])])]),
    (28,.lucas 11 [(2,1,.small),(5,1,.small),(7,1,.small),(3863521,1,.small)]),
    (12,.small),
    (18,.small),
    (26,.lucas 6 [(2,1,.small),(3,2,.small),(11,1,.small),(13,1,.small),(107,1,.small),(251,1,.small)]),
    (3,.small),
    (13,.small),
    (54,.lucas 23 [(2,5,.small),(3,1,.small),(187649984494303,1,.lucas 5 [(2,1,.small),(3,1,.small),(11,1,.small),(127,1,.small),(383,1,.small),(58452367,1,.lucas 3 [(2,1,.small),(3,1,.small),(7,1,.small),(193,1,.small),(7211,1,.small)])])]),
    (18,.small),
    (7,.small),
    (32,.lucas 6 [(2,1,.small),(3,2,.small),(5,2,.small),(1627,1,.small),(5869,1,.small)]),
    (6,.small),
    (7,.small),
    (15,.small),
    (8,.small),
    (2,.small),
    (3,.small),
    (16,.small),
    (1,.small),
    (2,.small),
    (2,.small),
    (8,.small),
    (4,.small),
    (45,.lucas 5 [(2,1,.small),(23,1,.small),(764877698041,1,.lucas 11 [(2,3,.small),(3,1,.small),(5,1,.small),(53,1,.small),(617,1,.small),(194917,1,.small)])]),
    (7,.small),
    (20,.small),
    (8,.small),
    (10,.small),
    (11,.small),
    (4,.small),
    (20,.small),
    (6,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2032 (n : ℕ) (hl : 2032 ≤ n) (hu : n < 2064) : represented n :=
  rows_spec 2032 data2032 (by decide +kernel) n hl hu

def data2064 : List (ℕ × Cert) :=
  [(10,.small),
    (11,.small),
    (17,.small),
    (1,.small),
    (19,.small),
    (3,.small),
    (1,.small),
    (1,.small),
    (2,.small),
    (27,.lucas 3 [(2,10,.small),(133117,1,.small)]),
    (1,.small),
    (5,.small),
    (7,.small),
    (11,.small),
    (4,.small),
    (21,.small),
    (10,.small),
    (4,.small),
    (13,.small),
    (5,.small),
    (2,.small),
    (7,.small),
    (8,.small),
    (30,.lucas 2 [(2,2,.small),(3,1,.small),(7,1,.small),(11,1,.small),(199,1,.small),(5851,1,.small)]),
    (3,.small),
    (16,.small),
    (8,.small),
    (13,.small),
    (19,.small),
    (3,.small),
    (1,.small),
    (25,.lucas 2 [(2,2,.small),(8924479,1,.small)])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2064 (n : ℕ) (hl : 2064 ≤ n) (hu : n < 2096) : represented n :=
  rows_spec 2064 data2064 (by decide +kernel) n hl hu

def data2096 : List (ℕ × Cert) :=
  [(2,.small),
    (8,.small),
    (4,.small),
    (69,.lucas 3 [(2,3,.small),(7,2,.small),(227,1,.small),(431,1,.small),(643,1,.small),(23936989733,1,.lucas 2 [(2,2,.small),(23,2,.small),(11312377,1,.lucas 5 [(2,3,.small),(3,1,.small),(139,1,.small),(3391,1,.small)])])]),
    (15,.small),
    (8,.small),
    (9,.small),
    (26,.lucas 2 [(2,1,.small),(53,1,.small),(653461,1,.small)]),
    (11,.small),
    (3,.small),
    (12,.small),
    (2,.small),
    (14,.small),
    (7,.small),
    (17,.small),
    (6,.small),
    (2,.small),
    (8,.small),
    (12,.small),
    (1,.small),
    (7,.small),
    (12,.small),
    (8,.small),
    (5,.small),
    (30,.lucas 3 [(2,1,.small),(3,1,.small),(11,2,.small),(1481993,1,.small)]),
    (4,.small),
    (8,.small),
    (18,.small),
    (15,.small),
    (4,.small),
    (4,.small),
    (9,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2096 (n : ℕ) (hl : 2096 ≤ n) (hu : n < 2128) : represented n :=
  rows_spec 2096 data2096 (by decide +kernel) n hl hu

def data2128 : List (ℕ × Cert) :=
  [(6,.small),
    (3,.small),
    (12,.small),
    (13,.small),
    (38,.lucas 7 [(2,3,.small),(3,1,.small),(29,1,.small),(394942673,1,.lucas 3 [(2,4,.small),(24683917,1,.lucas 2 [(2,2,.small),(3,1,.small),(2056993,1,.small)])])]),
    (12,.small),
    (1,.small),
    (21,.small),
    (14,.small),
    (12,.small),
    (16,.small),
    (22,.small),
    (6,.small),
    (8,.small),
    (1,.small),
    (5,.small),
    (15,.small),
    (15,.small),
    (4,.small),
    (2,.small),
    (7,.small),
    (4,.small),
    (17,.small),
    (13,.small),
    (23,.lucas 3 [(2,3,.small),(23,1,.small),(29,1,.small),(1997,1,.small)]),
    (8,.small),
    (4,.small),
    (10,.small),
    (14,.small),
    (3,.small),
    (17,.small),
    (2,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2128 (n : ℕ) (hl : 2128 ≤ n) (hu : n < 2160) : represented n :=
  rows_spec 2128 data2128 (by decide +kernel) n hl hu

def data2160 : List (ℕ × Cert) :=
  [(10,.small),
    (11,.small),
    (4,.small),
    (6,.small),
    (2,.small),
    (20,.small),
    (1,.small),
    (1,.small),
    (3,.small),
    (4,.small),
    (12,.small),
    (2,.small),
    (2,.small),
    (11,.small),
    (20,.small),
    (26,.lucas 7 [(2,1,.small),(13,1,.small),(79,1,.small),(33797,1,.small)]),
    (14,.small),
    (4,.small),
    (9,.small),
    (61,.lucas 3 [(2,2,.small),(11,1,.small),(25747,1,.small),(2035403073629,1,.lucas 2 [(2,2,.small),(227,1,.small),(239,1,.small),(9379219,1,.small)])]),
    (6,.small),
    (7,.small),
    (4,.small),
    (5,.small),
    (2,.small),
    (31,.lucas 5 [(2,1,.small),(131,1,.small),(8205361,1,.small)]),
    (8,.small),
    (13,.small),
    (31,.lucas 6 [(2,1,.small),(5,2,.small),(19,1,.small),(2262959,1,.small)]),
    (11,.small),
    (8,.small),
    (2,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2160 (n : ℕ) (hl : 2160 ≤ n) (hu : n < 2192) : represented n :=
  rows_spec 2160 data2160 (by decide +kernel) n hl hu

def data2192 : List (ℕ × Cert) :=
  [(15,.small),
    (7,.small),
    (5,.small),
    (21,.small),
    (3,.small),
    (4,.small),
    (9,.small),
    (2,.small),
    (10,.small),
    (3,.small),
    (4,.small),
    (6,.small),
    (15,.small),
    (12,.small),
    (13,.small),
    (2,.small),
    (6,.small),
    (16,.small),
    (5,.small),
    (6,.small),
    (2,.small),
    (4,.small),
    (1,.small),
    (10,.small),
    (6,.small),
    (3,.small),
    (5,.small),
    (9,.small),
    (3,.small),
    (4,.small),
    (9,.small),
    (9,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2192 (n : ℕ) (hl : 2192 ≤ n) (hu : n < 2224) : represented n :=
  rows_spec 2192 data2192 (by decide +kernel) n hl hu

def data2224 : List (ℕ × Cert) :=
  [(2,.small),
    (12,.small),
    (16,.small),
    (1,.small),
    (18,.small),
    (19,.small),
    (25,.lucas 2 [(2,1,.small),(281,1,.small),(64033,1,.small)]),
    (2,.small),
    (10,.small),
    (8,.small),
    (4,.small),
    (18,.small),
    (6,.small),
    (3,.small),
    (12,.small),
    (13,.small),
    (3,.small),
    (8,.small),
    (4,.small),
    (9,.small),
    (30,.lucas 2 [(2,2,.small),(3,2,.small),(23,1,.small),(29,1,.small),(44819,1,.small)]),
    (4,.small),
    (12,.small),
    (13,.small),
    (6,.small),
    (8,.small),
    (9,.small),
    (5,.small),
    (10,.small),
    (4,.small),
    (20,.small),
    (9,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2224 (n : ℕ) (hl : 2224 ≤ n) (hu : n < 2256) : represented n :=
  rows_spec 2224 data2224 (by decide +kernel) n hl hu

def data2256 : List (ℕ × Cert) :=
  [(15,.small),
    (11,.small),
    (4,.small),
    (2,.small),
    (30,.lucas 2 [(2,2,.small),(13,1,.small),(19,1,.small),(613,1,.small),(1777,1,.small)]),
    (8,.small),
    (13,.small),
    (13,.small),
    (2,.small),
    (3,.small),
    (12,.small),
    (10,.small),
    (3,.small),
    (4,.small),
    (40,.lucas 2 [(2,2,.small),(5,1,.small),(157,1,.small),(350163731,1,.lucas 7 [(2,1,.small),(5,1,.small),(7,1,.small),(19,1,.small),(23,1,.small),(11447,1,.small)])]),
    (2,.small),
    (19,.small),
    (3,.small),
    (1,.small),
    (10,.small),
    (23,.lucas 2 [(2,1,.small),(5463869,1,.small)]),
    (15,.small),
    (5,.small),
    (21,.small),
    (3,.small),
    (12,.small),
    (8,.small),
    (9,.small),
    (2,.small),
    (4,.small),
    (12,.small),
    (1,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2256 (n : ℕ) (hl : 2256 ≤ n) (hu : n < 2288) : represented n :=
  rows_spec 2256 data2256 (by decide +kernel) n hl hu

def data2288 : List (ℕ × Cert) :=
  [(15,.small),
    (8,.small),
    (8,.small),
    (2,.small),
    (3,.small),
    (4,.small),
    (16,.small),
    (21,.small),
    (2,.small),
    (15,.small),
    (8,.small),
    (1,.small),
    (6,.small),
    (3,.small),
    (4,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2288 (n : ℕ) (hl : 2288 ≤ n) (hu : n < 2303) : represented n :=
  rows_spec 2288 data2288 (by decide +kernel) n hl hu

def data2304 : List (ℕ × Cert) :=
  [(2,.small),
    (8,.small),
    (16,.small),
    (9,.small),
    (31,.lucas 19 [(2,1,.small),(5,2,.small),(13,2,.small),(254447,1,.small)]),
    (8,.small),
    (9,.small),
    (5,.small),
    (2,.small),
    (15,.small),
    (1,.small),
    (5,.small),
    (6,.small),
    (23,.lucas 2 [(2,2,.small),(2755243,1,.small)]),
    (4,.small),
    (1,.small),
    (6,.small),
    (24,.lucas 2 [(2,2,.small),(3,1,.small),(1618039,1,.small)]),
    (13,.small),
    (6,.small),
    (2,.small),
    (36,.lucas 11 [(2,3,.small),(3,1,.small),(5,1,.small),(7,1,.small),(83,1,.small),(109,1,.small),(9043,1,.small)]),
    (12,.small),
    (2,.small),
    (3,.small),
    (12,.small),
    (16,.small),
    (1,.small),
    (2,.small),
    (3,.small),
    (12,.small),
    (6,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2304 (n : ℕ) (hl : 2304 ≤ n) (hu : n < 2336) : represented n :=
  rows_spec 2304 data2304 (by decide +kernel) n hl hu

def data2336 : List (ℕ × Cert) :=
  [(2,.small),
    (8,.small),
    (12,.small),
    (14,.small),
    (3,.small),
    (16,.small),
    (4,.small),
    (6,.small),
    (34,.lucas 2 [(2,2,.small),(3,2,.small),(43,1,.small),(11099831,1,.lucas 7 [(2,1,.small),(5,1,.small),(7,1,.small),(257,1,.small),(617,1,.small)])]),
    (8,.small),
    (4,.small),
    (1,.small),
    (178,.lucas 7 [(2,1,.small),(313,1,.small),(45553,1,.small),(27768490751,1,.lucas 11 [(2,1,.small),(5,3,.small),(7,1,.small),(11,1,.small),(13,1,.small),(37,1,.small),(2999,1,.small)]),(44080039,1,.lucas 3 [(2,1,.small),(3,4,.small),(19,1,.small),(14321,1,.small)]),(348426703,1,.lucas 3 [(2,1,.small),(3,2,.small),(13,1,.small),(1489003,1,.small)]),(31502297876473426153,1,.lucas 5 [(2,3,.small),(3,1,.small),(31,1,.small),(20233,1,.small),(2092709841401,1,.lucas 6 [(2,3,.small),(5,2,.small),(1237,1,.small),(8458811,1,.small)])])]),
    (3,.small),
    (1,.small),
    (5,.small),
    (19,.small),
    (16,.small),
    (8,.small),
    (1,.small),
    (11,.small),
    (3,.small),
    (9,.small),
    (2,.small),
    (3,.small),
    (7,.small),
    (12,.small),
    (5,.small),
    (2,.small),
    (36,.lucas 2 [(2,2,.small),(5,1,.small),(11,1,.small),(312373591,1,.lucas 3 [(2,1,.small),(3,1,.small),(5,1,.small),(10412453,1,.lucas 2 [(2,2,.small),(269,1,.small),(9677,1,.small)])])]),
    (12,.small),
    (22,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2336 (n : ℕ) (hl : 2336 ≤ n) (hu : n < 2368) : represented n :=
  rows_spec 2336 data2336 (by decide +kernel) n hl hu

def data2368 : List (ℕ × Cert) :=
  [(7,.small),
    (12,.small),
    (12,.small),
    (1,.small),
    (30,.lucas 2 [(2,2,.small),(3,1,.small),(11,1,.small),(8155193,1,.small)]),
    (3,.small),
    (16,.small),
    (17,.small),
    (6,.small),
    (4,.small),
    (12,.small),
    (1,.small),
    (6,.small),
    (8,.small),
    (12,.small),
    (37,.lucas 5 [(2,1,.small),(68720853251,1,.lucas 6 [(2,1,.small),(5,3,.small),(7,1,.small),(103,1,.small),(381253,1,.small)])]),
    (3,.small),
    (15,.small),
    (4,.small),
    (2,.small),
    (6,.small),
    (7,.small),
    (4,.small),
    (1,.small),
    (7,.small),
    (8,.small),
    (1,.small),
    (6,.small),
    (2,.small),
    (19,.small),
    (8,.small),
    (2,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2368 (n : ℕ) (hl : 2368 ≤ n) (hu : n < 2400) : represented n :=
  rows_spec 2368 data2368 (by decide +kernel) n hl hu

def data2400 : List (ℕ × Cert) :=
  [(26,.lucas 2 [(2,2,.small),(13,1,.small),(53,1,.small),(25373,1,.small)]),
    (7,.small),
    (8,.small),
    (9,.small),
    (11,.small),
    (3,.small),
    (4,.small),
    (10,.small),
    (6,.small),
    (15,.small),
    (4,.small),
    (6,.small),
    (39,.lucas 7 [(2,1,.small),(7,1,.small),(99103,1,.small),(396239,1,.small)]),
    (12,.small),
    (9,.small),
    (10,.small),
    (6,.small),
    (3,.small),
    (4,.small),
    (1,.small),
    (10,.small),
    (31,.lucas 2 [(2,2,.small),(7,2,.small),(197,1,.small),(55691,1,.small)]),
    (4,.small),
    (18,.small),
    (15,.small),
    (4,.small),
    (8,.small),
    (18,.small),
    (14,.small),
    (4,.small),
    (1,.small),
    (22,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2400 (n : ℕ) (hl : 2400 ≤ n) (hu : n < 2432) : represented n :=
  rows_spec 2400 data2400 (by decide +kernel) n hl hu

def data2432 : List (ℕ × Cert) :=
  [(35,.lucas 2 [(2,1,.small),(5,1,.small),(107,1,.small),(32114591,1,.lucas 11 [(2,1,.small),(5,1,.small),(3211459,1,.small)])]),
    (8,.small),
    (24,.lucas 7 [(2,1,.small),(5,1,.small),(241,1,.small),(8167,1,.small)]),
    (5,.small),
    (2,.small),
    (4,.small),
    (8,.small),
    (13,.small),
    (6,.small),
    (15,.small),
    (12,.small),
    (34,.lucas 7 [(2,2,.small),(3,6,.small),(37,1,.small),(67,1,.small),(2377,1,.small)]),
    (3,.small),
    (4,.small),
    (1,.small),
    (21,.small),
    (18,.small),
    (12,.small),
    (9,.small),
    (2,.small),
    (10,.small),
    (11,.small),
    (4,.small),
    (5,.small),
    (14,.small),
    (15,.small),
    (29,.lucas 2 [(2,1,.small),(269911073,1,.lucas 3 [(2,5,.small),(23,1,.small),(366727,1,.small)])]),
    (2,.small),
    (3,.small),
    (7,.small),
    (28,.lucas 2 [(2,1,.small),(5,2,.small),(19,1,.small),(23,1,.small),(12421,1,.small)]),
    (6,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2432 (n : ℕ) (hl : 2432 ≤ n) (hu : n < 2464) : represented n :=
  rows_spec 2432 data2432 (by decide +kernel) n hl hu

def data2464 : List (ℕ × Cert) :=
  [(2,.small),
    (23,.lucas 7 [(2,1,.small),(5,1,.small),(157,1,.small),(7243,1,.small)]),
    (1,.small),
    (17,.small),
    (3,.small),
    (12,.small),
    (8,.small),
    (14,.small),
    (2,.small),
    (7,.small),
    (65,.lucas 2 [(2,2,.small),(1879351,1,.small),(4907743171369,1,.lucas 7 [(2,3,.small),(3,1,.small),(61,1,.small),(716453,1,.small),(4679,1,.small)])]),
    (10,.small),
    (2,.small),
    (12,.small),
    (13,.small),
    (2,.small),
    (18,.small),
    (4,.small),
    (17,.small),
    (5,.small),
    (14,.small),
    (12,.small),
    (16,.small),
    (2,.small),
    (6,.small),
    (11,.small),
    (1,.small),
    (5,.small),
    (2,.small),
    (15,.small),
    (4,.small),
    (6,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2464 (n : ℕ) (hl : 2464 ≤ n) (hu : n < 2496) : represented n :=
  rows_spec 2464 data2464 (by decide +kernel) n hl hu

def data2496 : List (ℕ × Cert) :=
  [(3,.small),
    (12,.small),
    (4,.small),
    (1,.small),
    (18,.small),
    (3,.small),
    (4,.small),
    (17,.small),
    (14,.small),
    (4,.small),
    (1,.small),
    (2,.small),
    (43,.lucas 3 [(2,4,.small),(113621,1,.small),(4838507,1,.small)]),
    (32,.lucas 2 [(2,1,.small),(3,1,.small),(1163,1,.small),(615941,1,.small)]),
    (9,.small),
    (13,.small),
    (7,.small),
    (8,.small),
    (13,.small),
    (10,.small),
    (15,.small),
    (8,.small),
    (5,.small),
    (30,.lucas 2 [(2,2,.small),(3,1,.small),(3463,1,.small),(25913,1,.small)]),
    (3,.small),
    (19,.small),
    (8,.small),
    (9,.small),
    (22,.small),
    (4,.small),
    (13,.small),
    (1,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2496 (n : ℕ) (hl : 2496 ≤ n) (hu : n < 2528) : represented n :=
  rows_spec 2496 data2496 (by decide +kernel) n hl hu

def data2528 : List (ℕ × Cert) :=
  [(3,.small),
    (3,.small),
    (1,.small),
    (6,.small),
    (2,.small),
    (8,.small),
    (12,.small),
    (6,.small),
    (19,.small),
    (12,.small),
    (8,.small),
    (2,.small),
    (6,.small),
    (12,.small),
    (4,.small),
    (57,.lucas 2 [(2,2,.small),(29,1,.small),(1242372311025407,1,.lucas 5 [(2,1,.small),(11,1,.small),(56471468682973,1,.lucas 2 [(2,2,.small),(3,1,.small),(7,1,.small),(47,1,.small),(179,1,.small),(79909591,1,.lucas 3 [(2,1,.small),(3,1,.small),(5,1,.small),(23,1,.small),(115811,1,.small)])])])]),
    (2,.small),
    (4,.small),
    (36,.lucas 13 [(2,3,.small),(3,3,.small),(5,1,.small),(11,1,.small),(89,1,.small),(64997,1,.small)]),
    (13,.small),
    (11,.small),
    (3,.small),
    (1,.small),
    (1,.small),
    (22,.small),
    (3,.small),
    (12,.small),
    (9,.small),
    (39,.lucas 7 [(2,1,.small),(5,1,.small),(4603,1,.small),(11943493,1,.lucas 2 [(2,2,.small),(3,1,.small),(11,1,.small),(90481,1,.small)])]),
    (11,.small),
    (17,.small),
    (1,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2528 (n : ℕ) (hl : 2528 ≤ n) (hu : n < 2560) : represented n :=
  rows_spec 2528 data2528 (by decide +kernel) n hl hu

def data2560 : List (ℕ × Cert) :=
  [(6,.small),
    (4,.small),
    (12,.small),
    (13,.small),
    (3,.small),
    (3,.small),
    (8,.small),
    (58,.lucas 2 [(2,1,.small),(7,1,.small),(311,1,.small),(16497889,1,.lucas 19 [(2,5,.small),(3,1,.small),(11,1,.small),(17,1,.small),(919,1,.small)]),(4012573,1,.small)]),
    (39,.lucas 3 [(2,4,.small),(31,1,.small),(1108385107,1,.lucas 2 [(2,1,.small),(3,1,.small),(184730851,1,.lucas 2 [(2,1,.small),(3,2,.small),(5,2,.small),(410513,1,.small)])])]),
    (8,.small),
    (5,.small),
    (1,.small),
    (11,.small),
    (12,.small),
    (13,.small),
    (1,.small),
    (2,.small),
    (4,.small),
    (12,.small),
    (2,.small),
    (3,.small),
    (19,.small),
    (8,.small),
    (13,.small),
    (10,.small),
    (8,.small),
    (24,.lucas 2 [(2,1,.small),(3,1,.small),(7,1,.small),(101,1,.small),(4729,1,.small)]),
    (13,.small),
    (3,.small),
    (12,.small),
    (12,.small),
    (22,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2560 (n : ℕ) (hl : 2560 ≤ n) (hu : n < 2592) : represented n :=
  rows_spec 2560 data2560 (by decide +kernel) n hl hu

def data2592 : List (ℕ × Cert) :=
  [(2,.small),
    (7,.small),
    (5,.small),
    (21,.small),
    (31,.lucas 5 [(2,1,.small),(7,2,.small),(907,1,.small),(24197,1,.small)]),
    (15,.small),
    (8,.small),
    (25,.lucas 3 [(2,3,.small),(4608557,1,.small)]),
    (3,.small),
    (16,.small),
    (1,.small),
    (5,.small),
    (7,.small),
    (4,.small),
    (12,.small),
    (13,.small),
    (6,.small),
    (11,.small),
    (1,.small),
    (1,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2592 (n : ℕ) (hl : 2592 ≤ n) (hu : n < 2612) : represented n :=
  rows_spec 2592 data2592 (by decide +kernel) n hl hu

def data2613 : List (ℕ × Cert) :=
  [(12,.small),
    (13,.small),
    (18,.small),
    (2,.small),
    (7,.small),
    (12,.small),
    (14,.small),
    (7,.small),
    (3,.small),
    (4,.small),
    (25,.lucas 2 [(2,2,.small),(47,1,.small),(196439,1,.small)]),
    (10,.small),
    (3,.small),
    (5,.small),
    (9,.small),
    (18,.small),
    (12,.small),
    (12,.small),
    (22,.small),
    (7,.small),
    (23,.lucas 2 [(2,1,.small),(5897981,1,.small)]),
    (12,.small),
    (1,.small),
    (3,.small),
    (15,.small),
    (5,.small),
    (30,.lucas 13 [(2,3,.small),(3,2,.small),(14960369,1,.lucas 3 [(2,4,.small),(935023,1,.small)])]),
    (10,.small),
    (12,.small),
    (12,.small),
    (38,.lucas 2 [(2,1,.small),(2621,1,.small),(52438249,1,.lucas 7 [(2,3,.small),(3,2,.small),(197,1,.small),(3697,1,.small)])]),
    (11,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2613 (n : ℕ) (hl : 2613 ≤ n) (hu : n < 2645) : represented n :=
  rows_spec 2613 data2613 (by decide +kernel) n hl hu

def data2645 : List (ℕ × Cert) :=
  [(4,.small),
    (1,.small),
    (2,.small),
    (11,.small),
    (3,.small),
    (4,.small),
    (34,.lucas 2 [(2,2,.small),(4295823709,1,.lucas 6 [(2,2,.small),(3,1,.small),(11,1,.small),(29,1,.small),(41,1,.small),(101,1,.small),(271,1,.small)])]),
    (18,.small),
    (4,.small),
    (8,.small),
    (1,.small),
    (23,.lucas 2 [(2,2,.small),(2964067,1,.small)]),
    (12,.small),
    (12,.small),
    (1,.small),
    (3,.small),
    (3,.small),
    (13,.small),
    (26,.lucas 5 [(2,1,.small),(3,1,.small),(11,1,.small),(1069501,1,.small)]),
    (22,.small),
    (7,.small),
    (5,.small),
    (1,.small),
    (23,.lucas 5 [(2,1,.small),(11,1,.small),(31,1,.small),(17431,1,.small)]),
    (15,.small),
    (12,.small),
    (5,.small),
    (2,.small),
    (7,.small),
    (1,.small),
    (10,.small),
    (2,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2645 (n : ℕ) (hl : 2645 ≤ n) (hu : n < 2677) : represented n :=
  rows_spec 2645 data2645 (by decide +kernel) n hl hu

def data2677 : List (ℕ × Cert) :=
  [(16,.small),
    (12,.small),
    (1,.small),
    (10,.small),
    (11,.small),
    (4,.small),
    (17,.small),
    (2,.small),
    (3,.small),
    (1,.small),
    (9,.small),
    (14,.small),
    (28,.lucas 3 [(2,1,.small),(3,2,.small),(2671,1,.small),(5657,1,.small)]),
    (9,.small),
    (1,.small),
    (10,.small),
    (4,.small),
    (4,.small),
    (1,.small),
    (2,.small),
    (12,.small),
    (12,.small),
    (9,.small),
    (6,.small),
    (36,.lucas 2 [(2,2,.small),(5,1,.small),(13,1,.small),(264319343,1,.lucas 5 [(2,1,.small),(7,1,.small),(37,1,.small),(139,1,.small),(3671,1,.small)])]),
    (12,.small),
    (13,.small),
    (2,.small),
    (3,.small),
    (12,.small),
    (10,.small),
    (38,.lucas 7 [(2,3,.small),(3,1,.small),(139,1,.small),(2273,1,.small),(36251,1,.small)])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2677 (n : ℕ) (hl : 2677 ≤ n) (hu : n < 2709) : represented n :=
  rows_spec 2677 data2677 (by decide +kernel) n hl hu

def data2709 : List (ℕ × Cert) :=
  [(3,.small),
    (1,.small),
    (34,.lucas 5 [(2,1,.small),(7,1,.small),(23,1,.small),(43,1,.small),(67,1,.small),(18523,1,.small)]),
    (7,.small),
    (7,.small),
    (12,.small),
    (10,.small),
    (11,.small),
    (16,.small),
    (13,.small),
    (1,.small),
    (3,.small),
    (15,.small),
    (13,.small),
    (6,.small),
    (7,.small),
    (8,.small),
    (5,.small),
    (1,.small),
    (6,.small),
    (15,.small),
    (4,.small),
    (6,.small),
    (11,.small),
    (4,.small),
    (13,.small),
    (5,.small),
    (7,.small),
    (20,.small),
    (9,.small),
    (21,.small),
    (23,.lucas 2 [(2,1,.small),(5,1,.small),(31,1,.small),(38971,1,.small)])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2709 (n : ℕ) (hl : 2709 ≤ n) (hu : n < 2741) : represented n :=
  rows_spec 2709 data2709 (by decide +kernel) n hl hu

def data2741 : List (ℕ × Cert) :=
  [(3,.small),
    (16,.small),
    (18,.small),
    (99,.lucas 5 [(2,1,.small),(7,1,.small),(23,1,.small),(526307,1,.small),(3740025409408243736993,1,.lucas 3 [(2,5,.small),(2051327,1,.small),(146023,1,.small),(390183061,1,.lucas 6 [(2,2,.small),(3,1,.small),(5,1,.small),(41,1,.small),(158611,1,.small)])])]),
    (4,.small),
    (8,.small),
    (9,.small),
    (26,.lucas 2 [(2,1,.small),(35407433,1,.lucas 3 [(2,3,.small),(4425929,1,.small)])]),
    (4,.small),
    (81,.lucas 2 [(2,1,.small),(719,1,.small),(5572673,1,.small),(301722156427259,1,.lucas 2 [(2,1,.small),(7,1,.small),(53,1,.small),(3881,1,.small),(104775479,1,.lucas 7 [(2,1,.small),(52387739,1,.lucas 6 [(2,1,.small),(13,1,.small),(457,1,.small),(4409,1,.small)])])])]),
    (21,.small),
    (2,.small),
    (4,.small),
    (9,.small),
    (5,.small),
    (3,.small),
    (12,.small),
    (28,.lucas 3 [(2,1,.small),(3,1,.small),(5,1,.small),(9072109,1,.small)]),
    (22,.small),
    (10,.small),
    (7,.small),
    (16,.small),
    (66,.lucas 2 [(2,2,.small),(3,1,.small),(11,1,.small),(558992244657892763,1,.lucas 2 [(2,1,.small),(163411,1,.small),(1710387442271,1,.lucas 7 [(2,1,.small),(5,1,.small),(13,1,.small),(89,1,.small),(5011,1,.small),(29501,1,.small)])])]),
    (19,.small),
    (3,.small),
    (4,.small),
    (17,.small),
    (6,.small),
    (3,.small),
    (1,.small),
    (22,.small),
    (7,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2741 (n : ℕ) (hl : 2741 ≤ n) (hu : n < 2773) : represented n :=
  rows_spec 2741 data2741 (by decide +kernel) n hl hu

def data2773 : List (ℕ × Cert) :=
  [(19,.small),
    (4,.small),
    (9,.small),
    (106,.lucas 38 [(2,3,.small),(3,2,.small),(7,1,.small),(11,1,.small),(14633773162807843018720961167,1,.lucas 5 [(2,1,.small),(3,1,.small),(7,1,.small),(67,1,.small),(277,1,.small),(347,1,.small),(54103203622599641551,1,.lucas 3 [(2,1,.small),(3,2,.small),(5,2,.small),(599981929,1,.lucas 11 [(2,3,.small),(3,1,.small),(7,1,.small),(13,1,.small),(29,1,.small),(9473,1,.small)]),(200388271,1,.lucas 15 [(2,1,.small),(3,1,.small),(5,1,.small),(71,1,.small),(94079,1,.small)])])])]),
    (12,.small),
    (4,.small),
    (1,.small),
    (10,.small),
    (3,.small),
    (32,.lucas 13 [(2,5,.small),(3,3,.small),(5,1,.small),(995081,1,.small)]),
    (9,.small),
    (10,.small),
    (12,.small),
    (48,.lucas 2 [(2,1,.small),(3,1,.small),(31,1,.small),(293,1,.small),(5164868077,1,.lucas 2 [(2,2,.small),(3,1,.small),(430405673,1,.lucas 3 [(2,3,.small),(53800709,1,.lucas 2 [(2,2,.small),(13,1,.small),(73,1,.small),(14173,1,.small)])])])]),
    (2,.small),
    (19,.small),
    (12,.small),
    (16,.small),
    (2,.small),
    (15,.small),
    (15,.small),
    (8,.small),
    (17,.small),
    (3,.small),
    (4,.small),
    (4,.small),
    (1,.small),
    (10,.small),
    (3,.small),
    (4,.small),
    (6,.small),
    (3,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2773 (n : ℕ) (hl : 2773 ≤ n) (hu : n < 2805) : represented n :=
  rows_spec 2773 data2773 (by decide +kernel) n hl hu

def data2805 : List (ℕ × Cert) :=
  [(15,.small),
    (1,.small),
    (9,.small),
    (3,.small),
    (8,.small),
    (12,.small),
    (6,.small),
    (2,.small),
    (15,.small),
    (8,.small),
    (1,.small),
    (23,.lucas 2 [(2,2,.small),(3072607,1,.small)]),
    (4,.small),
    (8,.small),
    (34,.lucas 3 [(2,4,.small),(1073984293,1,.lucas 2 [(2,2,.small),(3,3,.small),(2531,1,.small),(3929,1,.small)])]),
    (6,.small),
    (7,.small),
    (16,.small),
    (13,.small),
    (14,.small),
    (3,.small),
    (1,.small),
    (1,.small),
    (46,.lucas 3 [(2,4,.small),(7,1,.small),(83,1,.small),(7569787871,1,.lucas 14 [(2,1,.small),(5,1,.small),(2591,1,.small),(292157,1,.small)])]),
    (3,.small),
    (8,.small),
    (2,.small),
    (7,.small),
    (16,.small),
    (16,.small),
    (6,.small),
    (14,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2805 (n : ℕ) (hl : 2805 ≤ n) (hu : n < 2837) : represented n :=
  rows_spec 2805 data2805 (by decide +kernel) n hl hu

def data2837 : List (ℕ × Cert) :=
  [(8,.small),
    (13,.small),
    (13,.small),
    (26,.lucas 11 [(2,7,.small),(3,1,.small),(185077,1,.small)]),
    (8,.small),
    (32,.lucas 12 [(2,1,.small),(3,1,.small),(5,3,.small),(5731889,1,.small)]),
    (5,.small),
    (3,.small),
    (12,.small),
    (16,.small),
    (13,.small),
    (6,.small),
    (20,.small),
    (1,.small),
    (13,.small),
    (3,.small),
    (12,.small),
    (12,.small),
    (41,.lucas 3 [(2,7,.small),(13,1,.small),(53,1,.small),(61,1,.small),(408763,1,.small)]),
    (2,.small),
    (67,.lucas 2 [(2,2,.small),(359,1,.small),(17681,1,.small),(86131,1,.small),(67482157,1,.lucas 6 [(2,2,.small),(3,1,.small),(7,1,.small),(803359,1,.small)])]),
    (8,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2837 (n : ℕ) (hl : 2837 ≤ n) (hu : n < 2859) : represented n :=
  rows_spec 2837 data2837 (by decide +kernel) n hl hu

def data2860 : List (ℕ × Cert) :=
  [(6,.small),
    (3,.small),
    (13,.small),
    (13,.small),
    (2,.small),
    (7,.small),
    (4,.small),
    (9,.small),
    (3,.small),
    (7,.small),
    (8,.small),
    (1,.small),
    (2,.small),
    (3,.small),
    (8,.small),
    (26,.lucas 13 [(2,4,.small),(3,2,.small),(313,1,.small),(1579,1,.small)]),
    (6,.small),
    (4,.small),
    (5,.small),
    (142,.lucas 3 [(2,3,.small),(427279,1,.small),(3072983,1,.small),(530759395812754738679255811001,1,.lucas 13 [(2,3,.small),(3,2,.small),(5,3,.small),(11,2,.small),(89,1,.small),(112181,1,.small),(12261533,1,.lucas 2 [(2,2,.small),(103,1,.small),(29761,1,.small)]),(3981215867,1,.lucas 2 [(2,1,.small),(23,1,.small),(41,1,.small),(2110931,1,.small)])])]),
    (27,.lucas 7 [(2,1,.small),(69144479,1,.lucas 17 [(2,1,.small),(13,1,.small),(83,1,.small),(179,2,.small)])]),
    (11,.small),
    (20,.small),
    (106,.lucas 2 [(2,2,.small),(3,1,.small),(312230672801,1,.lucas 6 [(2,5,.small),(5,2,.small),(101,1,.small),(151,1,.small),(157,1,.small),(163,1,.small)]),(21653232017746753043,1,.lucas 2 [(2,1,.small),(31,1,.small),(1361,1,.small),(256609608894631,1,.lucas 3 [(2,1,.small),(3,3,.small),(5,1,.small),(37,1,.small),(283,1,.small),(90765539,1,.lucas 2 [(2,1,.small),(45382769,1,.lucas 3 [(2,4,.small),(2836423,1,.small)])])])])]),
    (14,.small),
    (8,.small),
    (4,.small),
    (1,.small),
    (111,.lucas 2 [(2,2,.small),(5,2,.small),(173,1,.small),(150066383194648197356372726501,1,.lucas 2 [(2,2,.small),(5,3,.small),(300132766389296394712745453,1,.lucas 2 [(2,2,.small),(19,1,.small),(601,1,.small),(956843,1,.small),(6867278539648739,1,.lucas 2 [(2,1,.small),(41,1,.small),(283,1,.small),(295926852523,1,.lucas 3 [(2,1,.small),(3,1,.small),(7,1,.small),(193,1,.small),(36507137,1,.lucas 3 [(2,9,.small),(113,1,.small),(631,1,.small)])])])])])]),
    (12,.small),
    (1,.small),
    (2,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2860 (n : ℕ) (hl : 2860 ≤ n) (hu : n < 2892) : represented n :=
  rows_spec 2860 data2860 (by decide +kernel) n hl hu

def data2892 : List (ℕ × Cert) :=
  [(10,.small),
    (7,.small),
    (12,.small),
    (6,.small),
    (2,.small),
    (8,.small),
    (16,.small),
    (2,.small),
    (10,.small),
    (4,.small),
    (29,.lucas 2 [(2,2,.small),(135249853,1,.lucas 2 [(2,2,.small),(3,1,.small),(29,1,.small),(53,1,.small),(7333,1,.small)])]),
    (33,.lucas 2 [(2,2,.small),(7,1,.small),(43,1,.small),(211,1,.small),(33829,1,.small)]),
    (15,.small),
    (20,.small),
    (21,.small),
    (1,.small),
    (6,.small),
    (12,.small),
    (1,.small),
    (5,.small),
    (3,.small),
    (15,.small),
    (4,.small),
    (6,.small),
    (31,.lucas 5 [(2,1,.small),(109,1,.small),(9869939,1,.small)]),
    (7,.small),
    (8,.small),
    (54,.lucas 17 [(2,3,.small),(3,1,.small),(13,1,.small),(67,1,.small),(113,1,.small),(397,1,.small),(19209737,1,.lucas 5 [(2,3,.small),(7,1,.small),(13,1,.small),(26387,1,.small)])]),
    (19,.small),
    (3,.small),
    (9,.small),
    (37,.lucas 2 [(2,2,.small),(53,1,.small),(61,1,.small),(10628141,1,.lucas 3 [(2,2,.small),(5,1,.small),(227,1,.small),(2341,1,.small)])])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2892 (n : ℕ) (hl : 2892 ≤ n) (hu : n < 2924) : represented n :=
  rows_spec 2892 data2892 (by decide +kernel) n hl hu

def data2924 : List (ℕ × Cert) :=
  [(2,.small),
    (7,.small),
    (13,.small),
    (10,.small),
    (3,.small),
    (19,.small),
    (16,.small),
    (21,.small),
    (19,.small),
    (3,.small),
    (4,.small),
    (25,.lucas 3 [(2,4,.small),(19,1,.small),(124309,1,.small)]),
    (2,.small),
    (19,.small),
    (4,.small),
    (10,.small),
    (150,.lucas 6 [(2,2,.small),(3,3,.small),(29,1,.small),(31,1,.small),(89,1,.small),(165167994575046843218581284130086642761,1,.lucas 3 [(2,3,.small),(5,1,.small),(7,1,.small),(11,1,.small),(3835331,1,.small),(256868789,1,.lucas 2 [(2,2,.small),(11,1,.small),(419,1,.small),(13933,1,.small)]),(54432839532114831383,1,.lucas 5 [(2,1,.small),(7,1,.small),(29,1,.small),(599,1,.small),(2439457,1,.small),(91751879,1,.lucas 7 [(2,1,.small),(31,1,.small),(439,1,.small),(3371,1,.small)])])])]),
    (19,.small),
    (8,.small),
    (49,.lucas 3 [(2,3,.small),(7,1,.small),(251,1,.small),(40050509221,1,.lucas 2 [(2,2,.small),(3,2,.small),(5,1,.small),(29671,1,.small),(7499,1,.small)])]),
    (7,.small),
    (15,.small),
    (1,.small),
    (10,.small),
    (15,.small),
    (3,.small),
    (1,.small),
    (34,.lucas 5 [(2,1,.small),(8592062543,1,.lucas 5 [(2,1,.small),(7,1,.small),(19,1,.small),(557,1,.small),(57991,1,.small)])]),
    (43,.lucas 2 [(2,1,.small),(11,1,.small),(13,1,.small),(30755584807,1,.lucas 5 [(2,1,.small),(3,1,.small),(307,1,.small),(16696843,1,.lucas 2 [(2,1,.small),(3,1,.small),(37,1,.small),(75211,1,.small)])])]),
    (20,.small),
    (16,.small),
    (18,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2924 (n : ℕ) (hl : 2924 ≤ n) (hu : n < 2956) : represented n :=
  rows_spec 2924 data2924 (by decide +kernel) n hl hu

def data2956 : List (ℕ × Cert) :=
  [(7,.small),
    (12,.small),
    (4,.small),
    (5,.small),
    (15,.small),
    (4,.small),
    (1,.small),
    (18,.small),
    (7,.small),
    (12,.small),
    (16,.small),
    (13,.small),
    (14,.small),
    (16,.small),
    (24,.lucas 2 [(2,1,.small),(3,1,.small),(7,1,.small),(211,1,.small),(2383,1,.small)]),
    (13,.small),
    (3,.small),
    (7,.small),
    (5,.small),
    (29,.lucas 2 [(2,1,.small),(71,2,.small),(53681,1,.small)]),
    (2,.small),
    (7,.small),
    (4,.small),
    (1,.small),
    (11,.small),
    (12,.small),
    (20,.small),
    (5,.small),
    (15,.small),
    (15,.small),
    (5,.small),
    (2,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2956 (n : ℕ) (hl : 2956 ≤ n) (hu : n < 2988) : represented n :=
  rows_spec 2956 data2956 (by decide +kernel) n hl hu

def data2988 : List (ℕ × Cert) :=
  [(7,.small),
    (11,.small),
    (8,.small),
    (1,.small),
    (2,.small),
    (8,.small),
    (21,.small),
    (1,.small),
    (2,.small),
    (48,.lucas 6 [(2,1,.small),(3,1,.small),(5,1,.small),(29,1,.small),(173,1,.small),(1870141393,1,.lucas 5 [(2,4,.small),(3,3,.small),(7,1,.small),(83,1,.small),(7451,1,.small)])]),
    (8,.small),
    (2,.small),
    (7,.small),
    (12,.small),
    (17,.small),
    (9,.small),
    (2,.small),
    (23,.lucas 3 [(2,2,.small),(5,1,.small),(641813,1,.small)]),
    (1,.small),
    (10,.small),
    (11,.small),
    (12,.small),
    (1,.small),
    (2,.small),
    (7,.small),
    (11,.small),
    (20,.small),
    (6,.small),
    (6,.small),
    (4,.small),
    (8,.small),
    (1,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block2988 (n : ℕ) (hl : 2988 ≤ n) (hu : n < 3020) : represented n :=
  rows_spec 2988 data2988 (by decide +kernel) n hl hu

def data3020 : List (ℕ × Cert) :=
  [(3,.small),
    (16,.small),
    (20,.small),
    (18,.small),
    (19,.small),
    (19,.small),
    (12,.small),
    (9,.small),
    (6,.small),
    (3,.small),
    (8,.small),
    (6,.small),
    (10,.small),
    (7,.small),
    (5,.small),
    (5,.small),
    (15,.small),
    (20,.small),
    (4,.small),
    (21,.small),
    (7,.small),
    (11,.small),
    (4,.small),
    (13,.small),
    (27,.lucas 2 [(2,2,.small),(5,1,.small),(7,1,.small),(991217,1,.small)]),
    (3,.small),
    (5,.small),
    (38,.lucas 11 [(2,5,.small),(3,3,.small),(29,1,.small),(10970723,1,.lucas 2 [(2,1,.small),(7,1,.small),(37,1,.small),(21179,1,.small)])]),
    (66,.lucas 2 [(2,2,.small),(3,1,.small),(7,1,.small),(13,1,.small),(11621,1,.small),(5814516058213,1,.lucas 2 [(2,2,.small),(3,1,.small),(484543004851,1,.lucas 3 [(2,1,.small),(3,2,.small),(5,2,.small),(4733,1,.small),(227501,1,.small)])])]),
    (8,.small),
    (20,.small),
    (21,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3020 (n : ℕ) (hl : 3020 ≤ n) (hu : n < 3052) : represented n :=
  rows_spec 3020 data3020 (by decide +kernel) n hl hu

def data3052 : List (ℕ × Cert) :=
  [(11,.small),
    (4,.small),
    (8,.small),
    (5,.small),
    (6,.small),
    (3,.small),
    (8,.small),
    (9,.small),
    (3,.small),
    (4,.small),
    (17,.small),
    (6,.small),
    (11,.small),
    (16,.small),
    (8,.small),
    (29,.lucas 3 [(2,4,.small),(5113,1,.small),(6619,1,.small)]),
    (11,.small),
    (12,.small),
    (5,.small),
    (2,.small),
    (7,.small),
    (11,.small),
    (65,.lucas 3 [(2,5,.small),(13,1,.small),(463,1,.small),(191547018542447,1,.lucas 5 [(2,1,.small),(7,1,.small),(13681929895889,1,.lucas 3 [(2,4,.small),(89,1,.small),(9608096837,1,.lucas 2 [(2,2,.small),(13,2,.small),(29,1,.small),(173,1,.small),(2833,1,.small)])])])]),
    (1,.small),
    (2,.small),
    (8,.small),
    (12,.small),
    (1,.small),
    (23,.lucas 3 [(2,3,.small),(5,1,.small),(29,1,.small),(11261,1,.small)]),
    (3,.small),
    (13,.small),
    (14,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3052 (n : ℕ) (hl : 3052 ≤ n) (hu : n < 3084) : represented n :=
  rows_spec 3052 data3052 (by decide +kernel) n hl hu

def data3084 : List (ℕ × Cert) :=
  [(3,.small),
    (12,.small),
    (4,.small),
    (21,.small),
    (7,.small),
    (3,.small),
    (1,.small),
    (5,.small),
    (3,.small),
    (12,.small),
    (12,.small),
    (9,.small),
    (2,.small),
    (4,.small),
    (8,.small),
    (10,.small),
    (35,.lucas 2 [(2,2,.small),(53,1,.small),(162096401,1,.lucas 3 [(2,4,.small),(5,2,.small),(405241,1,.small)])]),
    (4,.small),
    (1,.small),
    (13,.small),
    (10,.small),
    (3,.small),
    (5,.small),
    (29,.lucas 2 [(2,2,.small),(383,1,.small),(353531,1,.small)]),
    (3,.small),
    (23,.lucas 3 [(2,3,.small),(29,1,.small),(83,1,.small),(683,1,.small)]),
    (4,.small),
    (2,.small),
    (7,.small),
    (11,.small),
    (8,.small),
    (50,.lucas 6 [(2,2,.small),(3,2,.small),(83,1,.small),(181,1,.small),(2081807731,1,.lucas 2 [(2,1,.small),(3,5,.small),(5,1,.small),(856711,1,.small)])])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3084 (n : ℕ) (hl : 3084 ≤ n) (hu : n < 3116) : represented n :=
  rows_spec 3084 data3084 (by decide +kernel) n hl hu

def data3116 : List (ℕ × Cert) :=
  [(2,.small),
    (7,.small),
    (37,.lucas 2 [(2,2,.small),(109,1,.small),(315237847,1,.lucas 7 [(2,1,.small),(3,1,.small),(7,1,.small),(11,1,.small),(682333,1,.small)])]),
    (9,.small),
    (15,.small),
    (4,.small),
    (28,.lucas 2 [(2,2,.small),(5,1,.small),(19,1,.small),(719009,1,.small)]),
    (25,.lucas 5 [(2,1,.small),(19177391,1,.lucas 7 [(2,1,.small),(5,1,.small),(1917739,1,.small)])]),
    (7,.small),
    (4,.small),
    (1,.small),
    (13,.small),
    (6,.small),
    (19,.small),
    (1,.small),
    (21,.small),
    (38,.lucas 2 [(2,2,.small),(68720673727,1,.lucas 3 [(2,1,.small),(3,3,.small),(1272605069,1,.lucas 2 [(2,2,.small),(7,2,.small),(41,1,.small),(158363,1,.small)])])]),
    (7,.small),
    (4,.small),
    (6,.small),
    (31,.lucas 3 [(2,4,.small),(19,1,.small),(7079953,1,.small)]),
    (4,.small),
    (9,.small),
    (1,.small),
    (26,.lucas 3 [(2,1,.small),(3,1,.small),(29,1,.small),(413557,1,.small)]),
    (7,.small),
    (1,.small),
    (14,.small),
    (2,.small),
    (16,.small),
    (5,.small),
    (9,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3116 (n : ℕ) (hl : 3116 ≤ n) (hu : n < 3148) : represented n :=
  rows_spec 3116 data3116 (by decide +kernel) n hl hu

def data3148 : List (ℕ × Cert) :=
  [(18,.small),
    (12,.small),
    (12,.small),
    (2,.small),
    (15,.small),
    (3,.small),
    (1,.small),
    (10,.small),
    (15,.small),
    (7,.small),
    (9,.small),
    (13,.small),
    (18,.small),
    (4,.small),
    (4,.small),
    (26,.lucas 5 [(2,5,.small),(3,3,.small),(11,2,.small),(13,1,.small),(53,1,.small)]),
    (3,.small),
    (7,.small),
    (12,.small),
    (18,.small),
    (18,.small),
    (16,.small),
    (4,.small),
    (46,.lucas 3 [(2,1,.small),(3,2,.small),(7,1,.small),(558482135413,1,.lucas 5 [(2,2,.small),(3,1,.small),(46540177951,1,.lucas 3 [(2,1,.small),(3,1,.small),(5,2,.small),(7,3,.small),(19,1,.small),(47609,1,.small)])])]),
    (18,.small),
    (4,.small),
    (12,.small),
    (30,.lucas 2 [(2,2,.small),(11,1,.small),(173,1,.small),(141709,1,.small)]),
    (11,.small),
    (8,.small),
    (16,.small),
    (5,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3148 (n : ℕ) (hl : 3148 ≤ n) (hu : n < 3180) : represented n :=
  rows_spec 3148 data3148 (by decide +kernel) n hl hu

def data3180 : List (ℕ × Cert) :=
  [(3,.small),
    (7,.small),
    (4,.small),
    (18,.small),
    (19,.small),
    (11,.small),
    (8,.small),
    (22,.small),
    (14,.small),
    (3,.small),
    (5,.small),
    (26,.lucas 2 [(2,1,.small),(3,1,.small),(11,1,.small),(1092713,1,.small)]),
    (19,.small),
    (16,.small),
    (12,.small),
    (38,.lucas 5 [(2,1,.small),(71,1,.small),(1935795013,1,.lucas 6 [(2,2,.small),(3,1,.small),(19,1,.small),(2207,1,.small),(3847,1,.small)])]),
    (6,.small),
    (11,.small),
    (9,.small),
    (1,.small),
    (10,.small),
    (12,.small),
    (13,.small),
    (5,.small),
    (2,.small),
    (4,.small),
    (28,.lucas 5 [(2,1,.small),(109,1,.small),(1254527,1,.small)]),
    (21,.small),
    (11,.small),
    (3,.small),
    (12,.small),
    (5,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3180 (n : ℕ) (hl : 3180 ≤ n) (hu : n < 3212) : represented n :=
  rows_spec 3180 data3180 (by decide +kernel) n hl hu

def data3212 : List (ℕ × Cert) :=
  [(18,.small),
    (3,.small),
    (13,.small),
    (21,.small),
    (19,.small),
    (8,.small),
    (12,.small),
    (9,.small),
    (11,.small),
    (4,.small),
    (21,.small),
    (5,.small),
    (3,.small),
    (4,.small),
    (4,.small),
    (22,.small),
    (7,.small),
    (16,.small),
    (16,.small),
    (1,.small),
    (10,.small),
    (12,.small),
    (8,.small),
    (1,.small),
    (3,.small),
    (4,.small),
    (4,.small),
    (2,.small),
    (6,.small),
    (8,.small),
    (9,.small),
    (13,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3212 (n : ℕ) (hl : 3212 ≤ n) (hu : n < 3244) : represented n :=
  rows_spec 3212 data3212 (by decide +kernel) n hl hu

def data3244 : List (ℕ × Cert) :=
  [(7,.small),
    (8,.small),
    (12,.small),
    (13,.small),
    (6,.small),
    (36,.lucas 3 [(2,1,.small),(3,4,.small),(7,3,.small),(1236811,1,.small)]),
    (8,.small),
    (2,.small),
    (22,.small),
    (7,.small),
    (12,.small),
    (6,.small),
    (14,.small),
    (4,.small),
    (13,.small),
    (13,.small),
    (6,.small),
    (4,.small),
    (12,.small),
    (17,.small),
    (10,.small),
    (7,.small),
    (41,.lucas 2 [(2,2,.small),(2083,1,.small),(263925643,1,.lucas 3 [(2,1,.small),(3,1,.small),(43987607,1,.lucas 5 [(2,1,.small),(13,1,.small),(29,1,.small),(227,1,.small),(257,1,.small)])])]),
    (10,.small),
    (6,.small),
    (11,.small),
    (4,.small),
    (22,.small),
    (39,.lucas 3 [(2,4,.small),(7,1,.small),(13,1,.small),(4159,1,.small),(90787,1,.small)]),
    (20,.small),
    (1,.small),
    (6,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3244 (n : ℕ) (hl : 3244 ≤ n) (hu : n < 3276) : represented n :=
  rows_spec 3244 data3244 (by decide +kernel) n hl hu

def data3276 : List (ℕ × Cert) :=
  [(3,.small),
    (23,.lucas 2 [(2,2,.small),(43,1,.small),(79561,1,.small)]),
    (12,.small),
    (2,.small),
    (7,.small),
    (15,.small),
    (1,.small),
    (29,.lucas 2 [(2,2,.small),(135541699,1,.lucas 2 [(2,1,.small),(3,1,.small),(71,1,.small),(318173,1,.small)])]),
    (27,.lucas 2 [(2,2,.small),(5,1,.small),(6976169,1,.small)]),
    (7,.small),
    (13,.small),
    (9,.small),
    (15,.small),
    (12,.small),
    (12,.small),
    (1,.small),
    (2,.small),
    (11,.small),
    (1,.small),
    (37,.lucas 5 [(2,1,.small),(7,1,.small),(9817447313,1,.lucas 3 [(2,4,.small),(613590457,1,.lucas 5 [(2,3,.small),(3,1,.small),(277,1,.small),(92297,1,.small)])])]),
    (15,.small),
    (15,.small),
    (13,.small),
    (2,.small),
    (10,.small),
    (24,.lucas 2 [(2,1,.small),(23,1,.small),(83,1,.small),(5801,1,.small)]),
    (4,.small),
    (9,.small),
    (2,.small),
    (52,.lucas 5 [(2,1,.small),(173,1,.small),(7331,1,.small),(1775499101,1,.lucas 2 [(2,2,.small),(5,2,.small),(1103,1,.small),(16097,1,.small)])]),
    (8,.small),
    (2,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3276 (n : ℕ) (hl : 3276 ≤ n) (hu : n < 3308) : represented n :=
  rows_spec 3276 data3276 (by decide +kernel) n hl hu

def data3308 : List (ℕ × Cert) :=
  [(6,.small),
    (4,.small),
    (5,.small),
    (21,.small),
    (67,.lucas 2 [(2,1,.small),(73786976294840839781,1,.lucas 3 [(2,2,.small),(5,1,.small),(37,1,.small),(149,1,.small),(669208927034653,1,.lucas 6 [(2,2,.small),(3,1,.small),(19,1,.small),(59,1,.small),(79,1,.small),(83,1,.small),(7586993,1,.small)])])]),
    (28,.lucas 3 [(2,1,.small),(3,1,.small),(5,1,.small),(23,1,.small),(103,1,.small),(3853,1,.small)]),
    (9,.small),
    (6,.small),
    (22,.small),
    (15,.small),
    (12,.small),
    (14,.small),
    (15,.small),
    (4,.small),
    (8,.small),
    (6,.small),
    (7,.small),
    (16,.small),
    (8,.small),
    (9,.small),
    (6,.small),
    (12,.small),
    (1,.small),
    (5,.small),
    (22,.small),
    (15,.small),
    (32,.lucas 2 [(2,2,.small),(3,1,.small),(89,1,.small),(4026611,1,.small)]),
    (98,.lucas 6 [(2,1,.small),(3,1,.small),(269,2,.small),(27299,1,.small),(86943947,1,.lucas 2 [(2,1,.small),(127,1,.small),(342299,1,.small)]),(307537212877,1,.lucas 2 [(2,2,.small),(3,1,.small),(25628101073,1,.lucas 3 [(2,4,.small),(7,1,.small),(23,1,.small),(9948797,1,.small)])])]),
    (19,.small),
    (23,.lucas 2 [(2,1,.small),(6940781,1,.small)]),
    (5,.small),
    (1,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3308 (n : ℕ) (hl : 3308 ≤ n) (hu : n < 3340) : represented n :=
  rows_spec 3308 data3308 (by decide +kernel) n hl hu

def data3340 : List (ℕ × Cert) :=
  [(47,.lucas 2 [(2,1,.small),(31,1,.small),(71,1,.small),(31971261649,1,.lucas 7 [(2,4,.small),(3,1,.small),(283,1,.small),(2353597,1,.small)])]),
    (40,.lucas 5 [(2,1,.small),(549758538863,1,.lucas 5 [(2,1,.small),(13,1,.small),(21144559187,1,.lucas 2 [(2,1,.small),(47,1,.small),(163,1,.small),(1380013,1,.small)])])]),
    (32,.lucas 3 [(2,3,.small),(5,3,.small),(4300447,1,.small)]),
    (5,.small),
    (14,.small),
    (16,.small),
    (1,.small),
    (9,.small),
    (3,.small),
    (7,.small),
    (12,.small),
    (1,.small),
    (38,.lucas 2 [(2,1,.small),(3,1,.small),(73,1,.small),(627587671,1,.lucas 3 [(2,1,.small),(3,1,.small),(5,1,.small),(19,2,.small),(167,1,.small),(347,1,.small)])]),
    (3,.small),
    (16,.small),
    (10,.small),
    (2,.small),
    (3,.small),
    (4,.small),
    (5,.small),
    (6,.small),
    (4,.small),
    (8,.small),
    (6,.small),
    (11,.small),
    (3,.small),
    (12,.small),
    (10,.small),
    (3,.small),
    (8,.small),
    (4,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3340 (n : ℕ) (hl : 3340 ≤ n) (hu : n < 3371) : represented n :=
  rows_spec 3340 data3340 (by decide +kernel) n hl hu

def data3372 : List (ℕ × Cert) :=
  [(39,.lucas 7 [(2,1,.small),(59,1,.small),(419,1,.small),(11119319,1,.lucas 7 [(2,1,.small),(7,1,.small),(503,1,.small),(1579,1,.small)])]),
    (7,.small),
    (4,.small),
    (9,.small),
    (7,.small),
    (15,.small),
    (4,.small),
    (1,.small),
    (15,.small),
    (12,.small),
    (8,.small),
    (9,.small),
    (2,.small),
    (7,.small),
    (5,.small),
    (18,.small),
    (7,.small),
    (4,.small),
    (4,.small),
    (6,.small),
    (22,.small),
    (4,.small),
    (12,.small),
    (10,.small),
    (3,.small),
    (12,.small),
    (4,.small),
    (10,.small),
    (19,.small),
    (8,.small),
    (1,.small),
    (38,.lucas 3 [(2,1,.small),(3,1,.small),(139,1,.small),(329596607,1,.lucas 5 [(2,1,.small),(73,1,.small),(2257511,1,.small)])])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3372 (n : ℕ) (hl : 3372 ≤ n) (hu : n < 3404) : represented n :=
  rows_spec 3372 data3372 (by decide +kernel) n hl hu

def data3404 : List (ℕ × Cert) :=
  [(30,.lucas 37 [(2,3,.small),(3,2,.small),(7,1,.small),(13,2,.small),(19,1,.small),(23,1,.small),(29,1,.small)]),
    (15,.small),
    (13,.small),
    (10,.small),
    (7,.small),
    (7,.small),
    (16,.small),
    (21,.small),
    (11,.small),
    (4,.small),
    (1,.small),
    (18,.small),
    (3,.small),
    (3,.small),
    (12,.small),
    (2,.small),
    (3,.small),
    (7,.small),
    (8,.small),
    (9,.small),
    (19,.small),
    (3,.small),
    (1,.small),
    (10,.small),
    (3,.small),
    (8,.small),
    (1,.small),
    (2,.small),
    (2,.small),
    (4,.small),
    (4,.small),
    (25,.lucas 2 [(2,1,.small),(31,1,.small),(635003,1,.small)])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3404 (n : ℕ) (hl : 3404 ≤ n) (hu : n < 3436) : represented n :=
  rows_spec 3404 data3404 (by decide +kernel) n hl hu

def data3436 : List (ℕ × Cert) :=
  [(7,.small),
    (4,.small),
    (9,.small),
    (2,.small),
    (10,.small),
    (7,.small),
    (4,.small),
    (14,.small),
    (75,.lucas 2 [(2,2,.small),(73,1,.small),(14753,1,.small),(8769735215906207,1,.lucas 5 [(2,1,.small),(881,1,.small),(64937,1,.small),(76645799,1,.lucas 17 [(2,1,.small),(23,1,.small),(1666213,1,.small)])])]),
    (8,.small),
    (4,.small),
    (18,.small),
    (11,.small),
    (11,.small),
    (8,.small),
    (1,.small),
    (2,.small),
    (3,.small),
    (5,.small),
    (21,.small),
    (6,.small),
    (12,.small),
    (24,.lucas 3 [(2,1,.small),(3,1,.small),(5,1,.small),(17,1,.small),(173,1,.small),(257,1,.small)]),
    (50,.lucas 15 [(2,3,.small),(11,1,.small),(31,1,.small),(412719909331,1,.lucas 2 [(2,1,.small),(3,1,.small),(5,1,.small),(13757330311,1,.lucas 6 [(2,1,.small),(3,1,.small),(5,1,.small),(53,2,.small),(59,1,.small),(2767,1,.small)])])]),
    (10,.small),
    (11,.small),
    (9,.small),
    (13,.small),
    (10,.small),
    (8,.small),
    (17,.small),
    (9,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3436 (n : ℕ) (hl : 3436 ≤ n) (hu : n < 3468) : represented n :=
  rows_spec 3436 data3436 (by decide +kernel) n hl hu

def data3468 : List (ℕ × Cert) :=
  [(6,.small),
    (32,.lucas 2 [(2,1,.small),(3,1,.small),(79,1,.small),(9073577,1,.small)]),
    (5,.small),
    (222,.lucas 89 [(2,3,.small),(3,3,.small),(2719669,1,.small),(4511333,1,.small),(34725083,1,.lucas 2 [(2,1,.small),(7,1,.small),(79,1,.small),(31397,1,.small)]),(73238772606605653053557559749885818735425713,1,.lucas 3 [(2,4,.small),(157,1,.small),(360497,1,.small),(423470071,1,.lucas 3 [(2,1,.small),(3,2,.small),(5,1,.small),(127,1,.small),(37049,1,.small)]),(190984026680567167489142273,1,.lucas 3 [(2,9,.small),(11,1,.small),(13,1,.small),(139,1,.small),(18766195960682333803,1,.lucas 3 [(2,1,.small),(3,1,.small),(534631,1,.small),(5850201965057,1,.lucas 3 [(2,9,.small),(53,1,.small),(215588221,1,.lucas 14 [(2,2,.small),(3,1,.small),(5,1,.small),(17,2,.small),(12433,1,.small)])])])])])]),
    (22,.small),
    (8,.small),
    (9,.small),
    (10,.small),
    (11,.small),
    (12,.small),
    (8,.small),
    (33,.lucas 2 [(2,2,.small),(149,1,.small),(14422607,1,.lucas 5 [(2,1,.small),(11,1,.small),(281,1,.small),(2333,1,.small)])]),
    (3,.small),
    (7,.small),
    (4,.small),
    (33,.lucas 7 [(2,1,.small),(7,1,.small),(23,1,.small),(43,1,.small),(620821,1,.small)]),
    (35,.lucas 2 [(2,2,.small),(43,1,.small),(1021,1,.small),(195691,1,.small)]),
    (4,.small),
    (8,.small),
    (2,.small),
    (15,.small),
    (12,.small),
    (8,.small),
    (21,.small),
    (7,.small),
    (8,.small),
    (5,.small),
    (1,.small),
    (2,.small),
    (8,.small),
    (16,.small),
    (14,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3468 (n : ℕ) (hl : 3468 ≤ n) (hu : n < 3500) : represented n :=
  rows_spec 3468 data3468 (by decide +kernel) n hl hu

def data3500 : List (ℕ × Cert) :=
  [(3,.small),
    (7,.small),
    (1,.small),
    (17,.small),
    (7,.small),
    (19,.small),
    (4,.small),
    (70,.lucas 2 [(2,1,.small),(3,1,.small),(409,1,.small),(1715369,1,.small),(280457837351,1,.lucas 17 [(2,1,.small),(5,2,.small),(37,1,.small),(1171,1,.small),(129461,1,.small)])]),
    (38,.lucas 7 [(2,3,.small),(3,3,.small),(1272610783,1,.lucas 6 [(2,1,.small),(3,2,.small),(37,1,.small),(1910827,1,.small)])]),
    (11,.small),
    (1,.small),
    (22,.lucas 11 [(2,4,.small),(3,2,.small),(7,1,.small),(101,2,.small)]),
    (11,.small),
    (4,.small),
    (13,.small),
    (9,.small),
    (55,.lucas 7 [(2,1,.small),(7,1,.small),(2573485501782497,1,.lucas 3 [(2,5,.small),(7,1,.small),(67,1,.small),(2677,1,.small),(64054631,1,.lucas 7 [(2,1,.small),(5,1,.small),(6405463,1,.small)])])]),
    (12,.small),
    (5,.small),
    (2,.small),
    (10,.small),
    (12,.small),
    (16,.small),
    (17,.small),
    (23,.lucas 2 [(2,1,.small),(83,1,.small),(149,1,.small),(587,1,.small)]),
    (12,.small),
    (4,.small),
    (10,.small),
    (7,.small),
    (4,.small),
    (4,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3500 (n : ℕ) (hl : 3500 ≤ n) (hu : n < 3531) : represented n :=
  rows_spec 3500 data3500 (by decide +kernel) n hl hu

def data3532 : List (ℕ × Cert) :=
  [(31,.lucas 2 [(2,1,.small),(263,1,.small),(4094323,1,.small)]),
    (11,.small),
    (1,.small),
    (30,.lucas 3 [(2,3,.small),(134985761,1,.lucas 3 [(2,5,.small),(5,1,.small),(7,1,.small),(13,1,.small),(73,1,.small),(127,1,.small)])]),
    (6,.small),
    (3,.small),
    (12,.small),
    (69,.lucas 3 [(2,3,.small),(17,2,.small),(29,1,.small),(71,1,.small),(182969,1,.small),(677716423,1,.lucas 3 [(2,1,.small),(3,1,.small),(2141,1,.small),(52757,1,.small)])]),
    (10,.small),
    (12,.small),
    (8,.small),
    (13,.small),
    (10,.small),
    (3,.small),
    (16,.small),
    (1,.small),
    (15,.small),
    (8,.small),
    (5,.small),
    (45,.lucas 2 [(2,1,.small),(7,1,.small),(2513169874043,1,.lucas 2 [(2,1,.small),(10267,1,.small),(122390663,1,.lucas 5 [(2,1,.small),(59,1,.small),(127,1,.small),(8167,1,.small)])])]),
    (3,.small),
    (8,.small),
    (12,.small),
    (1,.small),
    (31,.lucas 5 [(2,1,.small),(13,1,.small),(19,1,.small),(4359713,1,.small)]),
    (3,.small),
    (8,.small),
    (2,.small),
    (11,.small),
    (3,.small),
    (12,.small),
    (29,.lucas 5 [(2,3,.small),(11,1,.small),(1091,1,.small),(5657,1,.small)])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3532 (n : ℕ) (hl : 3532 ≤ n) (hu : n < 3564) : represented n :=
  rows_spec 3532 data3532 (by decide +kernel) n hl hu

def data3564 : List (ℕ × Cert) :=
  [(7,.small),
    (4,.small),
    (24,.lucas 2 [(2,2,.small),(3,1,.small),(7,1,.small),(29,1,.small),(9463,1,.small)]),
    (1,.small),
    (14,.small),
    (35,.lucas 3 [(2,3,.small),(31,1,.small),(647,1,.small),(214177,1,.small)]),
    (20,.small),
    (13,.small),
    (11,.small),
    (12,.small),
    (1,.small),
    (21,.small),
    (6,.small),
    (8,.small),
    (8,.small),
    (21,.small),
    (59,.lucas 3 [(2,5,.small),(31,1,.small),(581109629344379,1,.lucas 2 [(2,1,.small),(101,1,.small),(157,1,.small),(2011,1,.small),(2579,1,.small),(3533,1,.small)])]),
    (3,.small),
    (12,.small),
    (113,.lucas 3 [(2,3,.small),(11,1,.small),(2851,1,.small),(41391352783192720485080963077,1,.lucas 2 [(2,2,.small),(3,1,.small),(811,1,.small),(4253118863871015257406593,1,.lucas 3 [(2,7,.small),(29,1,.small),(3691,1,.small),(310424154971480551,1,.lucas 14 [(2,1,.small),(3,5,.small),(5,2,.small),(7,1,.small),(11,1,.small),(13,1,.small),(409,1,.small),(62405353,1,.lucas 5 [(2,3,.small),(3,2,.small),(431,1,.small),(2011,1,.small)])])])])]),
    (15,.small),
    (8,.small),
    (1,.small),
    (9,.small),
    (7,.small),
    (16,.small),
    (4,.small),
    (2,.small),
    (7,.small),
    (3,.small),
    (1,.small),
    (125,.lucas 3 [(2,3,.small),(17,1,.small),(29,1,.small),(593473,1,.small),(13503533,1,.lucas 2 [(2,2,.small),(7,1,.small),(419,1,.small),(1151,1,.small)]),(1345749341800415189821,1,.lucas 2 [(2,2,.small),(3,1,.small),(5,1,.small),(7,1,.small),(13,1,.small),(67258907,1,.lucas 2 [(2,1,.small),(11,1,.small),(13,1,.small),(235171,1,.small)]),(3664559081,1,.lucas 3 [(2,3,.small),(5,1,.small),(7,2,.small),(13,1,.small),(143821,1,.small)])])])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3564 (n : ℕ) (hl : 3564 ≤ n) (hu : n < 3596) : represented n :=
  rows_spec 3564 data3564 (by decide +kernel) n hl hu

def data3596 : List (ℕ × Cert) :=
  [(11,.small),
    (15,.small),
    (4,.small),
    (30,.lucas 19 [(2,3,.small),(3,1,.small),(7,3,.small),(13,1,.small),(10093,1,.small)]),
    (15,.small),
    (4,.small),
    (32,.lucas 3 [(2,1,.small),(3,1,.small),(5,1,.small),(17,1,.small),(8434003,1,.small)]),
    (25,.lucas 5 [(2,1,.small),(37,1,.small),(89,1,.small),(6067,1,.small)]),
    (7,.small),
    (8,.small),
    (8,.small),
    (1,.small),
    (15,.small),
    (8,.small),
    (16,.small),
    (6,.small),
    (3,.small),
    (47,.lucas 3 [(2,3,.small),(25943237,1,.lucas 2 [(2,2,.small),(11,1,.small),(461,1,.small),(1279,1,.small)]),(678103,1,.small)]),
    (8,.small),
    (10,.small),
    (11,.small),
    (11,.small),
    (8,.small),
    (61,.lucas 2 [(2,2,.small),(43,1,.small),(293,1,.small),(1061,1,.small),(43123925227,1,.lucas 3 [(2,1,.small),(3,1,.small),(43,1,.small),(167146997,1,.lucas 2 [(2,2,.small),(41,1,.small),(241,1,.small),(4229,1,.small)])])]),
    (10,.small),
    (4,.small),
    (12,.small),
    (5,.small),
    (75,.lucas 2 [(2,1,.small),(7,1,.small),(761,1,.small),(3545985720194966023,1,.lucas 3 [(2,1,.small),(3,1,.small),(13,1,.small),(66973,1,.small),(678801239113,1,.lucas 5 [(2,3,.small),(3,1,.small),(28283384963,1,.lucas 6 [(2,1,.small),(7,2,.small),(131,1,.small),(2203099,1,.small)])])])]),
    (35,.lucas 2 [(2,2,.small),(113,1,.small),(76031381,1,.lucas 3 [(2,2,.small),(5,1,.small),(227,1,.small),(16747,1,.small)])]),
    (16,.small),
    (2,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3596 (n : ℕ) (hl : 3596 ≤ n) (hu : n < 3628) : represented n :=
  rows_spec 3596 data3596 (by decide +kernel) n hl hu

def data3628 : List (ℕ × Cert) :=
  [(18,.small),
    (4,.small),
    (1,.small),
    (5,.small),
    (18,.small),
    (7,.small),
    (1,.small),
    (30,.lucas 3 [(2,1,.small),(3,1,.small),(7,1,.small),(25720039,1,.lucas 7 [(2,1,.small),(3,3,.small),(41,1,.small),(11617,1,.small)])]),
    (3,.small),
    (8,.small),
    (4,.small),
    (14,.small),
    (6,.small),
    (15,.small),
    (4,.small),
    (34,.lucas 2 [(2,2,.small),(3,1,.small),(6737,1,.small),(212587,1,.small)]),
    (3,.small),
    (4,.small),
    (1,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3628 (n : ℕ) (hl : 3628 ≤ n) (hu : n < 3647) : represented n :=
  rows_spec 3628 data3628 (by decide +kernel) n hl hu

def data3648 : List (ℕ × Cert) :=
  [(3,.small),
    (12,.small),
    (9,.small),
    (33,.lucas 2 [(2,1,.small),(7,1,.small),(614034383,1,.lucas 5 [(2,1,.small),(13,1,.small),(619,1,.small),(38153,1,.small)])]),
    (2,.small),
    (4,.small),
    (8,.small),
    (17,.small),
    (3,.small),
    (7,.small),
    (13,.small),
    (2,.small),
    (19,.small),
    (7,.small),
    (8,.small),
    (9,.small),
    (2,.small),
    (8,.small),
    (1,.small),
    (30,.lucas 5 [(2,1,.small),(540178763,1,.lucas 2 [(2,1,.small),(37,1,.small),(103,1,.small),(131,1,.small),(541,1,.small)])]),
    (6,.small),
    (4,.small),
    (25,.lucas 2 [(2,1,.small),(20099633,1,.lucas 3 [(2,4,.small),(7,1,.small),(179461,1,.small)])]),
    (2,.small),
    (3,.small),
    (7,.small),
    (5,.small),
    (6,.small),
    (26,.lucas 2 [(2,1,.small),(3,3,.small),(79,1,.small),(17293,1,.small)]),
    (32,.lucas 3 [(2,1,.small),(3,1,.small),(5,1,.small),(173,1,.small),(643,1,.small),(1289,1,.small)]),
    (9,.small),
    (1,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3648 (n : ℕ) (hl : 3648 ≤ n) (hu : n < 3680) : represented n :=
  rows_spec 3648 data3648 (by decide +kernel) n hl hu

def data3680 : List (ℕ × Cert) :=
  [(3,.small),
    (8,.small),
    (8,.small),
    (9,.small),
    (2,.small),
    (7,.small),
    (4,.small),
    (2,.small),
    (19,.small),
    (4,.small),
    (4,.small),
    (61,.lucas 3 [(2,3,.small),(23,1,.small),(193,1,.small),(64931375569393,1,.lucas 5 [(2,4,.small),(3,2,.small),(37,1,.small),(47,1,.small),(79,1,.small),(3282203,1,.small)])]),
    (2,.small),
    (3,.small),
    (1,.small),
    (5,.small),
    (2,.small),
    (127,.lucas 2 [(2,1,.small),(207629,1,.small),(409724035323748685712707048909089,1,.lucas 11 [(2,5,.small),(3,1,.small),(41,1,.small),(1040353,1,.small),(100058877794341728463211,1,.lucas 2 [(2,1,.small),(5,1,.small),(19,2,.small),(25222121,1,.lucas 6 [(2,3,.small),(5,1,.small),(7,1,.small),(11,1,.small),(19,1,.small),(431,1,.small)]),(1098921881441,1,.lucas 6 [(2,5,.small),(5,1,.small),(19,1,.small),(103,1,.small),(3509587,1,.small)])])])]),
    (16,.small),
    (74,.lucas 2 [(2,2,.small),(2243,1,.small),(26099,1,.small),(3861589,1,.small),(20890099,1,.lucas 2 [(2,1,.small),(3,2,.small),(149,1,.small),(7789,1,.small)])]),
    (7,.small),
    (12,.small),
    (4,.small),
    (6,.small),
    (3,.small),
    (12,.small),
    (12,.small),
    (18,.small),
    (19,.small),
    (4,.small),
    (9,.small),
    (42,.lucas 3 [(2,1,.small),(3,1,.small),(443,1,.small),(1654647571,1,.lucas 10 [(2,1,.small),(3,2,.small),(5,1,.small),(17,1,.small),(61,1,.small),(17729,1,.small)])])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3680 (n : ℕ) (hl : 3680 ≤ n) (hu : n < 3712) : represented n :=
  rows_spec 3680 data3680 (by decide +kernel) n hl hu

def data3712 : List (ℕ × Cert) :=
  [(22,.lucas 3 [(2,1,.small),(3,1,.small),(1834033,1,.small)]),
    (12,.small),
    (8,.small),
    (6,.small),
    (34,.lucas 2 [(2,1,.small),(67,1,.small),(128258579,1,.lucas 2 [(2,1,.small),(7,2,.small),(41,1,.small),(137,1,.small),(233,1,.small)])]),
    (12,.small),
    (25,.lucas 2 [(2,1,.small),(20187701,1,.lucas 2 [(2,2,.small),(5,2,.small),(13,1,.small),(53,1,.small),(293,1,.small)])]),
    (2,.small),
    (6,.small),
    (4,.small),
    (24,.lucas 2 [(2,1,.small),(3,2,.small),(127,1,.small),(10331,1,.small)]),
    (6,.small),
    (10,.small),
    (3,.small),
    (1,.small),
    (1,.small),
    (18,.small),
    (24,.lucas 6 [(2,2,.small),(3,1,.small),(5,1,.small),(13,1,.small),(17,1,.small),(1783,1,.small)]),
    (8,.small),
    (21,.small),
    (2,.small),
    (7,.small),
    (32,.lucas 2 [(2,2,.small),(3,4,.small),(13277227,1,.lucas 5 [(2,1,.small),(3,1,.small),(2212871,1,.small)])]),
    (9,.small),
    (23,.lucas 3 [(2,6,.small),(47,1,.small),(5081,1,.small)]),
    (4,.small),
    (8,.small),
    (1,.small),
    (18,.small),
    (3,.small),
    (17,.small),
    (26,.lucas 3 [(2,1,.small),(3,1,.small),(12336461,1,.lucas 3 [(2,2,.small),(5,1,.small),(97,1,.small),(6359,1,.small)])])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3712 (n : ℕ) (hl : 3712 ≤ n) (hu : n < 3744) : represented n :=
  rows_spec 3712 data3712 (by decide +kernel) n hl hu

def data3744 : List (ℕ × Cert) :=
  [(7,.small),
    (20,.small),
    (21,.small),
    (2,.small),
    (7,.small),
    (3,.small),
    (20,.small),
    (46,.lucas 2 [(2,2,.small),(3,2,.small),(43,1,.small),(151,1,.small),(301045361,1,.lucas 12 [(2,4,.small),(5,1,.small),(7,1,.small),(11,1,.small),(48871,1,.small)])]),
    (15,.small),
    (7,.small),
    (8,.small),
    (70,.lucas 7 [(2,1,.small),(7,1,.small),(11,1,.small),(7666179355307909707,1,.lucas 2 [(2,1,.small),(3,1,.small),(17,1,.small),(3379903,1,.small),(22236916601,1,.lucas 3 [(2,3,.small),(5,2,.small),(419,1,.small),(443,1,.small),(599,1,.small)])])]),
    (27,.lucas 3 [(2,3,.small),(17646539,1,.lucas 2 [(2,1,.small),(7,1,.small),(13,1,.small),(96959,1,.small)])]),
    (4,.small),
    (5,.small),
    (2,.small),
    (19,.small),
    (3,.small),
    (12,.small),
    (6,.small),
    (22,.lucas 3 [(2,4,.small),(227,1,.small),(3083,1,.small)]),
    (12,.small),
    (4,.small),
    (18,.small),
    (7,.small),
    (12,.small),
    (4,.small),
    (2,.small),
    (38,.lucas 7 [(2,2,.small),(3,1,.small),(29,1,.small),(3359,1,.small),(235159,1,.small)]),
    (12,.small),
    (1,.small),
    (1,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3744 (n : ℕ) (hl : 3744 ≤ n) (hu : n < 3776) : represented n :=
  rows_spec 3744 data3744 (by decide +kernel) n hl hu

def data3776 : List (ℕ × Cert) :=
  [(6,.small),
    (7,.small),
    (16,.small),
    (10,.small),
    (6,.small),
    (4,.small),
    (9,.small),
    (6,.small),
    (30,.lucas 7 [(2,1,.small),(19,2,.small),(1496939,1,.small)]),
    (11,.small),
    (4,.small),
    (37,.lucas 2 [(2,2,.small),(433261,1,.small),(79309,1,.small)]),
    (14,.small),
    (4,.small),
    (65,.lucas 2 [(2,1,.small),(199,1,.small),(383,1,.small),(593,1,.small),(408143776613,1,.lucas 2 [(2,2,.small),(11,1,.small),(13,1,.small),(1231,1,.small),(579641,1,.small)])]),
    (21,.small),
    (18,.small),
    (7,.small),
    (4,.small),
    (18,.small),
    (71,.lucas 2 [(2,1,.small),(1180591620717414773261,1,.lucas 2 [(2,2,.small),(5,1,.small),(1553,1,.small),(2351,1,.small),(12157,1,.small),(1329900653,1,.lucas 2 [(2,2,.small),(97,1,.small),(3427579,1,.small)])])]),
    (4,.small),
    (24,.lucas 22 [(2,5,.small),(3,1,.small),(5,1,.small),(17,1,.small),(29,1,.small),(101,1,.small)]),
    (1,.small),
    (18,.small),
    (27,.lucas 3 [(2,5,.small),(19,1,.small),(31,1,.small),(7499,1,.small)]),
    (8,.small),
    (18,.small),
    (3,.small),
    (8,.small),
    (24,.lucas 6 [(2,2,.small),(3,1,.small),(13,1,.small),(179,1,.small),(857,1,.small)]),
    (1,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3776 (n : ℕ) (hl : 3776 ≤ n) (hu : n < 3808) : represented n :=
  rows_spec 3776 data3776 (by decide +kernel) n hl hu

def data3808 : List (ℕ × Cert) :=
  [(11,.small),
    (8,.small),
    (1,.small),
    (2,.small),
    (3,.small),
    (7,.small),
    (4,.small),
    (6,.small),
    (2,.small),
    (7,.small),
    (4,.small),
    (21,.small),
    (18,.small),
    (15,.small),
    (1,.small),
    (17,.small),
    (2,.small),
    (12,.small),
    (12,.small),
    (10,.small),
    (6,.small),
    (8,.small),
    (9,.small),
    (13,.small),
    (2,.small),
    (4,.small),
    (33,.lucas 2 [(2,2,.small),(7,1,.small),(293,1,.small),(1047923,1,.small)]),
    (25,.lucas 2 [(2,1,.small),(811,1,.small),(25163,1,.small)]),
    (14,.small),
    (15,.small),
    (32,.lucas 5 [(2,4,.small),(3,1,.small),(179,1,.small),(500723,1,.small)]),
    (2,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3808 (n : ℕ) (hl : 3808 ≤ n) (hu : n < 3840) : represented n :=
  rows_spec 3808 data3808 (by decide +kernel) n hl hu

def data3840 : List (ℕ × Cert) :=
  [(27,.lucas 7 [(2,1,.small),(53,1,.small),(179,1,.small),(7457,1,.small)]),
    (4,.small),
    (21,.small),
    (33,.lucas 2 [(2,1,.small),(4298597273,1,.lucas 3 [(2,3,.small),(537324659,1,.lucas 2 [(2,1,.small),(13,1,.small),(20666333,1,.lucas 2 [(2,2,.small),(103,2,.small),(487,1,.small)])])])]),
    (2,.small),
    (3,.small),
    (24,.lucas 31 [(2,3,.small),(3,1,.small),(7,1,.small),(13,1,.small),(11027,1,.small)]),
    (13,.small),
    (6,.small),
    (15,.small),
    (12,.small),
    (17,.small),
    (3,.small),
    (7,.small),
    (4,.small),
    (1,.small),
    (6,.small),
    (3,.small),
    (16,.small),
    (13,.small),
    (6,.small),
    (7,.small),
    (4,.small),
    (5,.small),
    (3,.small),
    (8,.small),
    (8,.small),
    (2,.small),
    (31,.lucas 2 [(2,1,.small),(5,2,.small),(13,1,.small),(73,1,.small),(45413,1,.small)]),
    (15,.small),
    (8,.small),
    (65,.lucas 3 [(2,4,.small),(367,1,.small),(490499,1,.small),(12809304359,1,.lucas 11 [(2,1,.small),(977,1,.small),(6555427,1,.small)])])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3840 (n : ℕ) (hl : 3840 ≤ n) (hu : n < 3872) : represented n :=
  rows_spec 3840 data3840 (by decide +kernel) n hl hu

def data3872 : List (ℕ × Cert) :=
  [(10,.small),
    (8,.small)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem block3872 (n : ℕ) (hl : 3872 ≤ n) (hu : n < 3874) : represented n :=
  rows_spec 3872 data3872 (by decide +kernel) n hl hu

set_option maxHeartbeats 6000000 in
theorem verified_range (n : ℕ) (hl : 481 ≤ n) (hu : n ≤ 3873) (h628 : n ≠ 628) (h1423 : n ≠ 1423) (h2303 : n ≠ 2303) (h2612 : n ≠ 2612) (h2859 : n ≠ 2859) (h3371 : n ≠ 3371) (h3531 : n ≠ 3531) (h3647 : n ≠ 3647) :
    represented n := by
  by_cases h2192 : n < 2192
  ·
    by_cases h1333 : n < 1333
    ·
      by_cases h885 : n < 885
      ·
        by_cases h661 : n < 661
        ·
          by_cases h577 : n < 577
          ·
            by_cases h513 : n < 513
            ·
              exact block481 n (by omega) (by omega)
            ·
              by_cases h545 : n < 545
              ·
                exact block513 n (by omega) (by omega)
              ·
                exact block545 n (by omega) (by omega)
          ·
            by_cases h609 : n < 609
            ·
              exact block577 n (by omega) (by omega)
            ·
              by_cases h629 : n < 629
              ·
                exact block609 n (by omega) (by omega)
              ·
                exact block629 n (by omega) (by omega)
        ·
          by_cases h757 : n < 757
          ·
            by_cases h693 : n < 693
            ·
              exact block661 n (by omega) (by omega)
            ·
              by_cases h725 : n < 725
              ·
                exact block693 n (by omega) (by omega)
              ·
                exact block725 n (by omega) (by omega)
          ·
            by_cases h821 : n < 821
            ·
              by_cases h789 : n < 789
              ·
                exact block757 n (by omega) (by omega)
              ·
                exact block789 n (by omega) (by omega)
            ·
              by_cases h853 : n < 853
              ·
                exact block821 n (by omega) (by omega)
              ·
                exact block853 n (by omega) (by omega)
      ·
        by_cases h1109 : n < 1109
        ·
          by_cases h981 : n < 981
          ·
            by_cases h917 : n < 917
            ·
              exact block885 n (by omega) (by omega)
            ·
              by_cases h949 : n < 949
              ·
                exact block917 n (by omega) (by omega)
              ·
                exact block949 n (by omega) (by omega)
          ·
            by_cases h1045 : n < 1045
            ·
              by_cases h1013 : n < 1013
              ·
                exact block981 n (by omega) (by omega)
              ·
                exact block1013 n (by omega) (by omega)
            ·
              by_cases h1077 : n < 1077
              ·
                exact block1045 n (by omega) (by omega)
              ·
                exact block1077 n (by omega) (by omega)
        ·
          by_cases h1205 : n < 1205
          ·
            by_cases h1141 : n < 1141
            ·
              exact block1109 n (by omega) (by omega)
            ·
              by_cases h1173 : n < 1173
              ·
                exact block1141 n (by omega) (by omega)
              ·
                exact block1173 n (by omega) (by omega)
          ·
            by_cases h1269 : n < 1269
            ·
              by_cases h1237 : n < 1237
              ·
                exact block1205 n (by omega) (by omega)
              ·
                exact block1237 n (by omega) (by omega)
            ·
              by_cases h1301 : n < 1301
              ·
                exact block1269 n (by omega) (by omega)
              ·
                exact block1301 n (by omega) (by omega)
    ·
      by_cases h1744 : n < 1744
      ·
        by_cases h1520 : n < 1520
        ·
          by_cases h1424 : n < 1424
          ·
            by_cases h1365 : n < 1365
            ·
              exact block1333 n (by omega) (by omega)
            ·
              by_cases h1397 : n < 1397
              ·
                exact block1365 n (by omega) (by omega)
              ·
                exact block1397 n (by omega) (by omega)
          ·
            by_cases h1456 : n < 1456
            ·
              exact block1424 n (by omega) (by omega)
            ·
              by_cases h1488 : n < 1488
              ·
                exact block1456 n (by omega) (by omega)
              ·
                exact block1488 n (by omega) (by omega)
        ·
          by_cases h1616 : n < 1616
          ·
            by_cases h1552 : n < 1552
            ·
              exact block1520 n (by omega) (by omega)
            ·
              by_cases h1584 : n < 1584
              ·
                exact block1552 n (by omega) (by omega)
              ·
                exact block1584 n (by omega) (by omega)
          ·
            by_cases h1680 : n < 1680
            ·
              by_cases h1648 : n < 1648
              ·
                exact block1616 n (by omega) (by omega)
              ·
                exact block1648 n (by omega) (by omega)
            ·
              by_cases h1712 : n < 1712
              ·
                exact block1680 n (by omega) (by omega)
              ·
                exact block1712 n (by omega) (by omega)
      ·
        by_cases h1968 : n < 1968
        ·
          by_cases h1840 : n < 1840
          ·
            by_cases h1776 : n < 1776
            ·
              exact block1744 n (by omega) (by omega)
            ·
              by_cases h1808 : n < 1808
              ·
                exact block1776 n (by omega) (by omega)
              ·
                exact block1808 n (by omega) (by omega)
          ·
            by_cases h1904 : n < 1904
            ·
              by_cases h1872 : n < 1872
              ·
                exact block1840 n (by omega) (by omega)
              ·
                exact block1872 n (by omega) (by omega)
            ·
              by_cases h1936 : n < 1936
              ·
                exact block1904 n (by omega) (by omega)
              ·
                exact block1936 n (by omega) (by omega)
        ·
          by_cases h2064 : n < 2064
          ·
            by_cases h2000 : n < 2000
            ·
              exact block1968 n (by omega) (by omega)
            ·
              by_cases h2032 : n < 2032
              ·
                exact block2000 n (by omega) (by omega)
              ·
                exact block2032 n (by omega) (by omega)
          ·
            by_cases h2128 : n < 2128
            ·
              by_cases h2096 : n < 2096
              ·
                exact block2064 n (by omega) (by omega)
              ·
                exact block2096 n (by omega) (by omega)
            ·
              by_cases h2160 : n < 2160
              ·
                exact block2128 n (by omega) (by omega)
              ·
                exact block2160 n (by omega) (by omega)
  ·
    by_cases h3020 : n < 3020
    ·
      by_cases h2592 : n < 2592
      ·
        by_cases h2368 : n < 2368
        ·
          by_cases h2288 : n < 2288
          ·
            by_cases h2224 : n < 2224
            ·
              exact block2192 n (by omega) (by omega)
            ·
              by_cases h2256 : n < 2256
              ·
                exact block2224 n (by omega) (by omega)
              ·
                exact block2256 n (by omega) (by omega)
          ·
            by_cases h2304 : n < 2304
            ·
              exact block2288 n (by omega) (by omega)
            ·
              by_cases h2336 : n < 2336
              ·
                exact block2304 n (by omega) (by omega)
              ·
                exact block2336 n (by omega) (by omega)
        ·
          by_cases h2464 : n < 2464
          ·
            by_cases h2400 : n < 2400
            ·
              exact block2368 n (by omega) (by omega)
            ·
              by_cases h2432 : n < 2432
              ·
                exact block2400 n (by omega) (by omega)
              ·
                exact block2432 n (by omega) (by omega)
          ·
            by_cases h2528 : n < 2528
            ·
              by_cases h2496 : n < 2496
              ·
                exact block2464 n (by omega) (by omega)
              ·
                exact block2496 n (by omega) (by omega)
            ·
              by_cases h2560 : n < 2560
              ·
                exact block2528 n (by omega) (by omega)
              ·
                exact block2560 n (by omega) (by omega)
      ·
        by_cases h2805 : n < 2805
        ·
          by_cases h2677 : n < 2677
          ·
            by_cases h2613 : n < 2613
            ·
              exact block2592 n (by omega) (by omega)
            ·
              by_cases h2645 : n < 2645
              ·
                exact block2613 n (by omega) (by omega)
              ·
                exact block2645 n (by omega) (by omega)
          ·
            by_cases h2741 : n < 2741
            ·
              by_cases h2709 : n < 2709
              ·
                exact block2677 n (by omega) (by omega)
              ·
                exact block2709 n (by omega) (by omega)
            ·
              by_cases h2773 : n < 2773
              ·
                exact block2741 n (by omega) (by omega)
              ·
                exact block2773 n (by omega) (by omega)
        ·
          by_cases h2892 : n < 2892
          ·
            by_cases h2837 : n < 2837
            ·
              exact block2805 n (by omega) (by omega)
            ·
              by_cases h2860 : n < 2860
              ·
                exact block2837 n (by omega) (by omega)
              ·
                exact block2860 n (by omega) (by omega)
          ·
            by_cases h2956 : n < 2956
            ·
              by_cases h2924 : n < 2924
              ·
                exact block2892 n (by omega) (by omega)
              ·
                exact block2924 n (by omega) (by omega)
            ·
              by_cases h2988 : n < 2988
              ·
                exact block2956 n (by omega) (by omega)
              ·
                exact block2988 n (by omega) (by omega)
    ·
      by_cases h3468 : n < 3468
      ·
        by_cases h3244 : n < 3244
        ·
          by_cases h3116 : n < 3116
          ·
            by_cases h3052 : n < 3052
            ·
              exact block3020 n (by omega) (by omega)
            ·
              by_cases h3084 : n < 3084
              ·
                exact block3052 n (by omega) (by omega)
              ·
                exact block3084 n (by omega) (by omega)
          ·
            by_cases h3180 : n < 3180
            ·
              by_cases h3148 : n < 3148
              ·
                exact block3116 n (by omega) (by omega)
              ·
                exact block3148 n (by omega) (by omega)
            ·
              by_cases h3212 : n < 3212
              ·
                exact block3180 n (by omega) (by omega)
              ·
                exact block3212 n (by omega) (by omega)
        ·
          by_cases h3340 : n < 3340
          ·
            by_cases h3276 : n < 3276
            ·
              exact block3244 n (by omega) (by omega)
            ·
              by_cases h3308 : n < 3308
              ·
                exact block3276 n (by omega) (by omega)
              ·
                exact block3308 n (by omega) (by omega)
          ·
            by_cases h3404 : n < 3404
            ·
              by_cases h3372 : n < 3372
              ·
                exact block3340 n (by omega) (by omega)
              ·
                exact block3372 n (by omega) (by omega)
            ·
              by_cases h3436 : n < 3436
              ·
                exact block3404 n (by omega) (by omega)
              ·
                exact block3436 n (by omega) (by omega)
      ·
        by_cases h3680 : n < 3680
        ·
          by_cases h3564 : n < 3564
          ·
            by_cases h3500 : n < 3500
            ·
              exact block3468 n (by omega) (by omega)
            ·
              by_cases h3532 : n < 3532
              ·
                exact block3500 n (by omega) (by omega)
              ·
                exact block3532 n (by omega) (by omega)
          ·
            by_cases h3628 : n < 3628
            ·
              by_cases h3596 : n < 3596
              ·
                exact block3564 n (by omega) (by omega)
              ·
                exact block3596 n (by omega) (by omega)
            ·
              by_cases h3648 : n < 3648
              ·
                exact block3628 n (by omega) (by omega)
              ·
                exact block3648 n (by omega) (by omega)
        ·
          by_cases h3776 : n < 3776
          ·
            by_cases h3712 : n < 3712
            ·
              exact block3680 n (by omega) (by omega)
            ·
              by_cases h3744 : n < 3744
              ·
                exact block3712 n (by omega) (by omega)
              ·
                exact block3744 n (by omega) (by omega)
          ·
            by_cases h3840 : n < 3840
            ·
              by_cases h3808 : n < 3808
              ·
                exact block3776 n (by omega) (by omega)
              ·
                exact block3808 n (by omega) (by omega)
            ·
              by_cases h3872 : n < 3872
              ·
                exact block3840 n (by omega) (by omega)
              ·
                exact block3872 n (by omega) (by omega)

end OMA.A231577Range


-- The compact checker below is from the Apache-2.0 A038771 H4 proof.
/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace Hex.ECPP



/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/

def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/

def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/

def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1



def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/

def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h




/-- Replay the remaining `bits` of `q`, from high index to low index. -/

def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/

def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/

def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'




open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  letI : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end Hex.ECPP

namespace OMA.A231577Range

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr628_base : Nat.Prime 0xe13058d0cdc9dc9 :=
  valid_prime 64 _ (.lucas 11 [(2,3,.small),(3,1,.small),(193,1,.small),(1620811,1,.lucas 10 [(2,1,.small),(3,5,.small),(5,1,.small),(23,1,.small),(29,1,.small)]),(135084569,1,.lucas 3 [(2,3,.small),(281,1,.small),(60091,1,.lucas 2 [(2,1,.small),(3,1,.small),(5,1,.small),(2003,1,.small)])])]) (by decide +kernel)

def n628_0 : ℕ := 0x29d45ac63243c14e4ff2b97fb9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr628_0 : Nat.Prime n628_0 :=
  Hex.ECPP.compact_sound _ 0x0 0x1667053d6283b2dee821e2e6ed 0x199a78eba75e7b4df0b7edee89 _ pr628_base (by decide +kernel)

def n628_1 : ℕ := 0x63ed9f6bdb8af55fa75213e418e80f11e1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr628_1 : Nat.Prime n628_1 :=
  Hex.ECPP.compact_sound _ 0x0 0x330769341472a86851dc8b46a8b8cff7d7 0x17a0a6ed6c8eb837cf481e8106dda76f76 _ pr628_0 (by decide +kernel)

def n628_2 : ℕ := 0xeeb73f9ee041858412578589aace58a85de3d7abf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr628_2 : Nat.Prime n628_2 :=
  Hex.ECPP.compact_sound _ 0xeeb73f9ee041858412578589aace58a85141d7abf 0xa13e5f795dba0ef5b9d7e6ed5f2cc47ff8026b3ba 0x67ca8382d4f107db2d39101f786943f68198dff5d _ pr628_1 (by decide +kernel)

def n628_3 : ℕ := 0x40000000000000000000000000000000000000000017e6f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr628_3 : Nat.Prime n628_3 :=
  Hex.ECPP.compact_sound _ 0x3fffffffffffffffffffffffffffffffffffffffced1acc 0x338e32be05fbb19a184628ba2d937a1100887f030b471af 0x83c7c4578b8ba243556b0a832f30d68edfa57360a883f6 _ pr628_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full628 : represented 628 := ⟨186,by decide,by decide,pr628_3⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr1423_base : Nat.Prime 0x10f166dc630e060d11 :=
  valid_prime 64 _ (.lucas 3 [(2,4,.small),(151,1,.small),(129363716104351447,1,.lucas 3 [(2,1,.small),(3,1,.small),(29,1,.small),(37,1,.small),(389,1,.small),(823,1,.small),(62764211,1,.lucas 10 [(2,1,.small),(5,1,.small),(37,1,.small),(169633,1,.lucas 5 [(2,5,.small),(3,2,.small),(19,1,.small),(31,1,.small)])])])]) (by decide +kernel)

def n1423_0 : ℕ := 0x20000000000000000000000d2ed3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr1423_0 : Nat.Prime n1423_0 :=
  Hex.ECPP.compact_sound _ 0x1ffffffffffffffffffff7144ed3 0x1f4af7082d4da5e923551f98d415 0xd723a0537822db48abbd61e9112 _ pr1423_base (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full1423 : represented 1423 := ⟨109,by decide,by decide,pr1423_0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2303_base : Nat.Prime 0x186be6f8013d9fc94d :=
  valid_prime 64 _ (.lucas 2 [(2,2,.small),(3,1,.small),(79,1,.small),(151,1,.small),(1523,1,.small),(5189,1,.small),(398220007,1,.lucas 3 [(2,1,.small),(3,1,.small),(353,1,.small),(188017,1,.lucas 5 [(2,4,.small),(3,1,.small),(3917,1,.small)])])]) (by decide +kernel)

def n2303_0 : ℕ := 0x2790cd4679da9e7933bb7d60b4c7fd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2303_0 : Nat.Prime n2303_0 :=
  Hex.ECPP.compact_sound _ 0x0 0x84dd651bd9e20d83787cdf1888801 0xf6611fc9acd442012e58eb72b576 _ pr2303_base (by decide +kernel)

def n2303_1 : ℕ := 0x25fc37c30b704eee43de586ce9103721b9539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2303_1 : Nat.Prime n2303_1 :=
  Hex.ECPP.compact_sound _ 0x0 0x22958286c21cc9be40886075209cf54e930d9 0x194c7b79af4995a0c3bde7eb783f48c119047 _ pr2303_0 (by decide +kernel)

def n2303_2 : ℕ := 0xecf1ce695350f2be227a65fba73f2ee3ae4d824880335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2303_2 : Nat.Prime n2303_2 :=
  Hex.ECPP.compact_sound _ 0x1 0x9066b846849b2e361660ac3cea6bf7c2a5cf935f8d479 0x5af0e7b4f78f9fdc0a779e51f3657d48671db9113f4fc _ pr2303_1 (by decide +kernel)

def n2303_3 : ℕ := 0x28b98f7a1a51e9b8aded09894d0c1851d6715b92e7d7fdb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2303_3 : Nat.Prime n2303_3 :=
  Hex.ECPP.compact_sound _ 0x28b98f7a1a51e9b8aded09894d0c184fcd0535d4f7d7fdb 0xd4e7cdf979544c3a9a684503262938928e8de0dcaefc51 0x243279fb64a7c5a3694bdcd6f6ab1dbea65bfd77e7c8fc1 _ pr2303_2 (by decide +kernel)

def n2303_4 : ℕ := 0x145cc7bd0d28f4dc56f684c4300c9c86cf97e79bd0f5b4d7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2303_4 : Nat.Prime n2303_4 :=
  Hex.ECPP.compact_sound _ 0x145cc7bd0d28f4dc56f684c4300c9c86cf97e79bcde15134 0x7326d98e65b11761da1cd396b5126ffc1ce7cef13409193 0xf9db43f473e38e3ecfead82279813c0ffa85e0f9f630191 _ pr2303_3 (by decide +kernel)

def n2303_5 : ℕ := 0x3fd9ef5411042dd1edb184d230bc47b0c260481cb51f44e63fb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2303_5 : Nat.Prime n2303_5 :=
  Hex.ECPP.compact_sound _ 0x0 0xa8114ce1f492276c223388f79430fe490dec604aeb46c85214 0x2bc3c54744b3c2ff2a6a7867fd9bd36a9d79b7f2e9e804116f7 _ pr2303_4 (by decide +kernel)

def n2303_6 : ℕ := 0x1912ad194fca9f3d7d1d21a2fe18a4ff7a00d233918619ae5ec7d29fa7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2303_6 : Nat.Prime n2303_6 :=
  Hex.ECPP.compact_sound _ 0x0 0xfae75b3d645ada4af289e6194c44832af36eceb9e6966f3769aad8d1b 0x167f2258d2bb4d58b45244e20688afedcff17f16b4998807633a00d08c _ pr2303_5 (by decide +kernel)

def n2303_7 : ℕ := 0x40000000000000000000000000000000000000000000000000000000204c2d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2303_7 : Nat.Prime n2303_7 :=
  Hex.ECPP.compact_sound _ 0x0 0x1ee3c8db362864f956afe2069633f3be18c9a16fb597bbd8979644120471aa 0xaf17c1aca09d417b8280601d8f2cc0920589ed727972f3f67274030e52c29 _ pr2303_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full2303 : represented 2303 := ⟨246,by decide,by decide,pr2303_7⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_base : Nat.Prime 0x3b899d1c1f2f190db :=
  valid_prime 64 _ (.lucas 3 [(2,1,.small),(3,2,.small),(3813451434804385349,1,.lucas 2 [(2,2,.small),(13,1,.small),(251,1,.small),(84463,1,.lucas 5 [(2,1,.small),(3,1,.small),(7,1,.small),(2011,1,.small)]),(3459191873,1,.lucas 3 [(2,6,.small),(107,1,.small),(505139,1,.lucas 2 [(2,1,.small),(17,1,.small),(83,1,.small),(179,1,.small)])])])]) (by decide +kernel)

def n2612_0 : ℕ := 0x3a459cbf853e8c5ab596088ed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_0 : Nat.Prime n2612_0 :=
  Hex.ECPP.compact_sound _ 0x0 0x26387fc0744555e1d0767d79e 0xf2b534da6377f2436f27ee3c _ pr2612_base (by decide +kernel)

def n2612_1 : ℕ := 0x2f82c2d6b211076a82d6f5754f8355f9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_1 : Nat.Prime n2612_1 :=
  Hex.ECPP.compact_sound _ 0x0 0x137c9d341cafa0384f2d8e9b7ce083c8 0xd4827f8a0497d94aac5fb2882e3a0ed _ pr2612_0 (by decide +kernel)

def n2612_2 : ℕ := 0x26360e1765029c9f9fc7e80c49bfc7095639af
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_2 : Nat.Prime n2612_2 :=
  Hex.ECPP.compact_sound _ 0x0 0x1943e77964005de70475f459e5b37dc084acc3 0x4362f882dd4e4dd08aef05fbce845eacf9161 _ pr2612_1 (by decide +kernel)

def n2612_3 : ℕ := 0x325c413ff52e946a4a56a5673285fee850bf372cd727
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_3 : Nat.Prime n2612_3 :=
  Hex.ECPP.compact_sound _ 0x0 0x20c0c66bc2421292be8e3f90733529fad4c59a730076 0xfd914281d5579dfe137c448117362c53501ccc068ef _ pr2612_2 (by decide +kernel)

def n2612_4 : ℕ := 0x192e209ffa974a35252b52aaa81a063b29cac89b5933eb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_4 : Nat.Prime n2612_4 :=
  Hex.ECPP.compact_sound _ 0x192e209ffa974a35252b52aaa81a063b29cac89844d048 0x185790414f3ffa038dd11af42e09680a11eeaebbeb48d7 0xdc4e2617f5ac8bf910fcff2cb4a8785464c362ff44697 _ pr2612_3 (by decide +kernel)

def n2612_5 : ℕ := 0x2f0ccf11750c9f369038f489e33d0ee1076e9065ea95de07117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_5 : Nat.Prime n2612_5 :=
  Hex.ECPP.compact_sound _ 0x2f0ccf11750c9f369038f489e33d0ee1076e9065c858c807117 0x29492d84ad394387c22362ee312760dee0aa82318e301ca998a 0x252f2999d2e768bc3b060937850d5b5b4e54a041a93e759a129 _ pr2612_4 (by decide +kernel)

def n2612_6 : ℕ := 0xc525fbe776255361f171a729866a26d582ba9abb52fb5cbad923a3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_6 : Nat.Prime n2612_6 :=
  Hex.ECPP.compact_sound _ 0xc525fbe776255361f171a729866a26d582ba9a9abc3900dbd923a3 0x28500189a60bfa3b69a42535fbb1b052441b7bc3d236751d2ea19f 0x2c627262471697cb82e9a865f2ae61ee7ef1cc6c3ed3c9528e8d9d _ pr2612_5 (by decide +kernel)

def n2612_7 : ℕ := 0x281ae2b2d87cedb9f3e8819cecd8894a828778c3203b8d7359dba2333e2a13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_7 : Nat.Prime n2612_7 :=
  Hex.ECPP.compact_sound _ 0x281ae2b2d87cedb9f3e8819cecd8894a828778c3203b8d7359dba22a454a13 0x26e0b6c7fa5d4c731c4f917247ce2f43bf59451d515ee02c475a787287cde6 0x1abd4e0f68dd30c4b356fe173f5990c63fe3e808b9c2bb0f75fa0f9b09f9a4 _ pr2612_6 (by decide +kernel)

def n2612_8 : ℕ := 0x7851899499fc8a5c41017d6c17f561cbb92474d6645cd73f047af16a76affbe00f5d853af
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_8 : Nat.Prime n2612_8 :=
  Hex.ECPP.compact_sound _ 0x7851899499fc8a5c41017d6c17f561cbb92474d6645cd73f047af16a76affbe002bb853af 0x228e0aa9a1164da2b77f083590d8eec994664a0f0bf163169cf34ef9b0ac35c8e5d3233c9 0xb11d9b4fc6fb7324b515c9dae2e32b66df93738e5f8e15c38db321141d7e7383375466c8 _ pr2612_7 (by decide +kernel)

def n2612_9 : ℕ := 0x19d3e0bc7a1e09e355a445e0581498822f3a2783173b324c01dec58389fc60bf01eb6f8e0aea3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_9 : Nat.Prime n2612_9 :=
  Hex.ECPP.compact_sound _ 0x0 0x59762755116abfc740902dfaa80c3c1f869e7f48e810a5aa2b1fe98e8b21ea4a6dd7c7955bd6 0xbfa34d3a0144c4d333ab7eb4acd206e9eb8229fa7b05fcb742c07e6cb4f5734962125e593887 _ pr2612_8 (by decide +kernel)

def n2612_10 : ℕ := 0xaeffc262fd23a1f511d279cc12fc38ee0ba9bbc837ab0d0cc678693117e3b77c929ce26740af9586bc52c1e52a15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_10 : Nat.Prime n2612_10 :=
  Hex.ECPP.compact_sound _ 0xaeffc262fd23a1f511d279cc12fc38ee0ba9bbc837ab0d0cc678693117e3b77c929ce26740af9586ba2ef0852a15 0x7f48fa6342b83cf7a0ec0a912627a2d5b3e05e26ac74002623b0548c620a9ee6d7db834921531a9169571547e2fe 0x2ebae6cb0cc79d86b11dee1632a8bee8266a02a6c6f145a8458fd4d08c2fe9f3ba7197a4615ee252a4524e5f6150 _ pr2612_9 (by decide +kernel)

def n2612_11 : ℕ := 0x4c8fe50b4ebf96db37cc1549484e58e8251a4227985ad5e57018868c84df18554609811817a06c8dd1077bd0a0ef1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_11 : Nat.Prime n2612_11 :=
  Hex.ECPP.compact_sound _ 0x0 0x2be343e8e1231e46e72882498c58a1c4e1104dd2f932d95ec51f391e654eab7bd5ef97e45dbca1d5b935f5dfa57f1 0x3c5ff45e742d3f13e32ddaf29537ab70faee6421f8843d3a5c86f7955fc24770cbf66890d71c12384a669cb8348d0 _ pr2612_10 (by decide +kernel)

def n2612_12 : ℕ := 0x2cff065d0fab3f85d9fc1f2c18669b0bc0d1838c5bfd3d0aaf1ebaa362f5ff6f5a1b2ab49dc358988c4b2d508530190abcc7c0c99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_12 : Nat.Prime n2612_12 :=
  Hex.ECPP.compact_sound _ 0x7a02817142a1cd229ab095922ec6794a011b53d36332faa603790ae1c0935064d4c09a45a177872672433908271e5502a3b73b1f 0x2adf98d9ebf56d437cf2def572d7add748200e6c75d95e16e843561c9c4724e9080598ca9859e6bc6f37b4a6d60846eec76467ea6 0x1640b1ebc78230eaa13d8b6db60705b0ce51a78d9a51a3186c270baa6ca37a79bfc868c968bdd8007c8280c48df663db28ac41415 _ pr2612_11 (by decide +kernel)

def n2612_13 : ℕ := 0xabc1e015a91418242e4ce0abd8913cdf3a83592bb4385eea5f8302b83d822986952f613e3b52688f67aa600d1fc677f23e270daee97b4e722e7b23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_13 : Nat.Prime n2612_13 :=
  Hex.ECPP.compact_sound _ 0xabc1e015a91418242e4ce0abd8913cdf3a83592bb4385eea5f8302b83d822986952f613e3b52688f67aa600d1fc677f23e270daee97b4e69359b23 0x118b2ac802a44fb4648709b30571fec9c2f00cdc819cca9a558120d1b24ca7a13792b3d7b6705ad8c056ae895fe6b8bc2593c1e774f155d59392d0 0x92f223cc1badfd4a62a5c02f02bb849df725a939c4a4f942d6abe6ca1a052313309df8ebc0e71bc8cafdd22cd050c29f987c1b3bed9c71a81085ad _ pr2612_12 (by decide +kernel)

def n2612_14 : ℕ := 0x232cf8a54837e674a2561910b1f65a35afda68d843025a679c2b3938048d4103edae4e8ea14c84d47aac715b6b3ef9c55c587cacf7ff55765903ee497b135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_14 : Nat.Prime n2612_14 :=
  Hex.ECPP.compact_sound _ 0x654318118d56f8f99aadb9ad5da927798b21cd99513ea13eba720766934fe36af1043dba23ff869750d52e542c6ef2637ed66b30b834a91cf29559dc4833 0x1a9407e5cb65cf807ecb5eb4f3b977c509804d8b66d4d24ddb225baa0a88f975d3a6b47df808c32d97279e53166ec43b228644fdb60433d943e82ee3a26d6 0x383b9495860c0718c0ae9a726ee1a3c882e0eece845c6fad74ba38caadf25475aa627dad8bddca5c3316e2bb9a19cfb519bec9f61d8d2799d9f3404ebc0e _ pr2612_13 (by decide +kernel)

def n2612_15 : ℕ := 0x145646197f0ae1ab3ac30b29d903d013be15a451d86de2489b18356ad511b2b0aa7612dcc6aec26f9ee63a0618d39773a3f50125742aac1f9497736d847fc46e5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_15 : Nat.Prime n2612_15 :=
  Hex.ECPP.compact_sound _ 0x10e7bea85332c8f41c36746b0eff4970f034415cb54a40e3ffdbcdebe392129b0f5209dddda7643f1aa1c3b186c5d86d310e9013db3e2235d199d337dfc99120b 0x5d936a1e274d23656d827a91bd1d2230cc70314d19729e5fb91dfe64e2d102ca4200803b48b1dcf0e60b1b9c4d20633669a4ab110fb7827037ebfd35a39ac6a8 0x956793a0c87d5046ed0d02392e66184fae17abb554f9a8e25435caf678ef4a058ac974ab2434a4931e8690273ed0ed6c3f4d639dae202a0038e04dea54a94b54 _ pr2612_14 (by decide +kernel)

def n2612_16 : ℕ := 0x5de2877c93cc6bea493588f92026ea0423f448a315f2c630ce7cb2193fbfc3ba3120b7fca4a11d1ad7b9e0b8a997ab476f50bb2b942b7d7cb799d6117505401ce347
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_16 : Nat.Prime n2612_16 :=
  Hex.ECPP.compact_sound _ 0x5de2877c93cc6bea493588f92026ea0423f448a315f2c630ce7cb2193fbfc3ba3120b7fca4a11d1ad7b9e0b8a997ab476f50bb2b942b7d7cb799d611750475fce347 0x33cdee43fa76707a8abd8aa47117d9aed9b45d453b902f1edc060de038dc60660e40023b1920fbe4dcd4855c12c8a132e0d831058f271e3477d9cf9fa34d383c45e6 0x408a73df341b744348df71c437ab0042da25fb220264691430e3cee3e1086d3092c42171e465f5ff46e2e0fbf3cdb55b56d78adc78e73928a48b8f50d9db9e142048 _ pr2612_15 (by decide +kernel)

def n2612_17 : ℕ := 0x1778a1df24f31afa924d623e4809ba8108fd1228c57cb18c339f2c864feff0ee8c2ce013daaaecb73ba7f801c6a596a8ea1ad08efd47a345b0986c0eaf8aeb4d0e237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_17 : Nat.Prime n2612_17 :=
  Hex.ECPP.compact_sound _ 0x1778a1df24f31afa924d623e4809ba8108fd1228c57cb18c339f2c864feff0ee8c2ce013daaaecb73ba7f801c6a596a8ea1ad08efd47a345b0986c0eaf68ae370e237 0xe033eab2c0480d4c15ea9e9b73c99d2a2e37939089c257402e5b096f7fab437a98c2f3c6522262ceb24b707c180a1d13a07004f70ded1fe13e724c693d561e2775ab 0xa314d6d046fcb4ce35fdadbeace38aa4d3566e5cb1b83e7b708275b12d7216a057606989a49f8074b04130068d57a76db9c8cf8318eae0436550710234a92b89e341 _ pr2612_16 (by decide +kernel)

def n2612_18 : ℕ := 0xe1bc3fcd8003a6c1b0fd3f47837f70fd9ab2f802bd0662728ae07f7a7e4a531207173f8486be4e2b73cef406985910c42c276beb606041d571a48c72e0603a964f4aee3c0fd3d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_18 : Nat.Prime n2612_18 :=
  Hex.ECPP.compact_sound _ 0x0 0x1fa406bb5a7758e1c593223d5195be4888195335fdcaaac591824d2b40856c1ef4a803e3fe9dadb9e0a5258a07f0da9f48e690144595e27972c98ff10e979348bf342506dc2f6 0x4d06317fc911c21d3b50e5ede1c1e2f744c9be571f739f34c2be1196173c28e19fde23e9009e425753e9cb998cad8cafac24102911a92e27fbc0ae9b1062c85cb366a9b1cf401 _ pr2612_17 (by decide +kernel)

def n2612_19 : ℕ := 0x25d7bf8fc28167e46333eedb0d6ac18e7da6756f721c774d391e897026efc65b18947429950493e899a6812b48ee352c67f58a0c8e1f9868d2bfd7b926cd3b985e7d248df56c2a04772b1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_19 : Nat.Prime n2612_19 :=
  Hex.ECPP.compact_sound _ 0x187d5c19e36ca1e12af5ba594592a2740c8c886546be16eded67a9ae082e670334cc994a53bb3b2bece0f496f2bec9b298379931ddf5f580fe3ee4509aecb74b0d99e1d84116b9488ee94 0x2253b1625daf624fd6f96b789d504ced38ddabc28499bfa7ba1279701032a54dbebcab019be2a25f0fe8903cb3fa2c602a417ec49b7a5e69da23c1abf479274a012ae0bec430483da50ac 0x5c41377d929d612b61540fe93095f9d30c3ddca86df0db5a391d1802ea0cd68621952410327267ad5a0fb86d16bba563a2a4e25b9b5cb1f2730e776385a63227f430dee58dca4125377d _ pr2612_18 (by decide +kernel)

def n2612_20 : ℕ := 0x15af0f93afc38637ad97d1ed24401bc8559f516a4bb2af9c0faaaf60734f83f852a5904f93927afb0e12475cb336afbc42aa89c2c2252fc6015172eee56594a8e805a489e9b6d49c65d40615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_20 : Nat.Prime n2612_20 :=
  Hex.ECPP.compact_sound _ 0x0 0x8e7774f6eecf93e8afb8de8bf5ca2177ab72a33ad791057e48e301da2bd47e08b913b47d4f3350a6db4651fa22c216a0f41affa3468fc66a366be0df28906604f3a30cd95a05b51ecd7b5db 0xf4385fa1d03a65965638d7bad8b50c23cfd3baf3de0595f800ee1e88c4e2186ac4686ce585002efef953d2a28e61aedc1e62e1d7497fec284d7658377ae7da3168589af6ca0fce70c2786e _ pr2612_19 (by decide +kernel)

def n2612_21 : ℕ := 0x56bc3e4ebf0e18deb65f47b491006f21567d45a92ecabe703eaabd81cd3e0fe14a96413e4e48c2e1a5587be538942239cc5c377c697fa95ae76417c1918a09c9b2d931774b28270384e72b0b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_21 : Nat.Prime n2612_21 :=
  Hex.ECPP.compact_sound _ 0x0 0x2959b27311cca112976aa1f386a511cb17f5334330a6c6bb92a70f42b594ff86fc5c6d4344d79b112fd446f068a5932915bc467c4a099c7c4ce863ebc724da841fe6351c39303e47dd536c42 0x44805305eec65a85e0c10f5c49ca59eea5d958be45fa518d0d266badbfd0dc6bd8e9fbfd846aeeba129a3fa36a493f97c5540935bbc6ea8b5cce22937996cec2c963670a4c8398a5feea4c56 _ pr2612_20 (by decide +kernel)

def n2612_22 : ℕ := 0x9d6380913ef52fea91f6b1f6e009f557c2dfec45c694a50c0023ed45533ec2db71cad95ae3d84d9892466235a15311603d8151a8233e7f544e14151c2774c7617228cb517b75d483d494824bc9cf9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_22 : Nat.Prime n2612_22 :=
  Hex.ECPP.compact_sound _ 0x4308e517e2d16b6592ba761c565f0782e32ac20730f966e466d0cb468de100c2538ab6c69554c2697ed19e8826821f575dd6a79f884f66de8aaf1999b73897099b1f508ec03d20361bf44364d56a8 0x404de8fd687c44d98b295d739767975b458ca54b58efeb5b7a21601fd5b9ac99dea7b747b5606de5d29b7ab84af439cc9c2da3764bb669ee45cb4fdd7643caa3ee374ea9cadd8c76a718b18597e1a 0x9c73a556cd209ff3f1f28abe19d5dfce4b2449911caabc1dfa749f92e0e7656930e630c7eb6d7fd010869e3d7c3def20b6a1e117a9704c91184bd2445748ea59ffe38da64bdb435092586f134d824 _ pr2612_21 (by decide +kernel)

def n2612_23 : ℕ := 0x860eca57b27c27cb6d6f4c414d54ef5ccba21f9bf45461c8124e2ede2b876dad5949e3a6340b676142ead1abd4ff8177045876f7993aa93e6509559828c0915af2d01c27878ca877d5e6f71a6e798f4e68ed85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_23 : Nat.Prime n2612_23 :=
  Hex.ECPP.compact_sound _ 0x223d1600000 0x3b4d633c0cbe2d4c87dcff93a472aa97c289d0fbb7a40de20d8bfa2d43a467ed605fd372f8e7e9c4ccbb666df9d14dc330350a2140d9d580fb1510ded39ff4afa783071c2ceb5a57cabd98d43e057978ce589 0x6d2eaecd28061e507b2d42d66affcbae794f057747f757c1bf8505aa4b2a267533810d7d963609a6c10dec7afd00a115b627d9e3e3434c309e06f9490f203db57dd0369ed209138809d697f465fc9d1b50d595 _ pr2612_22 (by decide +kernel)

def n2612_24 : ℕ := 0x1972d7d171d0f9286c405afc4ee7d46a7e7fe122357684e4cb8d81be9be96dcbb57db5765354ecaaeb6e5e6767714ea5fcc46f7604b02578f8c47f5b43e1cf7cd069413d1767bb6dbcdef86ef911c36051b3dea8b2ed9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_24 : Nat.Prime n2612_24 :=
  Hex.ECPP.compact_sound _ 0x139d28e87bc99d5c4c8a3866d53976c5c8d7573abd26f996f8ef066a32c44547f2bb3b825c470b94a9a59926e9e7b4c2e9c29353ece8f759a4f8de22717ee1b2e42841795bfb58995a6413831ead4dc0bfd3e9bb5c24e 0x146faf0b153b16d1f98d984923244869287721f9453906cd41e71dc5905fcb47b3f099167977bc3993a7b4e1943959509c2280e364387bf00f7c5042bb112589eb9d0dbb7fe86d90911dba70b0ab3602f98965cef6ef5 0x17c7e1f975bcb77e5fd6cf9286df0323ab4ec230cbc931ae451762f003f817b3767ae6c13acb26ea968d1424d2da213b076763ac3b4e96798ac51c927a7c6184159ce4c2b00edaea8a0475ef2f9830017090c55ddf042 _ pr2612_23 (by decide +kernel)

def n2612_25 : ℕ := 0x6a90e7bd0c9b1359454d7d008a6ac97df1b77ebf3fe04c7e14608f4e2ce17bc507fe67df7cf39f0bb9de2b3ec3ed80b466a23c6812049d2ce42b00adb918c18aa5be3b11149ab7683b2d0801655da7a28f90c3f1ac840b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_25 : Nat.Prime n2612_25 :=
  Hex.ECPP.compact_sound _ 0x3475c5387f71c4404b0667dcc728d122c666380b0a8bff6ed04977af703f4e17b7042cce24635081a2c9baacee60e168785676cf6ecb182598364ad096c8019c26afa5220b86251e8088d2ec3e660dae7c6594d972410e 0x11cd9ce105c594c2e6c387ebcee1fd9c6718ff328394523f254b498c968020ca3717d0a70505aa2975f449045db03b533642170d8ea2ae198ebd091c7c640d29e141bcd2010766f23a8e9c2fb40247589f6f0078250081 0x25516ee1da31705a964636f59c995a319f65101bcc0c9590c2bfabd76c75852d0332fac74ee149849c73397561ee4f3a6353ad390c8ed1353571bd9f7324dedb15df94fc207af1d259ea99e0f5bf3fc2e2767719829da3 _ pr2612_24 (by decide +kernel)

def n2612_26 : ℕ := 0xbdd21cc8be743a77037206a8f68e36e8568ed9c4a9c78840944bff433ff1a476f63d29061691f34ce313bd090bae2f3d2efa248f6d96c076acf2c05543df9dbfac8861b668a1aa258eb75bdf036992678481aca6befaa941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_26 : Nat.Prime n2612_26 :=
  Hex.ECPP.compact_sound _ 0x19cc57b9f50cd6c10bfc1f082305fb4135ed2b0e9dcbae0fd2099edd3a8fdea1e1d2f8b3f71fe1e4f31ff2664cedf96b83ebc8e5eca37073c176a645936ed2649ff6278a2c8bd4ba06d358bc4934d633a8038b7baaa64640 0x999cbdd5b7cb60bf0421ba62cf9658394896218dab85091346fb19afce588fa48b9e2a509848a3d7b18fd43a1ecac634c71b0ce94d1426c0c63de81553f4afb704105de37e67f4372519cec69b40ccd9f3d84b06ef0fde0e 0xb1291fb774e953fac8326cba3c770699ab3ddaf1a1a1aa7f8e269c570ed86a6454c75259549466d4d4bf5630e5a532cb4162469695ea7a58a3964ad1474593e316aad400a6ef99a9fb78402c7bbedffc802ec64d6e542824 _ pr2612_25 (by decide +kernel)

def n2612_27 : ℕ := 0x589b946fb4e7414a8e1bba1bdf1762a17467aea74d40a41a253979a7e4594c4587f18ca65789211263ffb6bdb4457798c0c9042ae830d21b0e3e795e30d4c985667d28bd5d61df6ed3671065a1798eb195bdc624b9a93c28935
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_27 : Nat.Prime n2612_27 :=
  Hex.ECPP.compact_sound _ 0x49663e8649de45465f8d970e3ca206f4e00971d6c20217f2c7db372e035e880b6d21d83fa8f1a0e44a32eef67949a3d9c592e48ead91d9225acb03a8918998b9c8a6d202029ce88145dcf314c0160f981b1e74390557011912f 0x29e89a17f1cd492acc62051cd751c479bb804afae0112ca5990ecccf46220392f7dfb5b78ce2b5116cd279e49adbf98e70c36d5d3cc47de4d49d4c446321fd88b34e3a42300cb186be074ade1ac0dc1090308d30ad0f9696ec0 0x4d8a3b1b389025335b424ee6e3826ce1dad72c0f8c80db7c6a369294f544820e6312d3dac180d94fcb53fc77c17f60d315341a137e0833c30c7444f50bb6486d6b3c12506a5fb069078d4e995800dfe55cb8bf6c5ba9abf62bd _ pr2612_26 (by decide +kernel)

def n2612_28 : ℕ := 0x37621f3847a7a930943015b8d114800e1994762fb8cc05349ac19e147692c00487bbddeeb619affab14ed4b9ea32af9aaabf68bdd14dc9fbefd81966a809e4b3d114a7416e912bbf38a5d0e6afffd25751785ce8f6820df16bd2b2c3b5b9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_28 : Nat.Prime n2612_28 :=
  Hex.ECPP.compact_sound _ 0x2f71edfe266299191c325cd226903914e6ee62070dca8c5f3603cde8bd81348e02095daa5073cc4b831102b5516ae3e7838151465a1ab72210ab9fcb960a5a89bc29c24572e77587430bb10815b8b59bc307f39ad9e28e522343c8565233 0x14c9b7a0125fc3b43ad3000a9b2c2c0ab61b6754f74c6942dc4fb05bc5c24103a2096f57d531d6497a586b7cef05b1545487f928ec0eb13b886939c71ae336f223519c6fb92a7df4f95ad6df1f25ec5936199060b07355a1c0e080c08403 0x13aaea05c1f7456e9bad105c6801a877f4151467a4886a65b2a0d89bc78fd2ed8f492748cd59253b4c2aac24c53f3e97e389eb432de737e67e96446aba31952edaee5b292afbe6dcb0f22492df5d4bb401c82062306155f04fda16dd0c44 _ pr2612_27 (by decide +kernel)

def n2612_29 : ℕ := 0x3edb64ebf5b844503d48d0c3ab6c273351a316236a8b47487880b392880204cb991d0eab0d16dec124a9ad0e0222cc2122a2bb699086b2d4649661a155d05f10d3b72a8c0b26ea2c198572054c56293ae18af06fcdb47a35c379bfee649d49a6ce11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_29 : Nat.Prime n2612_29 :=
  Hex.ECPP.compact_sound _ 0x58821c61be6e5b08789739448690d24d6e5cf7e62f37a7196630e2da62a134b4ad5b770de7cebb95751de1722bcbb658d4e8f3213b642619bcba9a47713377a7ebae9b379bcd392b42666b69390af0efe3cb52067741aea5cb094ea86e7aaccd9a2 0x19f619c3afff050c440ce2020d946dbe6b6d770f9d5d73e1ecb3090f9d85a1bc2506c0bba66630047b9cf86651a50a179fc944ac9e3f894f3657dfa61a78c069319668cae59b315b3540a0343e2d81a03f98288d30795d5b56aceb97aa10cff5731f 0x171294066cf941abbe1fe30b1fec06fb89e8cc90e84fa6efdd24db83ce98376ef3f91013e846e2e3531f33b480185fa236457e3ebc8f09c387ba92eed7ebd7e904a735a7100486f8a63f3320cb48abd81159c0baad38ed415bc5b0067dd3114576a3 _ pr2612_28 (by decide +kernel)

def n2612_30 : ℕ := 0x1da6799115fe95a961889309eca29a55c3284ff760c806f5fd67a5b4c4cc03c7120fa6e54bc2a3bf578d51b3b59dee0e3958624aaab5cd8471670e8362fb965c318385a3928e690f69232adf09837918f272f3af504c4490a46957659175dce443c0f6f9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_30 : Nat.Prime n2612_30 :=
  Hex.ECPP.compact_sound _ 0xd5191cb1c758bb804c7e0f06c829b03d90e31e2a970fa62d11778aa52dd3cdbfd6ea0644cf97319f74ba7e854df98115ebf9936d1dbcb3b91ce5f6b564e8f118c659487907d4d437af5f77c1610db5a119613cbfbdcbe464d603905bbf6ea3fe9ff1b1b 0x15ccc3edb1ee72d4d33e25c8c90cd7e04e457873251d4a56b207c00297056753fb31ad81f1318f18e90b8b0dde577e81ed16ba8bf81073ad7395e84309278683faa0ce46956cd32c27aef44adce7bbeaf365f0fc162f6178cfbc670d110409f0456f2d02 0x556d9b9cb29de58e1143c5acdbcd018a678b8daf9d2ed455ac4a83a90c1d369cd77e822e50b5c94953673e1345a94c84a77cc4ab1f9b6e960524bac3e6c2dd2f6ba2307bb534a333dffb55a1b0de50c7f6567cc9feb5f830d0e958ffa31f9002dd836be _ pr2612_29 (by decide +kernel)

def n2612_31 : ℕ := 0x60698074bcb8e61917aff4a98b28a09d39a516e72d4ad8e338ca6b5fb7e1825ce51ecdbe120fd20d26424480b2d7fe0271bb067c60a9d66408704d6edeede42016631bc5dbd043ec2c22631d00c967028695f99fd06188462d7e0bc8df33a2edc44b68ac7a3265c5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_31 : Nat.Prime n2612_31 :=
  Hex.ECPP.compact_sound _ 0x2c547033781877e943a7462648ab3b7d21d6c47373918af5bf5095c98404108446359b0ba40ba39c487695f17a26fbabf71a9019d641a750bcddfedbda4ff4d114d05a5660807691abf8efa77135bea505e9b05d4ac000d9ac124130cf19e0d15fad3d3c58356feb 0x29c981e02a1e69708899ca1d185961a1f55f9ebd437770393045c2b278bfb2d66e48722e60bbe7628f9909dfd48e9ad6bba567f82643201801a24355b496793b8a149ab0ac4c6b09b4fbb63e8a7b8834e4eba7b6242865b9005fb61fea7079f52459059873c329fb 0x112dc99ebdd51c974244885fcaa0c05ea380443b4ae37bb6815c3c192b9bfe29ec4bf55f8d6da90d62b444cc4803b91540461db50733f4faddb1e28cdbe7f5e527e5b889e6874d8a25c114aadb29d3df56d9025edf0cf37a568c8e623a257c4b7b36b818ccbd9ba8 _ pr2612_30 (by decide +kernel)

def n2612_32 : ℕ := 0x2290d69db75d70a7f47338ad7a81de4dfb347a1a7d6bb4dad465a48352d372e0c02b1a174db291f01b30ad65f160b695f943ac5580e380945bcd00a95d552b82ba1ab5d5edc541caea83c05d7a37e0c8aec037a767daf8345b983d6e487efadc1b683e43632002e5bdbd2db
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_32 : Nat.Prime n2612_32 :=
  Hex.ECPP.compact_sound _ 0x1e6f2c4962e7d329dc19d5dd14ff37272165f13383a2563dfb117e18ba2beb0413ada6e75540a466d01621a04b1a636d006709d6e203fb23704b8ab75597bc923c974c81ec5d1d97836081f300ea231584470c07487faa9526ed3041be944d812717d4ab0c7353e47f891f3 0xcc66adda3f3ac45bfbad2980e748e4adcb1546e7f48922661b26147920515e3e55aa96136271bcb41f74ec8c5974e4168d4df1a36db5839a168edaf3e435dc223466523f98d6e86d7057894ffb8f048ea129f8a82b16dc8909031b17a0d89a798257e10db75ce221635a9c 0x63be050562c7d1dfd53ac67b36b12c0b5e28d70440ef13816c16ca7b1a8b7c9e7b3de66a0daab6db255f8ec196b56b34801f2ab55acac1a33df47bf5fa01a94d21ad30b0b2a8b16672f5122af7b598c6fb044a99752f9d301cb0c4201447b32e104d30bd66145140900d6 _ pr2612_31 (by decide +kernel)

def n2612_33 : ℕ := 0x8a435a76dd75c29fd1cce2b5ea077937ecd1e869f5aed36b5196920d4b4dcb8300ac685d36ca47c06cc2b597c582da57e50eb156038b94949bf422cccbcc289436c8b8c68159564734c9403e23cc190e0544e67441124fb98daec4cff651cc39f841c58b50466996e3a77f5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_33 : Nat.Prime n2612_33 :=
  Hex.ECPP.compact_sound _ 0x3426490587f900c349094a1140c10c95be0faf420da656494f620a4f384a24c5934f8e28c9eb1a3f947936e6db24a8a650db44d253ae3c2dbf8f3ab73f0fc6112af0d50850acf5e22c3f26218f3c662694db4d50a0488ae01f037eb281dd398be69b4df8c7ec4819e6513a2 0x4369307c0546aaec3135c76abdd292c495e1867060ed8cdddf956f6e7f11fd5dcd2e24b6aef7554413aa59427b1978eaa547fa5761dbd55ca097feb7411893c8dcbf6aefa04a05a3eb20522fe878d8828389bfc65682e8bb2a410ee0ca7049fbc6ef501fe4964a32c2de1fb 0xdd98e901ef08961b92bcf853780b4473efadc6a8dbf9c988389dd1f55692246bca64469b76c33c1dfdb3fd25b504598a0fa20c79aa163a167fe0ae8ad29c138f65b6ea0ed92026285082c9e7d2153bfd97a4c33bbb4a9aacd7c2e5cb46dbe3ec2c550dabe733a30f512fea _ pr2612_32 (by decide +kernel)

def n2612_34 : ℕ := 0x3c7d779400e38525ebc9a32f96634508779bd5ae5b7c7c7ef3b1dfe5d0f20909504b6da8c7f87f642f952f7266693f8674366d95a18cdb8c3bfa558d488f38d3ab86b4f46acd38f49caf01adeebca828b154e1a6fdc1087b120466bb8e5739deb4425cd2bbce8c2d3689e4f49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_34 : Nat.Prime n2612_34 :=
  Hex.ECPP.compact_sound _ 0x383f7badd19d1929d473134c00622b77fa84870236d039d6bec6448d22920e506b617ed35569289408205299511942323f90bd3ec754fcd980ebc9b80e1df8c2f6262ee78bcb2f9464c4e7c282aee9f0a58dd03d248f693d4507286d9efe87fe7a3c35e098fd72d6e4cac2e72 0x2e32ef1b38d6c27be191cd749dbca9acc88ded04a3245e059ff6db806783f35c2ffd694117842d485d63334062af2aef9b5b73885e11da45d250d34cd813cbf3ff173680adfbded182bd4b0f0096d7b4d6c6dddb78fbf5fbbee4f882b5761df1532317c467785101cc62b735f 0x157bc289990b19c11cf34bcc4544f1214b26977f28f971fc299e8af8b56d26f6fda1d2858eb03bc24ef48ac18176c9453e9cb1ad0af4aa87eb08b1c093be5892bb4c986b8b36fe60ab13a9b543e7a4e9b48226aac0a417b81aa52fde791b339b16622e594fe064d60a334eb69 _ pr2612_33 (by decide +kernel)

def n2612_35 : ℕ := 0x1b68da2f106718552ed75df19024fb47d6329cd301746869866c997422adac1838622db07a9c99b9658f997fd667b0c8eca8a9a7cd33d4a37a21c99daf045cf3ec029e1fd66436b5aa1b48e241164ce0d0f23cf71d9e5b5931e6c5ff39a59522befd27c69aa60376f865288fd59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_35 : Nat.Prime n2612_35 :=
  Hex.ECPP.compact_sound _ 0x5e6f29c321e662abf6542331fdd305b54ffacdfeb7c6868bfc62764b0287e095a17517d9723d1c56a74577cbabfe0a1fc1e286f4326d6d940d232d261de15153ef9bfe0f6c9d0538e4344dabbe8f2dd381666807790b7b461eb3667912a7c5ff4d2af735107e3df33dbe8af3a4 0x2cf4f8782e25a39e404f72de5520c6225852ba1a0cfed9edb78263ea1a16261a492f6b9cc4b12e611eca6c9c2904b2f3ede1955b58103764d7830349a405b82e2493bf8c6440db0e1386ed4d4966ec44fed9311965d9cb4e9e717bcc40cebeeda1a8255652d4a4285beef80bab 0xc7948adcebdc813af5e9af75dc08e890f81f4c494db0ab90251c60668e8c9864b19e6d2b1e3fabac65e255baa115c5906e2ce742dbc4634485b54d3d5bd3463e015dcf47ba2beceea28f603bb5eb62cbf67e7e6530e9bda23e30f4b1f01ec36e6533d51874f625efe9a6cd7072 _ pr2612_34 (by decide +kernel)

def n2612_36 : ℕ := 0x3ae344c11d3d7e4702a2b3d4fbaf73dc5630bced55201852b6cd51af82811fbc0922ee29276c7244503283c8a6a2c5cfac725c7e82dd5aa7799019c47c6dddf46d9e2119b109f61da839797b0a43b5601881498a1706e771f70db375e4f0de0585ebdf05b547f80e28c9ec5776e65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_36 : Nat.Prime n2612_36 :=
  Hex.ECPP.compact_sound _ 0x109c10380444f2390cc3b4542d2e29a6a6c806e5b4cf03225792682a21599717aca5e1af2c0dcf955c0afa16b76f4812c7b4971b1c67551a5b3eaec1aa775f5f361c95e6e1ff1891d5b6728b8453456b3bca7a10ca43c7a2286fe6dd22bddd1fc19acf0932fde38626ce854cc722c 0x22ae6a080463d76d47a46d4190dc5a5e06dca404cc25f4c234247af15ab99e9a9627165bad3c3b444a746395b3b63629ac915d8ed8729e8e6e5ed1e35fca392c583f5333aae4e7b79e916b3a44d244db1c13a5b94e0a309e9cef02eeeca23933d154cb248687b0b1cd3dea37f5ba0 0x5b13a76b335b9ac97daddcd989ee794182fb034915f44791cccbcb9adc449e1d0baa288651ba42278ca61d0ed1202d3048f18dbd39768567904eae1832ca658d97f1fe1a7341cbeaa949d96add4376ef3a6200adfba6ac3799da94030df57620c8a2beeecd213400e558ee28b173 _ pr2612_35 (by decide +kernel)

def n2612_37 : ℕ := 0xb0a9ce4357b87ad507e81b7ef30e5b95029236c7ff6048f82467f50e87835f341b68ca7b764556ccf0978b59f3e8516f0557157b88980fc028b3830d901eaf7d61a3de31e93dc377b657913cc9d72937b4c2d72df61d6986836aab3494ecb00e6e1a087655c032005589ac3e355e9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_37 : Nat.Prime n2612_37 :=
  Hex.ECPP.compact_sound _ 0x0 0xa11e78f8fd290eb398b503b8526aae0d9eec18bf3d7c81e886fd90e93459fc2a24a80bbc10d0a97123ae4f9eddf64a1dce06544b98c7bb8efd89641c658f2127a3d320cb4f68edad3e689f484fe8223696a8e64c5d473d73239859809fd345777222405e2f103ba016f393c676f47 0x8ff2ede1e737f60fcc3f6f95e9ab4bea7783ae061effa98fc56dc25460ed8f8ac034358a2bd16114c3c95b22fcadc15989bc77cd5a9c03b972bcc15cc9e3ab5842304f0294c0c03ec665c975d5566b649bd6c8e049835606b7d79299538a33a4bd8f5d4d1e6a896cffaddf669898c _ pr2612_36 (by decide +kernel)

def n2612_38 : ℕ := 0x116117bf9f05b6fb3d249c73115134ffe9de5bc1fb7eb8fc102360c577f296821c2ed726f9bca06f0372f2c489411456501c5a045df9cbb2a19c10bc914170db804aa54d7d1c58f4352ecc19b7e0fb721f7708ffe17c3c9cdd0455f5ae8058b9815752742aef52efe6083d2358dbf72e57c15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_38 : Nat.Prime n2612_38 :=
  Hex.ECPP.compact_sound _ 0x116117bf9f05b6fb3d249c73115134ffe9de5bc1fb7eb8fc102360c577f296821c2ed726f9bca06f0372f2c489411456501c5a045df9cbb2a19c10bc914170db804aa54d7d1c58f4352ecc19b7e0fb721f7708ffe17c3c9cdd0455f5ae8058b9815752742aef52efe6083d2358dbf72e57c14 0x79ef63d89b42a5764bc549196271644ac3fc8979ce296850300d288cb0e4a06badfe387c386dc0f16945475dcb7203c16314fa17220706fefd1086c5f84713af92c221eac442959df3ef8b4ed02a338c6943bca2d2d12ef64428421c752bfc45f2a7ce6aabfa2afbd0e8c375d7d7405ff84e 0xbf27d80884206e5e11374fce4741ee3059a1da5fa9d8f56798d11fd131c8cfc51e719671fb0493ed21e9f68e634d1721f82319cdba06cf6329a30586f4b1dd445b0a9ae94d93484cc35faf13820e6dcb0e6a91ce5fa5bfb9cec94ce0470c6dbbdafc8f081b30b4be141bf48b9e10f50dddfe _ pr2612_37 (by decide +kernel)

def n2612_39 : ℕ := 0x9c69d5bc97336ed52649800b9bdadcff38d139d1d77480dc913e66f137874a92fda5905ec7a1a3e71f0a88e8d349b708d0ff2a274dc82947ae78c01cd23b15ddea523eba298a6c79bd989a211ab213d24f610283bda88e8f000c27c7c9b5ac17b395a088a6511b8b45c1fd6e7d09250963daf61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_39 : Nat.Prime n2612_39 :=
  Hex.ECPP.compact_sound _ 0x64339b4bb4e8b212de00e12353334308e454ab2a35207afe14835e4d8a3b16a26017b880788c90c16b2cf5b76beb6ec8017107100691f50b05564e60f5f7887a9195fb11f896eb56db1b929e7f6b4fb27eea187cd32360615a04dff6e99bd4622ecdaf3f4a28b798909db569d987e14608e8b37 0x83a724a81c9ac8be4580317b625dfb0d995b170052573e55bf586b9e16674d685a26e0d0457e17486f86e3b81bbd4caba027f6a84387d13f2b2f7f6229e9153e4c9093c4249b665dee48856eeda237eda036b0e04e04ef480e1260ddd20c65d46d126cadeb0a8ce99994227e374cb8b433cf2ee 0x1da9648f2a061d1667d6499625dad2268997eb537429bcc2eb7db5910e162209830c1b0e9985077cd291bae1c3781a87afe0cbb1563ebaadaa0b569d262af198610b232a0ad45ca03fe46996449059ade123ad276b92798e6e9154a3c5b54dcd3489804711be3f45f7b65e3f60224344a5d3028 _ pr2612_38 (by decide +kernel)

def n2612_40 : ℕ := 0x57fb883a150cee57e589580687ab1c4f8ff5b0860931887c11b319e7af3c19f2aead2135504aec320175ed02f6d976f4f58f87b61bc097385223d42692f4f945b9c5812b4b2b81c30e5a9f1f6d532f1e864c269f8f8be320130e55ef8aaba43b275877d1f0da359312f8b96755b408207b0f8823d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_40 : Nat.Prime n2612_40 :=
  Hex.ECPP.compact_sound _ 0x2cd3266702a4d77b43820193041750e7aadf1eecc3eda3fabaadca2e5047eb16f5bbda6fed8f37a4d3c5be3fc58f360f3ec2d4791da57a725c2a0479bd9905f22cebfbfde09dde4483a5fcf397a5beb5b79cb19cebe0efe110d25df3964407f8b4e95cc49ded68f99951df163bdfe368dcb3db395 0x4911a3fe2c5e0e932c81f73c436965bd9402c6bfe3574781fa064866c503c05c56a4819debb4977ca2388a1d6a0208f593fe90c37048c064b58d8b3f82766d9a2820be5067c60df37b23cd42f8ba60fafb95ca0a44533d3da47f687df5278425dc3975410078093a30de1378754375b8cd2e0dca2 0x2f8df12033e125e928cc4b4e945e1ccd145385df85823173195e93292797df2c3e03a74a0106aba0e6d98b37ee87beb4503cb15d64bf2901bfe9fdf39324a690fd282d621476680adbd2112c01d9f3700ebbb27da02d0064493cc25e56727376e0088891ebc03d02a011c86a27aeff5b6dafc5c32 _ pr2612_39 (by decide +kernel)

def n2612_41 : ℕ := 0x22b63cbeea4e1a08ad8f2fba9386822b63cbeea4e1a08ad8f2fba9386822b63cbeea4e1a08ad8f2fba9386822b63cbeea4e1a08ad8f2fba9386822aecd1a9d745ae7a90dd5e476016988b3de2b465ba4030d98c04a60634302fd40752f0ac4e3846c12f91b5865cf7d5ef64b13ffeb36779c2be2a059
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_41 : Nat.Prime n2612_41 :=
  Hex.ECPP.compact_sound _ 0x1850e1328dff60629c5e38640c6ef719b71a699dc6fe6ff5975fbb3e54fcfa6494b2f31fc4b202817b2526a7e8c345f26964d2db115ebf58dea3a671b768fe09475df2e807bbafb052cd100c99251733448c24bdd06d1c104d1fb4e4e03229a68cbe10cf1a757581771fb9f326cc886270296ea6fc12 0x16483848fb6f4d603828ca15a1de52a3d61075cfa509369ba0130fbcc3b0e48c8561e3bd48f1656f494c1282ef28bb6b494509658203aecfc6010bb3f6593f843c7f1f13f09ec07d06a266db4a53144bea411cc33129589524a7d3b750ac1d9c6986daf011d3da080c1c10be711c6f61258ac05bc117 0x62f82c2569cede261d28af07076351b7296832b11b81471b47911d781135a1193f65fee01b0668a1b6d2cfe97ba17f552b2e5e3374173f5d18e29d868e005203f0056ec63566708bba70a6115b5394fe61b8c5a6eb645c33c2d8cf5297f09c7a0f0745fe8a23156c9dd54bcc1aaa8c38f7652af4778 _ pr2612_40 (by decide +kernel)

def n2612_42 : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001529c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2612_42 : Nat.Prime n2612_42 :=
  Hex.ECPP.compact_sound _ 0x2e7d939cef0c216c053b82363ecaff65d77bbf85eb1ce7b6a6d691706b7a7f0f648092dbb68fd7f399209e44302909c24627af8c65b65962c3d963e82692391298657a646ac3a36d51fe63247aa591d51cf3ac93a1fda664ddfef98bde8f6aa00456a69f594424036fb54d5ed7f341e00f26ba621a154 0x1754cce263de6240aacb2cf07b44153bb5b04024565f522001ac8f88e4462068b18bb02bbf32123d8d0a1c1d235292adb0be11f7484e5f1e5c07751fb48789355f49e6a74a05c01cf43893526fa26153249d227ba8a9b4190d04f4eddd590117ab2a14df3c976d771fc3ec1344e0649fb5f24dd64843b 0x64a683cc869686625536d5cc3e2e76934e721929b4c89a7582fb61f201a77d2ccc820286ba7efc4a5a797d84d5ca569919fdb3928c116898fbf56daa0e7d611aa915b27d056c4d022f82ea95acc6ce51da96c7c26aae70b7d11667bce2180314b1ce835c9eb1fc9b55105eb8c02d4620e30747e848f _ pr2612_41 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full2612 : represented 2612 := ⟨947,by decide,by decide,pr2612_42⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2859_base : Nat.Prime 0x39ecbaa60ab091 :=
  valid_prime 64 _ (.lucas 17 [(2,4,.small),(3,2,.small),(5,3,.small),(93097,1,.lucas 10 [(2,3,.small),(3,3,.small),(431,1,.small)]),(9729613,1,.lucas 2 [(2,2,.small),(3,3,.small),(90089,1,.lucas 3 [(2,3,.small),(11261,1,.lucas 2 [(2,2,.small),(5,1,.small),(563,1,.small)])])])]) (by decide +kernel)

def n2859_0 : ℕ := 0x12542bd4082bf6560c7df
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2859_0 : Nat.Prime n2859_0 :=
  Hex.ECPP.compact_sound _ 0x0 0x9c7e172cd8200f9e7d4 0x529e76c51d4c14a48891 _ pr2859_base (by decide +kernel)

def n2859_1 : ℕ := 0x141a7406526a7d228a48f3a5f5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2859_1 : Nat.Prime n2859_1 :=
  Hex.ECPP.compact_sound _ 0x0 0x1192f123d3454bbdecd9c1c8d6 0x4932b830d280ce9159260b796 _ pr2859_0 (by decide +kernel)

def n2859_2 : ℕ := 0x58e4f90bf46ee24818d3d27bfa8f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2859_2 : Nat.Prime n2859_2 :=
  Hex.ECPP.compact_sound _ 0x58e4f90bf46ee24816b0011bfa8f 0xb1ecc8b8e4034f1086da5ae7dd 0x52abf8dabdd07d305abb15e01823 _ pr2859_1 (by decide +kernel)

def n2859_3 : ℕ := 0x8ae5c522aded4133e9f6acbbbeea7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2859_3 : Nat.Prime n2859_3 :=
  Hex.ECPP.compact_sound _ 0x8ae5c522aded4133e9d46fa5beea7 0x52d36e0bc432973d6c4b672b6bc10 0x5ca986a315453f5e89f97e240ebf3 _ pr2859_2 (by decide +kernel)

def n2859_4 : ℕ := 0x13cea58d2368a06787ff2348b9304de745f77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2859_4 : Nat.Prime n2859_4 :=
  Hex.ECPP.compact_sound _ 0x12fe441a1ed4eb732889a9cb08155001bc4c9 0x89be2eb20184b9d1955dbe77c1890b41abc1 0xd0da762a98e93fc17c8c3935018155829e7b _ pr2859_3 (by decide +kernel)

def n2859_5 : ℕ := 0x217f52bac29e38c0ff4b1aac434a33b937c07960a03ecf825b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2859_5 : Nat.Prime n2859_5 :=
  Hex.ECPP.compact_sound _ 0x217f52bac29e38c0ff4b1aac434a33b937c0795e7c6d6f825b 0x130fcc2366f9b6b1f7992bb05cfa06387a2c987aaa4ba3988f 0x1ce0a894faf478e6b4cf5de4cebc6a3e42304113630ccbf08f _ pr2859_4 (by decide +kernel)

def n2859_6 : ℕ := 0x4b9a0769bb44cfc0a36aa0ca88dccc0e57aee7368fe3aacb5b72702c43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2859_6 : Nat.Prime n2859_6 :=
  Hex.ECPP.compact_sound _ 0x4b9a0769bb44cfc0a36aa0ca88dccc0e57aee7368fe3aacb5b6f5bc8a0 0x2fdd016200ce3fbd4e512f2c7801466c4750a0ff38760cc29b819219ab 0x1d99445ad99785de7a7b76515cef4018a88e829a6ee97cc5291320093d _ pr2859_5 (by decide +kernel)

def n2859_7 : ℕ := 0x5cf4db2a7b16a3b6c5cdb91c080424928184a4f1d0acd3fdc9df8dac357f35fa5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2859_7 : Nat.Prime n2859_7 :=
  Hex.ECPP.compact_sound _ 0x80dfefa619320fa7caed7faba26984003019341a2fbca1a6905af91be7c0cfe7 0x40fb365116ca6e5d16e50d9c00125bcd13408bbe9ebd9a3bfbc831971be2aef44 0x2afecacfe83cf087a6f2f53aa902e51fdd22c25db2b8b01e34a62619b535526bf _ pr2859_6 (by decide +kernel)

def n2859_8 : ℕ := 0x2a21899fd954ef302017793a7a8999afe73bb971b4ffa907cfe13f80ac879f65d18d85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2859_8 : Nat.Prime n2859_8 :=
  Hex.ECPP.compact_sound _ 0x3c8e1a527fada4b8c3f9ffe2a0642a921b0c78d70122ec93b77fcaaf18424cc8a1b6f 0x10b691f49501f9a4c70a458ffe5a9691c182dc45d5fbf6d0cd51a0e7d42f1d74f97448 0x39973d7c6936c2be2876dc6236e0455e427543157eebf38502cb5e68124673d9bedea _ pr2859_7 (by decide +kernel)

def n2859_9 : ℕ := 0xcc1106aad2d2ef32b77fb3ad727fbe618e8c9f3eaff4660a4b048337fdfad6c7a9463376e48860d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2859_9 : Nat.Prime n2859_9 :=
  Hex.ECPP.compact_sound _ 0xcc1106aad2d2ef32b77fb3ad727fbe618e8c9f3eaff4660a4b048337fdfad6c7a946336a428860d 0x9247c1bcd4e18067d9dcc7b643c8a740327fdd544acf5bde8a47bb9d79cce1bfc014472e14aa951 0xde06cd8f15b438999a620abdcf94b9b596d4a632819ec8818cd22785fba0ecd237e4f83d806630 _ pr2859_8 (by decide +kernel)

def n2859_10 : ℕ := 0x20d61d069e3233276c34607b8c3b83e77596d1e3326dc90dcc17dc0fc54287315ead695fa6c6440284e5f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2859_10 : Nat.Prime n2859_10 :=
  Hex.ECPP.compact_sound _ 0x20d61d069e3233276c34607b8c3b83e77596d1e3326dc90dcc17dc0fc54287315ead695fa6c6376084e5f 0x1ed1a9114d3bcc48f318fdc16555d3a02fe1ecbba53a167c64004c6125dd5cd337d867d2c54ad1e45879 0x1e59786c18521b3f43449f49b6148fb156c396dad16f9b5f4f761ff476a0d98cb19841759c2d72567bd33 _ pr2859_9 (by decide +kernel)

def n2859_11 : ℕ := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000002fa063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr2859_11 : Nat.Prime n2859_11 :=
  Hex.ECPP.compact_sound _ 0x114be4ac3351f8cb6532e76273cb02bd71b7d1cac43d52360c19b9aeef624227e2f7b1aa2f915e937f187bde8e5 0x1948f69972612df825597002da3003dd86179298d1d44023c79f7d863417baef4fdec9ba368bb018381dadb194e 0x1536b564a833f4c5da53a257f0c5716727465eaac6f31d4bf93458468d0c8545ab8b53655c962a6400187fb5bd4 _ pr2859_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full2859 : represented 2859 := ⟨361,by decide,by decide,pr2859_11⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3371_base : Nat.Prime 0x16203687bbdc407f51 :=
  valid_prime 64 _ (.lucas 5 [(2,4,.small),(3,2,.small),(113,1,.small),(227,1,.small),(110497522708799,1,.lucas 7 [(2,1,.small),(55248761354399,1,.lucas 7 [(2,1,.small),(17,1,.small),(269,1,.small),(6040756763,1,.lucas 2 [(2,1,.small),(3020378381,1,.lucas 2 [(2,2,.small),(5,1,.small),(251,1,.small),(601669,1,.lucas 2 [(2,2,.small),(3,5,.small),(619,1,.small)])])])])])]) (by decide +kernel)

def n3371_0 : ℕ := 0x20000000000000000000000050cf0d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3371_0 : Nat.Prime n3371_0 :=
  Hex.ECPP.compact_sound _ 0x146bad983b960289d1f01a9c91bc04 0x1a01e1da3a92a8f747f53fe3b4e3a9 0x865018e5e22399b6b2c6e27cb5452 _ pr3371_base (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full3371 : represented 3371 := ⟨117,by decide,by decide,pr3371_0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3531_base : Nat.Prime 0x65b3af19978d :=
  valid_prime 64 _ (.lucas 2 [(2,2,.small),(3,1,.small),(66383,1,.lucas 5 [(2,1,.small),(33191,1,.lucas 7 [(2,1,.small),(5,1,.small),(3319,1,.small)])]),(140375311,1,.lucas 3 [(2,1,.small),(3,1,.small),(5,1,.small),(4679177,1,.lucas 3 [(2,3,.small),(584897,1,.lucas 3 [(2,6,.small),(13,1,.small),(19,1,.small),(37,1,.small)])])])]) (by decide +kernel)

def n3531_0 : ℕ := 0x68e9ed813e15be6423e6d9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3531_0 : Nat.Prime n3531_0 :=
  Hex.ECPP.compact_sound _ 0x0 0x7b086eb4c54492b65c9c4 0x17c87c966fb57a696ba32 _ pr3531_base (by decide +kernel)

def n3531_1 : ℕ := 0x6b7168abe74552632d7bc66e0bf71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3531_1 : Nat.Prime n3531_1 :=
  Hex.ECPP.compact_sound _ 0x0 0x19321e2338a80ec145d85606ab62b 0x5afa15913bafd2aa98df86806f624 _ pr3531_0 (by decide +kernel)

def n3531_2 : ℕ := 0x8cfe224b14cc87ce816422ae573f8ab7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3531_2 : Nat.Prime n3531_2 :=
  Hex.ECPP.compact_sound _ 0x48b27a302e605aeba5a6862e9cd9cb89 0x194cba7aa765811585d112c0a900d27e 0x3c58c4d1e2fa3c2d68d0041c913cdfd _ pr3531_1 (by decide +kernel)

def n3531_3 : ℕ := 0x81c0c48141073c5db24f4dddd3349d5ae1e28d454b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3531_3 : Nat.Prime n3531_3 :=
  Hex.ECPP.compact_sound _ 0x81c0c48141073c5db24f4dd00f74a60d0814ed454b 0x61faf886460e1b9b3075a6840ddacd5e4dd2f3e02b 0x53fcd0a576b68c7b8d9061b964c7f99770056ad0eb _ pr3531_2 (by decide +kernel)

def n3531_4 : ℕ := 0x259c7d61e6b651c1399f4580b5f1c8a6b2f40e4b64f195d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3531_4 : Nat.Prime n3531_4 :=
  Hex.ECPP.compact_sound _ 0x259c7d61e6b651c1399f4580b5f0ec6ab37f30ae8af195d 0xe86765b091925ae47a59cd0ad4c90056e10b87ef10c2ab 0x6b4e35baa012ac6a45382b7b2d35c54697103de548bcd8 _ pr3531_3 (by decide +kernel)

def n3531_5 : ℕ := 0x149afd2cef68a528ad60a4d9d07cd015d78e4d6ed8034395416a31985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3531_5 : Nat.Prime n3531_5 :=
  Hex.ECPP.compact_sound _ 0x0 0xcf7e3dd3ce029dce7b28829f2d16a267f3f3a4524a25ab8821ea734e 0x4e985a6019ff81bf93333e4058c21cf089006760286c24cf21ea7388 _ pr3531_4 (by decide +kernel)

def n3531_6 : ℕ := 0xdc32016120a3946f2042b3a46024c9f55f68f483171778ff633afbea4575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3531_6 : Nat.Prime n3531_6 :=
  Hex.ECPP.compact_sound _ 0x0 0xccac56a944c0a7bae5b53c26b8158f5bd874f06c5fafe058518f22046c35 0x1cc7dc4b85429c2c12fd245900cc8c49eb8dd629cbc2a431b87c846821c9 _ pr3531_5 (by decide +kernel)

def n3531_7 : ℕ := 0x716fae4c88f7c1050901fa9883db8e65fb14044e8b4438c0d32aac533a215f19c5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3531_7 : Nat.Prime n3531_7 :=
  Hex.ECPP.compact_sound _ 0x0 0x56d438c6c00afae908cb62f538e6ed01666b4b2e544881e673f6eef33aeaa2bc08 0x27484bc5c697f144a0a6e885de91c52490503c7284e51b90a9b35afc686c9e2ec5 _ pr3531_6 (by decide +kernel)

def n3531_8 : ℕ := 0x1a3ce914064905e41a443c3155ef85ea33f3fa922a3fbe2879f57ee9cd3abc3a1f2f5b7b6b6d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3531_8 : Nat.Prime n3531_8 :=
  Hex.ECPP.compact_sound _ 0x0 0x78f73ccbb32cbb6a5eda0b23fc06c75bad3a9648c0446bbb12eedd8ac1d8c85a963449c99a5 0x8bb4316593b98ddce35490be42710de5931ceb5ec0436a331ed07252dca337963954069ec7f _ pr3531_7 (by decide +kernel)

def n3531_9 : ℕ := 0xc54ddcebf6ab8a6ea38cf16b36aa24d1832142544bb547852b3e23d58334e49e7121502ccac080c45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3531_9 : Nat.Prime n3531_9 :=
  Hex.ECPP.compact_sound _ 0xc54ddcebf6ab8a6ea38cf16b36aa24d1832142544bb547852b3e23d58334e49e7121502cca8f3a8a2 0xc520387f0b98a3aaab77cd7ff7c8c13cd1a0fb895efe054490a0835955bffd44d31a979265c26b073 0x16a235092d713d4c4167d13b55b7755cb6407c97e1669f0cb286d2fbd16852a0dd34a6ab05c43a54b _ pr3531_8 (by decide +kernel)

def n3531_10 : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000004d6b29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3531_10 : Nat.Prime n3531_10 :=
  Hex.ECPP.compact_sound _ 0x0 0x262a9e2379e72f22d9bd0cfa2dc47de0ede2041daf133c3f715853d0cfc47e3db95e59c623f075621941012 0x1eff7ff186d1f9e8d6287d53df372336ba166341700bf98cb453550591b91695569b474eecbb746a4b56a6f _ pr3531_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full3531 : represented 3531 := ⟨346,by decide,by decide,pr3531_10⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_base : Nat.Prime 0x50ea8ca1a5c48d9 :=
  valid_prime 64 _ (.lucas 14 [(2,3,.small),(3,1,.small),(5,2,.small),(11,2,.small),(40583,1,.lucas 5 [(2,1,.small),(103,1,.small),(197,1,.small)]),(123684287,1,.lucas 5 [(2,1,.small),(11,1,.small),(157,1,.small),(35809,1,.lucas 13 [(2,5,.small),(3,1,.small),(373,1,.small)])])]) (by decide +kernel)

def n3647_0 : ℕ := 0x2fbde9dd95f26205152471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_0 : Nat.Prime n3647_0 :=
  Hex.ECPP.compact_sound _ 0x0 0x116188b9d4fa0ebb9945a4 0x64e61bd7bedb544df13df _ pr3647_base (by decide +kernel)

def n3647_1 : ℕ := 0x1731ec3061a896a54955c65c93a5f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_1 : Nat.Prime n3647_1 :=
  Hex.ECPP.compact_sound _ 0x0 0x5f684d4d50e295348744b8caf523 0x13ad91269020b6ed32e88826f57a9 _ pr3647_0 (by decide +kernel)

def n3647_2 : ℕ := 0x148e089c09742f777fbbefe8b65a47a0082031055d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_2 : Nat.Prime n3647_2 :=
  Hex.ECPP.compact_sound _ 0x0 0x104c261ac940e955020e0983978afec482aafcd78d 0x139f121388dbbf1bf7aff9fa7e8c974d577f33fc41 _ pr3647_1 (by decide +kernel)

def n3647_3 : ℕ := 0xc868d3f15c2ccecd1d68658f89cbab2f7a5cfdad51f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_3 : Nat.Prime n3647_3 :=
  Hex.ECPP.compact_sound _ 0x0 0x8c6ebe6fc0dbde7a2cd61a174355e2eb674d5e975a5 0x2cf321d1792cef83a13055a5192ed6b4289e8b86438 _ pr3647_2 (by decide +kernel)

def n3647_4 : ℕ := 0x209e1e2f2845cfae2e8b58c7820de74eade5cb0ce5a996cb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_4 : Nat.Prime n3647_4 :=
  Hex.ECPP.compact_sound _ 0x0 0x10d24580492e25fc35258048e5655534b7be222e8142ac2 0xcfa67f240f950509aece73ccfb67aae580b4f05a11c756d _ pr3647_3 (by decide +kernel)

def n3647_5 : ℕ := 0x44e188a3fbdef4e3c8007aba497f083e0997ec14918e68ab13d7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_5 : Nat.Prime n3647_5 :=
  Hex.ECPP.compact_sound _ 0x423565a1d2211f8bb733a81ca17e58e7280b8483a11a24789b41 0x21a914eeb80df00852bbdb2ee439e38e1a55d84d711d6632fa8f 0xd5296b799b93da902d97f07bce2894312385ee9daa9b636a531 _ pr3647_4 (by decide +kernel)

def n3647_6 : ℕ := 0x42b62e4651c03f4d5b83f6dccb8ae11d9cb88d65e8cf988ef3222cd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_6 : Nat.Prime n3647_6 :=
  Hex.ECPP.compact_sound _ 0x0 0x7ec4f4f372092b03f4ef320ce774ed9db2e7ef8c38d5d8be12845d 0x233ca8e449d8e11594ca7d618c663aa240acf7c1af9f258862b1325 _ pr3647_5 (by decide +kernel)

def n3647_7 : ℕ := 0x28d272af632641ce7503fc7cd7f1613d5cd78a85b8ef34d94b97b80b4116039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_7 : Nat.Prime n3647_7 :=
  Hex.ECPP.compact_sound _ 0x26a80cbc36bdbb4fb5eea3ec6acbd2cdba3de7f84016b8e4c21cddf2671c78b 0x181043a7edff660e10f46b898be398220f901d211fd59ecbca5d61be8c3f97a 0x1e23c2580d54196e43815d9029cb8ed5c24f7c9be085cccdd8459963f43151b _ pr3647_6 (by decide +kernel)

def n3647_8 : ℕ := 0x239736f82446e1a2bc9adfe1a2678e3ac2aa32e711a9863643bbcaace32d2e5296c5d5c99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_8 : Nat.Prime n3647_8 :=
  Hex.ECPP.compact_sound _ 0xf6f8ab483a206e39c4108f84806364697be042676b2c40c57f262be75394c62eed371be6 0x1f896fb92e8b0042892a930053d961d92380fdeabd0885076148691a4263f39a65393811c 0x22dc4609740092fde5b2362c3f17ca26e46ebbbcefdd10c0ce63289a63d55c75570c79d11 _ pr3647_7 (by decide +kernel)

def n3647_9 : ℕ := 0x298538aae27d18966a9d25254c8c9997cc5e351f6dc27ef9edae18ea193e0406a4fa41bc2c75dce73151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_9 : Nat.Prime n3647_9 :=
  Hex.ECPP.compact_sound _ 0x0 0x1495f40b73af9855a68073c7f49b811e799bf817238bd5eaf03720bbbd02b0dd7d2c65a211b20fd6365e 0x6895f48c92ec794d729532d93de30a9eb96dc78ed43b4f3ea233f6c181ebcb7bd743fe587786a21c1b _ pr3647_8 (by decide +kernel)

def n3647_10 : ℕ := 0x2eb5dfc03eccbba937f0c9c9f61e2ccac5e9fbc35b869f264c2e8a203a82768d01693a5f723cc8ace53a5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_10 : Nat.Prime n3647_10 :=
  Hex.ECPP.compact_sound _ 0x20b9b682fd7a3f062aa4de812a4868c610023a5fe14e6cafcf3f0157841324bd3a3e923d38c29ba3e90ea 0x29e44ea3ff025590b3b11a955cbc2c01f5a646ec29978b7a22be147415e849fbbfc5ef5e8934d004f5714 0x9eaed79236ec5c909fd2142cfee560e7af1023f8cd3a21414c6e14545dfe954ad16e1e5de6e61b85fb8b _ pr3647_9 (by decide +kernel)

def n3647_11 : ℕ := 0x1dec8357283b283867d6414561ab54b1e6c9e54926a3d2cb279ebc365f7325035912ff3937a3fad7a93f923
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_11 : Nat.Prime n3647_11 :=
  Hex.ECPP.compact_sound _ 0x1434eee69d332275cc7254d7fefd94645a2bd9af96118c43c6f20a41f6755a52c87edf891ab5d7c878f27b1 0x29d725276e28ae524da1088aad64b8a699c6a23f23bd55d54cd42e6aca24fbceb0440fecb5f8c17d2b8a28 0x19739c60e4a4daddf916a3b6a50f3c1e3b6e22b83e5ce1830058c2b079d75ab34d25ffeab572eb1fba89a60 _ pr3647_10 (by decide +kernel)

def n3647_12 : ℕ := 0x2720150057981385ce8b81efec87eb7ff8fb348ddf4da75b1b3dd790690faa889cb7d0d4d00fcd10667cc129063ccd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_12 : Nat.Prime n3647_12 :=
  Hex.ECPP.compact_sound _ 0x12dbc9ba4d5c839f0eee5bc4dc1c97dd8bd0f5154ca30b6fe70f17708b9d81c7487f51b3db5fe14ca774f004abf74b 0x1d7b7b34472f02245c15fed9baab37abfab9fdb96c762c7e50f2c9d7d9ea9b6be26157a68fe3260febb98294941a48 0x909130b6e5122772de53d494e4e01784e41ee389d60755a7141e87acc6d6351defcb8eec2104d0556e3c0dab4c095 _ pr3647_11 (by decide +kernel)

def n3647_13 : ℕ := 0x213b8ff1690f2499e04b50d188423f104d0330f3473c207efb748c1a7ab121a0ed5a17a5c391bbe40048e349a8a0436be192d9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_13 : Nat.Prime n3647_13 :=
  Hex.ECPP.compact_sound _ 0x1ef59517c16984a0f557f6d7e3dcde46250ecdba463f42adb199183af36d4b60d5b1941de6b99fe089ed2467408fed12225457 0x1946b9a0665836918f33fea103a84bc5b293ed56601adb7c9996f68eff048e18c4b83a4cdb665f7875da6c176b2ea160f92b34 0x135a85d623fcaba623eb34a6cfacf802d3e27530b561cf678517fdb19fa670191c360b4d9813bc49d90afbd0af46d6764253ab _ pr3647_12 (by decide +kernel)

def n3647_14 : ℕ := 0xef8269323c58fb8ab194ebbb7e506dcd53ba9c0d88e6b061cc798d6170570a3fab2c06a604d823eebebb6b37672ede6c69101ada9869d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_14 : Nat.Prime n3647_14 :=
  Hex.ECPP.compact_sound _ 0x14cb80ec1bd6020006e6c2e67a2869583248acebd356e23a4a81964a8de1a432a526aa87db82cccda20e9f9e70786becd3c38d3f6fd83 0x92faafd52d2f9465c6e76609c6afb1e01680b25a4443893b42b90c876ca3a224a8c6273b670e7318843459ca6cebfbf51dead5cb265ec 0x3a8922bb4f5cfd54e8e945fe411e2fa35ada885d6426e3c2a3b852b6fb8ba3fece9b5e8525389d2487deae0296a4f477b60718701d028 _ pr3647_13 (by decide +kernel)

def n3647_15 : ℕ := 0x9e71c6ca63bddc74dfb1418a6fda2de49f137fcc0499662185508e7fb69c515407780475c6ae99056912beee9586be6be848ed210eee1de01fd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_15 : Nat.Prime n3647_15 :=
  Hex.ECPP.compact_sound _ 0x1 0x1de023041c07c94741dd417424af8a3cc6d3d2fd41d2609a4ef6538b93b245b6c94974975423401094e05973a3e6201ca85af2cd880a292d67c 0x7448e62c0d62448dd07d49de76b30345aa633807c06feca45f3cebb1311d1d05ef6ec49afe05d8482f9fc2a7b912d513b1a7ea96ea7e4270a03 _ pr3647_14 (by decide +kernel)

def n3647_16 : ℕ := 0x21f7e0602fb61a1d465cde4f0fcec44abd628c2bdb146af73bb6af2cbd43dd9c7ab597d3d7288f585ecacd0d68c7bc15cd53013e2436547f3031c69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_16 : Nat.Prime n3647_16 :=
  Hex.ECPP.compact_sound _ 0x361ddf01cc6e29bceddb85d52efe17df6b9a230a077b8d12716acd089588d31304c8f6c80ce48fa5f71c52b8818761cf1d42b2b71d9ae2cb715813 0xff742d148d765cc9d76a0446aad60f66daad75ff80b78ab104df395183bcaa13ab06e3ea13e64b6984857be9af756b41ce0ca7365d82ab927d2ae9 0x1ca510718711d5cfccb0f2e7eae1aef46d4fc110f04e9ffa072b0f1beb9d5d935be7693accc17ad43c339bc28b156e9ecbbf4eecb16809df7921560 _ pr3647_15 (by decide +kernel)

def n3647_17 : ℕ := 0xc9af7701932e8e95d268d9fe4c73ef8bb23735b65a1d870b875e9e5851833de3a3fcd661605e653cabd14019311567a7a2e5f0b1ac0d304ecafd045b7f2d9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_17 : Nat.Prime n3647_17 :=
  Hex.ECPP.compact_sound _ 0x6af0414f9f8fa86f6af73efdda44a956fc59b1a3e3ffe270a349bb981c62848cd4a623b7797eed3746a39ba67c51808c8698add7da8cd925f3d5df738a528 0x95707f36388e05cf9fe4050af02af4e6da29203e4a56bb29681549e7ea28315e9b12607b572b0663f001bdf39795f22158c0afa303456635a185c88079eee 0x25fb586933c1cd421a48524d56d0ee818ac78d2cb5e234eb32acdb16cad5c6c2cff3947841347137b895dcc71a44f1dc3ca8b07aad111436779c896768829 _ pr3647_16 (by decide +kernel)

def n3647_18 : ℕ := 0x472c642f29e25528f4c776fc04632c1876bfbbbeb3eabef7dc4bdabe452961243c99a23a3b95a39247ba56119e572e84624de2fd31c2cecc1300989cb2433a959efa7561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_18 : Nat.Prime n3647_18 :=
  Hex.ECPP.compact_sound _ 0x2c9938a867ad825342e2b67990356dcf9b32f25b1a26e4db2fa33a1121afc44803eb83009b43acb140b0a5d94370161c577f567c78526a2d01890c98acbc75a7cea21ebc 0x773753105f7f70835cb5e736f2d5ffc08eb4225bc61d158aad24a63a1f880c26dd55e9be18c8a9fa6a6732532084a05d50e3a2b583d9cc142ff0e45da9d81569890ddb 0x22338bcab5428d7cc421f5db0b4943d8a9aba61c444b599a01895fae02ca7f945366e71ca3e57072e2f0794eafb7003f249e09bbbee94e773ce00216aae442e3ebf1bf5c _ pr3647_17 (by decide +kernel)

def n3647_19 : ℕ := 0x11b53896bf396588b02b20af9e8231ca7feaeee0a7ccc2866443701ec4ee76210353083082a93fbcd8a70006517389aba79ae08a08e92d1673640a74bfeacad708e0ccc793a5d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_19 : Nat.Prime n3647_19 :=
  Hex.ECPP.compact_sound _ 0x116abcbd5a3c0a7b3d47f5593b85c482eb55359a7a41f55ff5ad9b7d5a1195f3961f99562aefbb343648d726a4d5b0f90f2ff99b48ce41de2b5f4a11623319b0f676440ad2156 0x176a8d42d7faa953ceaf7d362a8f475a890aac389cfb83049763ef294ae8c59fe4e373fc50a4e13d1fec8d2b99ebcf288598474d5e2b56c1715ef58ea3289912c5c828a97e6b 0x5bdda3e4ef40f9e6d4ffca88db7c7a94240029bab6e6ac2fc524d5749618f703b1ed6520242448d77b04b9f6d66381c40d259ddfce70b9d0900dde831c885e4a347d6e7f74ea _ pr3647_18 (by decide +kernel)

def n3647_20 : ℕ := 0x1708ba9c16bda912cd281984712f5ac4686498ba3a455908d06bb8d8062a2fa8f15301a7b718657d79824c2e7bd03101ca032bfd3628939893a7e090fcf00e8d6b019ed769cb365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_20 : Nat.Prime n3647_20 :=
  Hex.ECPP.compact_sound _ 0x1708ba9c16bda912cd281984712f5ac4686498ba3a455908d06bb8d8062a2fa8f15301a7b718657d79824c2e7bd03101ca032bfd3628939893a7e090fcef32516b8cc13a8fcb365 0xaaa8237206529b4a8199e3c810e0472d241de3e9827428434bf8df0254ffd2fa8861bf1a875b9a06e0b7aa9b096e3d1d553597ebd9530a22f3f7dd155f6a2b004cae5af0193761 0x60e9d5fc5421d4bc0b7ca3afaad11e5b6aca6ecc5e4d0331e3aa424356229259b79424051482b880a5f287a96143dd55a67e218245af55c009b273a823d7a219caea69f3d4299e _ pr3647_19 (by decide +kernel)

def n3647_21 : ℕ := 0x2233d61705445ead0ae12ae3c89070a6e3825f4785c638d43679f3d7c4276404bb5560d528429b7f69500b4aed7a5f634bd705cd49aa7071d3ff6879587ddf221cb935724d6d6205b3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_21 : Nat.Prime n3647_21 :=
  Hex.ECPP.compact_sound _ 0x96b7cb2be8b0202308811e6365d027355d3f82dc9635b818bea7802382a1a6b110242af8a957099f5366841cbda7a24bf62f8eb30e0b09a371c2e053a6141f548041cb399006ed1a5 0x3bad1d6577f84ddc1b7c0b43dc28ab31ee076459ea84bd7f924a4858b913e2cddc2529207602439d061dbb770be3ddec2518ef6222ea9451dbe1eb76496fa120a1a4de5ba083cbd6a 0x11a21a71e99c2e037810bea1e897ede79fbf16b0eb472ac328d3006a3b9bac3e86f2fb451486a709f1acdd5023c018accc8a056f3e9af5f6639ba20404a6bb6ae8865bc841e7bb0fb _ pr3647_20 (by decide +kernel)

def n3647_22 : ℕ := 0x24e2902f4b5c42bdf86688a05d8eee194caac4ef353d0b0a40c0ec05a09dbd99ef525dcb4b2b19c779e00dfca9e1bb220590cd91cd13c89997fba944bc14ae5376100d66cff5d5a77318ffd53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_22 : Nat.Prime n3647_22 :=
  Hex.ECPP.compact_sound _ 0x10a69ed26a30468d2c351d3d611a983634e3c31d5ef0556cc7d5520c88777c637823739627786682a947dea70b8a0ff91c8f62107c19eb6cb401016e3f855e097c34a7ad62c0d63fb6b77fe5f 0x1a5c6f9fde335b69d465d7205852b47b3ab926dcc18c50ab0c188c1fe2945bf63f4bb5ad56059dab214348b4f71f7a5026637d0320dd9dc6223452c3b9089698643f48631d87026bb66b27ea6 0xbbc73a8e6890bc911d6ea34e1ff023e3253d10d20b0537740ae5172eac0d49388ba63a2dd1fe2cc2182f66ac96af9ecf568df693e12241d419d4ef726ab79f5f6ad74778b717e1d2cfa784bf _ pr3647_21 (by decide +kernel)

def n3647_23 : ℕ := 0x1552d5f9fc9268a683b7e1904d009cd616e6f637fad31edde08f5473bdaa3da72285edc07e8734e9c257cf5d73b2f1cf789fdfb4050ad5f394e29c34d09d182e80c7c912077998e2bb881a42af9f580b3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_23 : Nat.Prime n3647_23 :=
  Hex.ECPP.compact_sound _ 0x1552d5f9fc9268a683b7e1904d009cd616e6f637fad31edde08f5473bdaa3da72285edc07e8734e9c257cf5d73b2f1cf789fdfb4050ad5f394e29c34d09d182e80c7c912077998e2bb881a42af6e11d10 0xcbac4aff1953242a4aa643f3504f1c8403b8aaaee313805cc8af7a8ab96f5d99c61d4896a46e2029142a4ebba0e8d6ab84d56d4f46eb9d8d6448b636330df5e72c670b542963884f90521bbc61f31da5 0x1803db044f3a269f1afab8124a0897530d01d023da44fd62c15e9cdc83d9aebf27be78f463d5a53bb0abf76e269cca16f5f4ec6a1f458d74aba77a56a0e71ea3a4f350d6125511747af98ebd02308588 _ pr3647_22 (by decide +kernel)

def n3647_24 : ℕ := 0x83f08bfacac9e7864f01c3acdc73ca6cadb5137a5ffa4efcdd76da8c258d5d7a259caf170ee497664e3bd6769cc4e87032513cd21684f4a38b18563a79b92f76cf780a22e9382092b4d8bea280c9c9e3d5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_24 : Nat.Prime n3647_24 :=
  Hex.ECPP.compact_sound _ 0x7523c0991df8e6e5e2bb93e743b8273050c80bde66b86822f73e1b2c297d80663f8a3a3f1b03382088aff9cb605d26327f117181e87ff368119656c514e383b3fe291e73bfbf6164f9cd6b975c80bc70d7 0x55212b72717111f50e04600cd24527bb9388b92a9bb38f9521f9d370d52e4247c748d96feddba604931f7ab9c3355dd9059841f897846e27eedc6a9c7dc450605c494bca4cc176f6172ff5f91bdddd91f4 0x41b11d48456c8a30743c2dc45c84bbc9835145465c374af856b92e3b251c334a2bd875dc2b4b32a1120599e93ee6d33606f3e33a2050db41b36b2800606152519a076929dca3ff9748661e515592929ac4 _ pr3647_23 (by decide +kernel)

def n3647_25 : ℕ := 0x94937788bebf1bd62e2c7589afc0cb22a157b1c81acb10cb22a6ddfac47c99b7f4d280b831ad518c58ef06d120ba1c641589f71cb25c1d499d81d4eff28141dbaebc1d02665ab833c4971f99eb52ea5dcb7c0499493
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_25 : Nat.Prime n3647_25 :=
  Hex.ECPP.compact_sound _ 0x550b0688888c13c450e48ea4676f21672f697d4a0df682d475f5f4be56035962ce2adf0f000c623ef6447d6bd7d0c79ed7eaceb43349f86dd1e3c9491db83a0ccae14efb9e1c12899c02f1490bd4f40513dfb7af64e 0x265357691261675ef84d730f55df32a5a5a4de4053c03e590b7b2cd9388341b06333130d723cc0b063f4486fe24c5d0146190485d23f2c35949224647c2e0ea7ac2d71c3c94e9140abdfb08a00debab17d9860d1bac 0x4ab73ab515b8d2f3e4ff351b5a0485a27965630987ae5f83e0743f2746613b2359f1d207041fb06e7464e4c4f5517b21d86fc809bd21e5975e865973c010e852ec0036aff1d53197197c1ac49680b5857a634d2cbda _ pr3647_24 (by decide +kernel)

def n3647_26 : ℕ := 0x568eb94f66400e1392fe5ea9aaa7ed57b8c6bace77bbf55497bbfeaa2ba026fdaf5cf2854ed0dcd6277fa095f06df0bc00b44d838f46d784918e39232847673cb8ac4e96b83194d03d86644ec37c8a6a6ce51b4c605ff01
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_26 : Nat.Prime n3647_26 :=
  Hex.ECPP.compact_sound _ 0x55ef38c489ddb39f177ea77dbc192c8ee519c45d280a9f9061f7be332e182fbd957268453ce5684880884b781c11581506a6e1f83af014a7b2bdfe16db2f15e239e0630cbfc5e17425fd3a7b7192f0676d9942b244deb26 0x51538b8f4f1f76c691859fcea6a43ebff14f43444cd817a4f71fa381f1bdf875ce35cba70118aa2c678e00ad81358c9fc44cdab2ceb041f847a59840b2d64a23f62bb743f0df2c773dd942fb4cdd4a12137f07b96959fb6 0x4b69160b9292a2bc05636585523e7c1b3a391a991933b924a9375b48c71e5328184f5a6232d7625e94d8cd32dbfa2d0a857bfc67217857712ed89db0990c9f390183db6362515d9c16e584476433e8a7a3470ab3ee9d9cf _ pr3647_25 (by decide +kernel)

def n3647_27 : ℕ := 0x2b475ca7b3200709c97f2f54d553f6abdc635d673bddfaaa4bddff5515d0137ed7ae7942a7686e6b13bfd04bb08971c4f9cc69a82203091a848b061145d611273656b1e603900f41ab1fedb20eeaeded53ec82dc24c739ed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_27 : Nat.Prime n3647_27 :=
  Hex.ECPP.compact_sound _ 0x2b475ca7b3200709c97f2f54d553f6abdc635d673bddfaaa4bddff5515d0137ed7ae7942a7686e6b13bfd04bb08971c4f9cc69a82203091a848b061145d611273656b1e603900f41ab1fedb20eeaeded53ec82dc24c739ec 0x2668e5b897d578ca4b16b48f964807cac773dba5af0dbc5b86dfbc7e7ad94659bc3af94ed07ed245510119e2904ef31b0846f497b99708f424746e7d88285cd5d0ff543fdcb9b0f0018262304ab43385ac3adaed33beea09 0x343349345a98c55ddf7598ef76cd54489483b614ba6c3fcff9f4ced80cfd043ce362a58843cd844690149a529296b51f960be787dfad902eed7555070f7101eff145634df6774365842f2861c6e7b8e82db9d4a80f0130b _ pr3647_26 (by decide +kernel)

def n3647_28 : ℕ := 0x129827f9f900a9a61f7749d8e5ab9401f4af1cf84383ae1b3c9a801c916026f04630710f3826e938b73b30411562d013732e9fb96e3688c64fecb86c08e88a1050e8cab4a6c1095e64639927aa07491801ba84796fb75f16a27b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_28 : Nat.Prime n3647_28 :=
  Hex.ECPP.compact_sound _ 0xfe971a9b87f209cc4af82712d77d52de70e06192cea6eb9ffdfd1c9d17c5c6e1c68eb0a5579810ada8a32c766116d1586e4a2d8786d848df83d48507914c8545ac1cc35e98537371cdac733d26e0c85203cf4904042d66441b1 0x2efbaacfee027698376c49974f25cc4fb7fa451bda688ffe32900c410ba9c7570fe18c0de56edf659044b105129b41c9047d677af7226bf2c9952d1b1d0a6f56b348f96a967f5bb059e7814f5d3129c3a546d02fd6b3ef04dd4 0xfdd41bc4fe79fce4af8f77cfe55d5df3ccbbfd1005ced34012df5ae7c7a59f40de878fdbbebe43b1bc454048a6c3849177603d14cf5d5c1924cb14b6b6074c140e29c69d88c0eebd9750fb8d0df4ac4f53b9f47ece036b6178 _ pr3647_27 (by decide +kernel)

def n3647_29 : ℕ := 0x37a3479df70ffb9f1226eef6ff3764ddda23f8aeda0402f57f564b557afdb482f204f24b8a046dd7b4431a62bdf257bbfb8268650ea28c1999bb0eb5742b892a8875fa7d19779f63b7135f4f84fbfe878932655191ae60ec26be57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_29 : Nat.Prime n3647_29 :=
  Hex.ECPP.compact_sound _ 0x2cbe1e865c60645147e967a595b492b738a545f8c55f4f9b343f10f5a007465f31c06bba5dce8284beb849e4361fe816f43ddf2a952b364d4c1432b2cd698fc9192929c5ec8d37ffb1829bd32b276ed7aed5f67b1ec684b0bf7332 0x27fcb5bc17b15ec72497f7f5eccb205132272bb550e75b11bae1a113a3c007b439696fed700af723394971f325698ee71b448ae2b83142e4c894f7af2609397b8cf1cfa48481796ab21a145029b3e6ef8adebc8fb12315cbcb8b0c 0x34318595a9819a60bc8ff60b7b075b6103f92368d6ac006273a47c15b073645555de7c98a126917a04b0adeed96f2fc6a9b7d7833d111a03e2a44a5c19301e7d2d68a46ed635dc95811c056d06eef9010019eadc67bc664a444c69 _ pr3647_28 (by decide +kernel)

def n3647_30 : ℕ := 0x26a77cb3c71c4ee7973b6b44dd176ca17675c67ada65f147c5ebdbd38ea4112cdd945f8c57c857b4cb13746a52fbf61104812fadb32a8d5c9ad36edbc2d6c4575aa4fc52b88688dd35fea0627d960b94d7eaff5900b464471e8f451855dce5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_30 : Nat.Prime n3647_30 :=
  Hex.ECPP.compact_sound _ 0x26a77cb3c71c4ee7973b6b44dd176ca17675c67ada65f147c5ebdbd38ea4112cdd945f8c57c857b4cb13746a52fbf61104812fadb32a8d5c9ad36edbc2d6c4575aa4fc52b88688dd35fea0627d960b94d7eaff5900b4642687cce93955dce5 0xf7ecd2e4ea4491fa55000621bdac61198d542baac7a4b357bbc4a9d5f1cd52eed75576d78a96b766c039318fbf0c2e18f5b3401e16328b3c4730b25e9c041c04ace2ee10cf5044a1db88503a875a2aad4702980ab3860deab08efdb57ff6d 0x139dca268fd88aa6e227c14899518a6896612a65241525ad985571c0fce971993911bb6518e526c7f1ca4e9a12a3dff272c0fc9a66291f05670163785bfcd76ebffef6d28652c4dded502e4499abcdf193e8b51349f054328054e10578df0a _ pr3647_29 (by decide +kernel)

def n3647_31 : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e5707
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pr3647_31 : Nat.Prime n3647_31 :=
  Hex.ECPP.compact_sound _ 0x1e490eb1e6f84744b0da62374fc93943b7faa3574293423180fe2aa5d81ba8dda9147f4f4e043cfd121eef08f2359ea8207a492928917a8626c1ad38ae1688fbefdf30d1d7d61ed21169b870dc2342b1124e78ec077eb6e5bdc14c94d990fb8dedaa5f 0x1ee6247e445200628eeab66927d0e63e41bdae1e61c95842b37234d7b523651b0903b264d7b3ebf26a4c71d1cc4c3edda744aacac4601def2706c7ee6ec6a3a2467ae3dd796f4a46340057c639e660fc377e40a0a0104b91be03e8c6977ad6fc3a4232 0x13f8847d9c2cecc4704986ca27bbb93d858bf7f47c8d5c6a54f3144051dd79786655c33049d7fb09180369dd604adb093276a76995e2d6c9313a3eca9285d4f05a0a83b71b47af562f884fcb36e6db58e4fbd79d5287d2515a0352866ca06c78143727 _ pr3647_30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full3647 : represented 3647 := ⟨789,by decide,by decide,pr3647_31⟩

end OMA.A231577Range

theorem OMA.solution : OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  have result : OMA.A231577Range.represented n := by
    by_cases h628 : n = 628
    · subst n
      exact OMA.A231577Range.full628
    by_cases h1423 : n = 1423
    · subst n
      exact OMA.A231577Range.full1423
    by_cases h2303 : n = 2303
    · subst n
      exact OMA.A231577Range.full2303
    by_cases h2612 : n = 2612
    · subst n
      exact OMA.A231577Range.full2612
    by_cases h2859 : n = 2859
    · subst n
      exact OMA.A231577Range.full2859
    by_cases h3371 : n = 3371
    · subst n
      exact OMA.A231577Range.full3371
    by_cases h3531 : n = 3531
    · subst n
      exact OMA.A231577Range.full3531
    by_cases h3647 : n = 3647
    · subst n
      exact OMA.A231577Range.full3647
    exact OMA.A231577Range.verified_range n (by omega) hhi h628 h1423 h2303 h2612 h2859 h3371 h3531 h3647
  obtain ⟨x, hx, hxn, hp⟩ := result
  exact OMA.R_OeisA231577_conjecture_R1.pos_of n x hx hxn hp
