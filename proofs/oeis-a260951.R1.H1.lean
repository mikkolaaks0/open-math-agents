import OMAReductions.R_oeis_a260951_R1

-- Step oeis-a260951.R1.H1: explicit, unconditional witnesses for 39 ≤ n ≤ 100.
-- Credit: @mikkolaaks0
open OMA.S_oeis_a260951
namespace PrimorialWindow

/- The witness for n = 51 uses k = 20. We verify its 28-digit prime
with a Lucas certificate, using modular squaring to keep intermediates small. -/
private def modPow (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k+1, e, b, acc =>
    modPow p k (e/2) (b*b % p) (if e%2 = 0 then acc else acc*b % p)

private lemma modPow_spec (p k e b acc : ℕ) (h : e < 2^k) :
    (modPow p k e b acc : ZMod p) = (acc : ZMod p) * (b : ZMod p)^e := by
  induction k generalizing e b acc with
  | zero =>
    rw [show e = 0 by simpa using h, modPow, pow_zero, mul_one]
  | succ k ih =>
    rw [pow_succ] at h
    rw [modPow, ih _ _ _ (by omega), ZMod.natCast_mod, Nat.cast_mul, ← pow_two, ← pow_mul]
    split
    · rw [show 2*(e/2) = e by omega]
    · rw [ZMod.natCast_mod, Nat.cast_mul, mul_assoc, ← pow_succ', show 2*(e/2)+1 = e by omega]

private def big : ℕ := 1115881660253397921934830547

private lemma residue (e : ℕ) (h : e < 2^90) :
    (modPow big 90 e 2 1 : ZMod big) = (2 : ZMod big)^e := by
  simpa only [Nat.cast_one, Nat.cast_ofNat, one_mul] using modPow_spec big 90 e 2 1 h

private lemma largePrime : big.Prime := by
  apply lucas_primality big 2
  · rw [← residue _ (by decide), show modPow big 90 (big-1) 2 1 = 1 by decide +kernel,
      Nat.cast_one]
  intro q hq hd
  have fac : q ∣ 2 * (3 * (13 * (911 * (1201 * (2953 * (11317 * (79943 * 4894259))))))) := hd
  simp only [hq.dvd_mul] at fac
  have eq : ∀ r : ℕ, r.Prime → q ∣ r → q = r :=
    fun r hr h => ((Nat.dvd_prime hr).mp h).resolve_left hq.ne_one
  have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 911 ∨ q = 1201 ∨ q = 2953 ∨ q = 11317 ∨ q = 79943 ∨ q = 4894259 := by
    rcases fac with h | h | h | h | h | h | h | h | h
    · exact Or.inl (eq 2 (by norm_num) h)
    · exact Or.inr (Or.inl (eq 3 (by norm_num) h))
    · exact Or.inr (Or.inr (Or.inl (eq 13 (by norm_num) h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (eq 911 (by norm_num) h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq 1201 (by norm_num) h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq 2953 (by norm_num) h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq 11317 (by norm_num) h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq 79943 (by norm_num) h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq 4894259 (by norm_num) h))))))))
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [← residue _ (by decide), ← Nat.cast_one (R := ZMod big), ne_eq,
      ZMod.natCast_eq_natCast_iff'] <;> decide +kernel

/-- The ranks are certified by counting primes below each listed prime. -/
private def pAt (i : ℕ) : ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
    41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
    367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
    439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
    509, 521, 523, 541].getD i 0

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private lemma adjacent (i : ℕ) (hi : i < 99) :
    let p := pAt i
    let q := pAt (i+1)
    p < q ∧ q.Prime ∧ Nat.count (fun t => (p+t).Prime) (q-p) = 1 := by
  interval_cases i <;> decide +kernel

private lemma nth (i : ℕ) (hi : i < 100) : Nat.nth Nat.Prime i = pAt i := by
  have rank : (pAt i).Prime ∧ Nat.count Nat.Prime (pAt i) = i := by
    induction i with
    | zero => decide
    | succ i ih =>
      have old := (ih (by omega)).2
      obtain ⟨lt, hp, gap⟩ := adjacent i (by omega)
      refine ⟨hp, ?_⟩
      have cnt := Nat.count_add Nat.Prime (pAt i) (pAt (i+1) - pAt i)
      rw [Nat.add_sub_of_le lt.le, old, gap] at cnt
      exact cnt
  exact (congrArg (Nat.nth Nat.Prime) rank.2.symm).trans (Nat.nth_count rank.1)

private def product (k : ℕ) : ℕ :=
  [1, 2, 6, 30, 210,
    2310, 30030, 510510, 9699690, 223092870,
    6469693230, 200560490130, 7420738134810, 304250263527210, 13082761331670030,
    614889782588491410, 32589158477190044730, 1922760350154212639070, 117288381359406970983270, 7858321551080267055879090,
    557940830126698960967415390].getD k 0

private lemma productStep (k : ℕ) (hk : k < 20) : product (k+1) = product k * pAt k := by
  interval_cases k <;> rfl

private lemma matchProduct (k : ℕ) (hk : k ≤ 20) : primorial k = product k := by
  induction k with
  | zero => rw [primorial, Finset.prod_range_zero]; rfl
  | succ k ih =>
    rw [productStep k (by omega), ← ih (by omega), ← nth k (by omega)]
    exact Finset.prod_range_succ _ _

private def witness (i : ℕ) : ℕ :=
  [7, 5, 4, 4, 4, 4, 4, 5, 5, 4, 4, 4, 20, 4, 4, 6, 4, 4, 4, 4,
    7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
    4, 4, 5, 7, 6, 6, 6, 5, 6, 8, 5, 5, 5, 6, 5, 5, 6, 6, 5, 5,
    8, 5].getD i 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma check (i : ℕ) (hi : i < 62) :
    let k := witness i
    let p := pAt (i+38)
    1 ≤ k ∧ k ≤ 20 ∧ p < 2 * product k ∧ (2 * product k - p).Prime := by
  interval_cases i <;> refine ⟨by decide, by decide, by decide, ?_⟩
  · exact show Nat.Prime 1020853 by norm_num
  · exact show Nat.Prime 4447 by norm_num
  · exact show Nat.Prime 241 by norm_num
  · exact show Nat.Prime 239 by norm_num
  · exact show Nat.Prime 229 by norm_num
  · exact show Nat.Prime 227 by norm_num
  · exact show Nat.Prime 223 by norm_num
  · exact show Nat.Prime 4421 by norm_num
  · exact show Nat.Prime 4409 by norm_num
  · exact show Nat.Prime 197 by norm_num
  · exact show Nat.Prime 193 by norm_num
  · exact show Nat.Prime 191 by norm_num
  · exact largePrime
  · exact show Nat.Prime 181 by norm_num
  · exact show Nat.Prime 179 by norm_num
  · exact show Nat.Prime 59809 by norm_num
  · exact show Nat.Prime 163 by norm_num
  · exact show Nat.Prime 157 by norm_num
  · exact show Nat.Prime 151 by norm_num
  · exact show Nat.Prime 149 by norm_num
  · exact show Nat.Prime 1020743 by norm_num
  · exact show Nat.Prime 139 by norm_num
  · exact show Nat.Prime 137 by norm_num
  · exact show Nat.Prime 127 by norm_num
  · exact show Nat.Prime 113 by norm_num
  · exact show Nat.Prime 109 by norm_num
  · exact show Nat.Prime 107 by norm_num
  · exact show Nat.Prime 103 by norm_num
  · exact show Nat.Prime 89 by norm_num
  · exact show Nat.Prime 83 by norm_num
  · exact show Nat.Prime 73 by norm_num
  · exact show Nat.Prime 71 by norm_num
  · exact show Nat.Prime 67 by norm_num
  · exact show Nat.Prime 61 by norm_num
  · exact show Nat.Prime 53 by norm_num
  · exact show Nat.Prime 47 by norm_num
  · exact show Nat.Prime 41 by norm_num
  · exact show Nat.Prime 37 by norm_num
  · exact show Nat.Prime 31 by norm_num
  · exact show Nat.Prime 23 by norm_num
  · exact show Nat.Prime 19 by norm_num
  · exact show Nat.Prime 11 by norm_num
  · exact show Nat.Prime 4201 by norm_num
  · exact show Nat.Prime 1020599 by norm_num
  · exact show Nat.Prime 59629 by norm_num
  · exact show Nat.Prime 59627 by norm_num
  · exact show Nat.Prime 59621 by norm_num
  · exact show Nat.Prime 4177 by norm_num
  · exact show Nat.Prime 59611 by norm_num
  · exact show Nat.Prime 19398923 by norm_num
  · exact show Nat.Prime 4159 by norm_num
  · exact show Nat.Prime 4157 by norm_num
  · exact show Nat.Prime 4153 by norm_num
  · exact show Nat.Prime 59581 by norm_num
  · exact show Nat.Prime 4133 by norm_num
  · exact show Nat.Prime 4129 by norm_num
  · exact show Nat.Prime 59561 by norm_num
  · exact show Nat.Prime 59557 by norm_num
  · exact show Nat.Prime 4111 by norm_num
  · exact show Nat.Prime 4099 by norm_num
  · exact show Nat.Prime 19398857 by norm_num
  · exact show Nat.Prime 4079 by norm_num

theorem window : OMA.R_oeis_a260951_R1.H1 := by
  intro _ n lo hi
  let i : Fin 62 := ⟨n-39, by omega⟩
  obtain ⟨hk, hle, hpos, hp⟩ := check i.val i.isLt
  refine ⟨witness i, hk, ?_⟩
  rw [Good, nth _ (by omega), matchProduct _ hle, show n-1 = i.val+38 by change n-1 = n-39+38; omega]
  exact ⟨hpos, hp⟩

end PrimorialWindow

theorem OMA.solution : OMA.R_oeis_a260951_R1.H1 := PrimorialWindow.window
