import OMAReductions.R_oeis_a281292_R1

-- Step oeis-a281292.R1.H1
-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa62ce543e873bec36c21ab25d224581e746a758/reductions/oeis-a281292.R1.lean (via LTS Wiki)

open Nat OMA.S_oeis_a281292

-- Both dot products are even when their common squared norm is even.
private theorem evenDot {a b x y : ℕ} (u : 2 ∣ a^2+b^2) (v : 2 ∣ x^2+y^2) :
    2 ∣ a*x+b*y := by
  simp only [← even_iff_two_dvd, Nat.even_add, Nat.even_pow, Nat.even_mul] at *
  tauto

private theorem eq_of_dot {a b x y : ℕ}
    (h : a^2+b^2 = x^2+y^2) (l : x^2+y^2 ≤ a*x+b*y) : a = x ∧ b = y := by
  have ha := two_mul_le_add_sq a x
  have hb := two_mul_le_add_sq b y
  have aux (i j : ℕ) (e : 2*i*j = i^2+j^2) : i = j := by
    rcases lt_trichotomy i j with u|u|u
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt u
      nlinarith
    · exact u
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt u
      nlinarith
  exact ⟨aux a x (by linarith), aux b y (by linarith)⟩

-- For N = p or 2p, the product of the two dot products is
-- N * (ab + xy), so one is a multiple of N. In increasing order the
-- first is larger and can attain N only when both vectors coincide.
private theorem unique_pair {x y N p : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (hn : x^2+y^2 = N) (hp : p.Prime) (kind : N = p ∨ N = 2*p ∧ 2 < p) :
    InA281292 N := by
  have hs : Squarefree p := (Nat.prime_iff.mp hp).squarefree
  constructor
  · rcases kind with rfl | ⟨rfl, h⟩
    · exact hs
    · exact (Nat.squarefree_mul (hp.odd_of_ne_two (by omega)).coprime_two_left).2
        ⟨Nat.squarefree_two, hs⟩
  refine ⟨(x,y), ⟨hxy, hn⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨hab, he⟩
  change a ≤ b at hab
  change a^2+b^2 = N at he
  have hb : 0 < b := by
    by_contra! h
    have e : a = 0 := by omega
    have f : b = 0 := by omega
    rw [e,f] at he
    nlinarith
  have div : p ∣ N := by
    rcases kind with rfl | ⟨rfl, _⟩
    · exact dvd_refl _
    · exact dvd_mul_left _ _
  have split : p ∣ (a*x+b*y)*(a*y+b*x) := by
    rw [show (a*x+b*y)*(a*y+b*x) = a*b*(x^2+y^2) + x*y*(a^2+b^2) by ring, hn, he]
    exact dvd_add (dvd_mul_of_dvd_right div _) (dvd_mul_of_dvd_right div _)
  have lower {i j : ℕ} (hi : 0 < j) (hij : i^2+j^2 = N) (hd : p ∣ a*i+b*j) :
      N ≤ a*i+b*j := by
    apply Nat.le_of_dvd (by positivity)
    rcases kind with rfl | ⟨rfl, h⟩
    · exact hd
    apply (hp.odd_of_ne_two (by omega)).coprime_two_left.mul_dvd_of_dvd_of_dvd _ hd
    exact evenDot (by rw [he]; exact dvd_mul_right _ _) (by rw [hij]; exact dvd_mul_right _ _)
  have bound : N ≤ a*x+b*y := by
    rcases hp.dvd_mul.mp split with hd | hd
    · exact lower (hx.trans_le hxy) hn hd
    refine (lower (i := y) hx (by rw [add_comm, hn]) hd).trans ?_
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hxy
    nlinarith
  exact Prod.ext_iff.mpr (eq_of_dot (he.trans hn.symm) (hn.le.trans bound))

-- Factorial gcd certificate, as in https://github.com/lefttosolve2/open-math-agents/pull/190521
private def Q (p : ℕ) : Bool :=
  Nat.blt 1 p && Nat.blt p 126025 && Nat.beq (p.gcd (min 354 (p-1))!) 1

private theorem sound {p : ℕ} (h : Q p) : p.Prime := by
  simp [Q] at h
  by_contra hp
  have v := (coprime_factorial_iff (m := p) (n := min 354 (p-1)) (by omega)).1 h.2
  have w := le_sqrt'.2 (minFac_sq_le_self (by omega) hp)
  have : p.sqrt < 355 := sqrt_lt'.2 h.1.2
  have := sqrt_lt_self h.1.1
  omega

-- For n = 2,...,500 take x nearest n/2 from below with the required norm.
-- Each base-41 digit is the offset from floor(n/2), checked below by the kernel.
private def D : ℕ := 154185139317789836673740281837386728570955534929544161427040279359161688379364847867782677761893284407704220751689523061821506388456391932017421899328061466296236476095938990105159660162314039548801637341210980017273062240669131940510612470900142953954473380123362805853179334272337772281248483152163387698572788597274518923056793476465974609434232205190427328535149265359038539227334304359058897416020592479877211776719864079996582973780553539439527683756302529904354742854428305225061737095050626686932210034900831491890236837493696221039030483977946369522944134698210003289238714783246149070639243594947112274642806417469030269918891468866960765258998246884835722490902652974374811604504966941216032795599811106909919182134004297047194864999022497612149252751323994302712409719739169836513721378286620

private def X (n : ℕ) := n/2 - (D / 41^(n-2) % 41)

private def checkPair (n : ℕ) : Bool :=
  let x := X n
  let N := x^2 + (n-x)^2
  Nat.blt 0 x && (Q N || (Nat.beq N (2*(N/2)) && Nat.blt 2 (N/2) && Q (N/2)))

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a281292_R1.H1 := by
  intro n hn h500
  by_cases u : n = 1
  · subst n
    refine ⟨0, 1, by norm_num, ?_⟩
    norm_num
    refine ⟨squarefree_one, (0,1), ⟨by decide, by decide⟩, ?_⟩
    rintro ⟨a,b⟩ ⟨h,e⟩
    change a ≤ b at h
    change a^2+b^2 = 1 at e
    have h0 : a = 0 := by nlinarith
    have h1 : b = 1 := by nlinarith
    simp [h0,h1]
  have h : checkPair n := List.all_eq_true.1
    (show (List.range' 2 499).all checkPair by decide +kernel) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [checkPair, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  have hxy : X n ≤ n - X n := by unfold X; omega
  refine ⟨(X n : ℤ), ((n-X n : ℕ) : ℤ), ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact_mod_cast (show n = X n + (n-X n) by omega)
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add, Int.toNat_natCast]
  rcases h.2 with g | ⟨⟨g,b⟩,c⟩
  · exact unique_pair h.1 hxy rfl (sound g) (Or.inl rfl)
  · exact unique_pair h.1 hxy rfl (sound c) (Or.inr ⟨g,b⟩)
