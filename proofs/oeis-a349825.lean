import OMAStatements.S_oeis_a349825

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a349825.lean (via LTS Wiki)
-- Credit: @mikkolaaks0
-- The same descent applies to both A349825 and A349826.
open OMA.S_oeis_a349825 Nat Function

lemma B : ∀ l : List ℕ, (∀ x ∈ l, x.Prime) → ∃ t, l.sum = 2*l.length + t ∧ 2^l.length*(t+2) ≤ 2*l.prod
  | [], _ => ⟨0, rfl, le_rfl⟩
  | x::l, h => by
    simp at h
    have ⟨t, e, b⟩ := B l h.2
    obtain ⟨y, rfl⟩ := le.dest h.1.two_le
    exact ⟨y + t, by simp [e]; ring, by simp [pow_succ]; nlinarith [(2^l.length*y*t).zero_le]⟩

-- A large composite either drops by at least nine or is twice a large prime.
lemma step (n : ℕ) (hn : 99 ≤ n) :
    n.Prime ∨ f n + 9 ≤ n ∨ (f n = n+4 ∧ ¬ 3 ∣ n) := by
  have e := prod_primeFactorsList (n:=n) (by omega)
  have q := @prime_of_mem_primeFactorsList n
  unfold f
  rcases h : n.primeFactorsList with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩
  · simp [h] at e; omega
  · simp [h] at e q; subst n; exact .inl q
  · have := (h ▸ primeFactorsList_sorted n).pairwise
    simp [h] at e this q; subst n
    simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil]
    obtain rfl|a3 := q.1.two_le.eq_or_lt
    · have := (prime_def.1 q.2).2 3
      right; right; constructor <;> omega
    right; left; nlinarith
  right; left
  rw [h] at e q
  generalize z : a :: b :: c :: l = L at *
  have ll : 3 ≤ L.length := by rw [← z]; simp
  have g : ∀ k ≥ 7, 2*k*k+9 ≤ 2^k := le_induction (by decide) fun k _ h => by rw [pow_succ]; nlinarith
  have ⟨t,u,v⟩ := B L (fun _ => q)
  rw [u]
  by_cases hc : 7 ≤ L.length
  · nlinarith [Nat.mul_le_mul_right t (g _ hc), Nat.mul_le_mul_right (L.length*t) hc, g _ hc]
  · interval_cases L.length <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a349825.main := fun n => n.strong_induction_on fun n I => by
  by_cases n < 99
  · exact ⟨12, by clear I; revert n; decide +kernel⟩
  obtain p|d|⟨u,_⟩ := step n (by omega)
  · exact ⟨0,.inl p⟩
  · obtain ⟨j,J⟩ := I (f n) (by omega)
    exact ⟨j+1,J⟩
  obtain p|d|⟨v,_⟩ := step (f n) (by omega)
  · exact ⟨1,.inl p⟩
  · obtain ⟨j,J⟩ := I (f (f n)) (by omega)
    exact ⟨j+2,J⟩
  obtain p|d|⟨w,_⟩ := step (f (f n)) (by omega)
  · exact ⟨2,.inl p⟩
  · obtain ⟨j,J⟩ := I (f (f (f n))) (by omega)
    exact ⟨j+3,J⟩
  omega
