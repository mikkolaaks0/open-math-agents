import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H1_R1

-- Step wp-hodge-conjecture.R2.H3.R1.H1.R1.H2: prescribed first-order data.
-- Credit: @mikkolaaks0
open scoped IntermediateField.algebraAdjoinAdjoin
open MvPolynomial TrivSqZeroExt

/-- A field extension in characteristic zero is formally smooth even
without a finite generation hypothesis. -/
private lemma smoothField (F K : Type) [Field F] [Field K] [CharZero F] [Algebra F K] :
    Algebra.FormallySmooth F K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
  have := hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

/-- Lift the identity along the first projection, preserving the given
algebra map on the coefficient subalgebra. -/
private lemma liftOn {K : Type} [Field K] [Algebra ℂ K] (A : Subalgebra ℂ K)
    [Algebra.FormallySmooth A K] (φ : A →ₐ[ℂ] TrivSqZeroExt K K)
    (hφ : ∀ a : A, (φ a).fst = (a : K)) :
    ∃ D : K →ₐ[ℂ] TrivSqZeroExt K K, (∀ u, (D u).fst = u) ∧ ∀ a : A, D a = φ a := by
  let : Algebra A (TrivSqZeroExt K K) := φ.toRingHom.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[A] K :=
    { (fstHom ℂ K K).toRingHom with commutes' := hφ }
  have surj : Function.Surjective π := fun u => ⟨⟨u, 0⟩, rfl⟩
  have nil : IsNilpotent (RingHom.ker π) := ⟨2, kerIdeal_sq K K⟩
  let D := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A K) π surj nil
  have onA (a : A) : D a = φ a := D.commutes a
  let D' : K →ₐ[ℂ] TrivSqZeroExt K K :=
    { D.toRingHom with commutes' := fun c => (onA (algebraMap ℂ A c)).trans (φ.commutes c) }
  exact ⟨D', Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A K) π surj nil, onA⟩

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1.H2 := by
  intro K σ _ _ x hx b
  have hi : AlgebraicIndependent ℂ x := algebraicIndependent_iff_injective_aeval.mpr hx
  let A := Algebra.adjoin ℂ (Set.range x)
  let F := IntermediateField.adjoin ℂ (Set.range x)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have : Algebra.FormallySmooth A F := .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallySmooth F K := smoothField F K
  have : Algebra.FormallySmooth A K := .comp A F K
  let y : σ → TrivSqZeroExt K K := fun i => ⟨x i, b i⟩
  let φ : A →ₐ[ℂ] TrivSqZeroExt K K := (aeval y).comp hi.aevalEquiv.symm.toAlgHom
  have eval (p : MvPolynomial σ ℂ) : φ (hi.aevalEquiv p) = aeval y p := by
    simp [φ]
  have proj (a : A) : (φ a).fst = (a : K) := by
    obtain ⟨p, rfl⟩ := hi.aevalEquiv.surjective a
    rw [eval]
    exact comp_aeval_apply y (fstHom ℂ K K) p
  obtain ⟨D, hd, he⟩ := liftOn A φ proj
  refine ⟨D, hd, fun i => ?_⟩
  have h := (he (hi.aevalEquiv (X i))).trans (eval (X i))
  change D (aeval x (X i : MvPolynomial σ ℂ)) = _ at h
  rw [aeval_X, aeval_X] at h
  rw [h]
  rfl
