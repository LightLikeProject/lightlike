import Lightlike.OperatorAlgebras.TranslationCore
import Lightlike.OperatorAlgebras.Spectral.StoneConsistency
import Lightlike.OperatorAlgebras.MomentumDeficiency
import Lightlike.OperatorAlgebras.Spectral.Unbounded.Basic

/-!
# Milestone OP1, assembled: Stone's theorem and the momentum operator

The pieces of milestone OP1 are proved in `Lightlike/OperatorAlgebras/` in two vocabularies: the
`UnitaryGroup` and its generator (`UnitaryGroup.generator_isSelfAdjoint`, `stoneGroup`,
`UnitaryGroup.eq_of_generator_eq`), and the unbounded-operator layer of `Spectral/Unbounded`
(`IsEssentiallySelfAdjoint`, with the closure as Mathlib's `LinearPMap.closure`). This file states
the trust checks of OP1 in one place and in the second vocabulary:

* `stone_theorem`: Stone's theorem in both directions on any complex Hilbert space.
* `momentumSmoothR`: `-i d/dx` on `C_c^∞(ℝ) ⊆ L²(ℝ)`, as a `LinearPMap`;
  `momentumSmoothR_isEssentiallySelfAdjoint`: it is essentially self-adjoint, its closure is the
  generator of the translation group (`closure_momentumSmoothR`), and the translation group is
  `e^{itP}` for that closure (`translationGroup_eq_spectralGroup`).
* `momentumMin_deficiency_indices`, `momentumMin_not_isEssentiallySelfAdjoint`: on `L²(0, 1)`,
  `-i d/dx` on the `C²` functions supported inside `(0, 1)` has deficiency indices `(1, 1)` and
  hence is not essentially self-adjoint (`deficiencySpace_of_isEssentiallySelfAdjoint`).
-/

open scoped InnerProductSpace LinearPMap ContDiff

namespace Lightlike.OperatorAlgebras.StoneMomentum

open Lightlike.OperatorAlgebras

/-- **Stone's theorem, both directions**, on a complex Hilbert space: the generator of a strongly
continuous one-parameter unitary group is self-adjoint, and every self-adjoint operator is the
generator of exactly one such group. -/
theorem stone_theorem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (∀ U : UnitaryGroup H, IsSelfAdjoint U.generator) ∧
      ∀ A : H →ₗ.[ℂ] H, IsSelfAdjoint A → ∃! U : UnitaryGroup H, U.generator = A := by
  refine ⟨fun U => U.generator_isSelfAdjoint, fun A hA => ⟨stoneGroup hA, generator_stoneGroup hA, ?_⟩⟩
  intro U hU
  exact UnitaryGroup.eq_of_generator_eq (by rw [hU, generator_stoneGroup hA])

/-- `U t (U s ψ) = U s (U t ψ)`: the group is abelian. -/
lemma _root_.Lightlike.OperatorAlgebras.UnitaryGroup.comm_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : UnitaryGroup H) (s t : ℝ) (ψ : H) : U t (U s ψ) = U s (U t ψ) := by
  have h1 := congrArg (fun V : H ≃ₗᵢ[ℂ] H => V ψ) (U.map_add' t s)
  have h2 := congrArg (fun V : H ≃ₗᵢ[ℂ] H => V ψ) (U.map_add' s t)
  simp only [LinearIsometryEquiv.trans_apply] at h1 h2
  change U t (U s ψ) = U s (U t ψ)
  rw [← h1, ← h2, add_comm]

/-- **Stone's theorem (c)** (Moretti, Theorem 142 (c)): `U s` maps the domain of the generator into itself and
commutes with the generator, `A (U s ψ) = U s (A ψ)`. -/
theorem _root_.Lightlike.OperatorAlgebras.UnitaryGroup.generator_invariant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : UnitaryGroup H) (s : ℝ) {ψ : H} (hψ : ψ ∈ U.generator.domain) :
    ∃ h : U s ψ ∈ U.generator.domain, U.generator ⟨U s ψ, h⟩ = U s (U.generator ⟨ψ, hψ⟩) := by
  have hd : DifferentiableAt ℝ (fun t => U t ψ) 0 := hψ
  set L : H →L[ℝ] H := ((U s : H ≃ₗᵢ[ℂ] H).toContinuousLinearEquiv : H →L[ℂ] H).restrictScalars ℝ with hL
  have hfun : (fun t => U t (U s ψ)) = fun t => L (U t ψ) := by
    funext t; rw [U.comm_apply]; rfl
  have hD : HasDerivAt (fun t => U t (U s ψ)) (L (deriv (fun t => U t ψ) 0)) 0 := by
    rw [hfun]; exact L.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt
  refine ⟨hD.differentiableAt, ?_⟩
  change (-Complex.I) • deriv (fun t => U t (U s ψ)) 0 = U s ((-Complex.I) • deriv (fun t => U t ψ) 0)
  rw [hD.deriv, map_smul]
  rfl

/-- **Moretti's generator** `A_M ψ = i d/dt U_t ψ |_{t = 0}` (Theorem 142 (b), with `U_t = e^{-itA_M}`) is the negative of
the library generator (`U_t = e^{itA}`): `(-A) ψ = i d/dt U_t ψ |_{t = 0}`. -/
lemma _root_.Lightlike.OperatorAlgebras.UnitaryGroup.neg_generator_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : UnitaryGroup H) (ψ : U.generator.domain) :
    (-U.generator) ψ = Complex.I • deriv (fun t => U t ψ.1) 0 := by
  rw [LinearPMap.neg_apply]
  change -((-Complex.I) • deriv (fun t => U t ψ.1) 0) = _
  rw [neg_smul, neg_neg]

/-- **Stone's theorem (a)** (Moretti, Theorem 142 (a)), through the functional calculus: every strongly continuous
one-parameter unitary group is the exponential of its generator, `U t = e^{itA}` with `e^{itA} = ∫ e^{itλ} dP_A(λ)` the
spectral integral of the self-adjoint generator `A` (`Spectral.Stone.expUnitary`). In Moretti's sign this is
`U_t = e^{-itA_M}` with `A_M = -A` (`neg_generator_apply`). -/
theorem _root_.Lightlike.OperatorAlgebras.UnitaryGroup.eq_expUnitary_generator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : UnitaryGroup H) (t : ℝ) :
    U t = Spectral.Stone.expUnitary U.generator_isSelfAdjoint t := by
  have h : U = Spectral.Stone.spectralGroup U.generator_isSelfAdjoint :=
    UnitaryGroup.eq_of_generator_eq (Spectral.Stone.spectralGroup_generator _).symm
  conv_lhs => rw [h]
  rfl

/-- **The momentum operator `-i d/dx` on `C_c^∞(ℝ)`** as an operator on `L²(ℝ)`: the generator of
the translation group restricted to the classes of smooth compactly supported functions. -/
noncomputable def momentumSmoothR : L2R →ₗ.[ℂ] L2R :=
  translationGroup.generator.domRestrict smoothCS

lemma momentumSmoothR_domain : momentumSmoothR.domain = smoothCS := by
  unfold momentumSmoothR
  rw [LinearPMap.domRestrict_domain]
  exact inf_eq_left.2 smoothCS_le_domain

/-- On a `C_c^∞` function the operator is `-i d/dx`. -/
theorem momentumSmoothR_ofCS {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h : ofCS hg.continuous hc ∈ momentumSmoothR.domain) :
    momentumSmoothR ⟨ofCS hg.continuous hc, h⟩ =
      (-Complex.I) • ofCS (continuous_deriv_of_two (hg.of_le (by norm_num))) hc.deriv := by
  obtain ⟨h', hh⟩ := translationGroup_generator_ofCS (hg.of_le (by norm_num)) hc
  rw [← hh]
  exact LinearPMap.domRestrict_apply (rfl : _ = ((⟨ofCS hg.continuous hc, h'⟩ :
    translationGroup.generator.domain) : L2R))

lemma momentumSmoothR_le : momentumSmoothR ≤ translationGroup.generator := by
  refine ⟨fun x hx => ?_, fun x y hxy => ?_⟩
  · have hiff : ∀ z : L2R, z ∈ momentumSmoothR.domain ↔ z ∈ smoothCS ⊓ translationGroup.generator.domain :=
      fun z => by unfold momentumSmoothR; rw [LinearPMap.domRestrict_domain]
    exact ((hiff x).1 hx).2
  · exact LinearPMap.domRestrict_apply hxy

/-- The closure of `-i d/dx` on `C_c^∞(ℝ)` is the generator of the translation group. -/
theorem closure_momentumSmoothR : momentumSmoothR.closure = translationGroup.generator :=
  UnitaryGroup.closure_domRestrict_generator dense_smoothCS smoothCS_le_domain smoothCS_invariant

/-- **`-i d/dx` is essentially self-adjoint on `C_c^∞(ℝ)`.** -/
theorem momentumSmoothR_isEssentiallySelfAdjoint :
    Spectral.Unbounded.IsEssentiallySelfAdjoint momentumSmoothR := by
  have hsa : IsSelfAdjoint translationGroup.generator := translationGroup.generator_isSelfAdjoint
  have hdomA : Spectral.Unbounded.HasDenseDomain translationGroup.generator := hsa.dense_domain
  have hD : Spectral.Unbounded.HasDenseDomain momentumSmoothR := by
    unfold Spectral.Unbounded.HasDenseDomain
    rw [momentumSmoothR_domain]; exact dense_smoothCS
  have hsym : Spectral.Unbounded.IsSymmetric momentumSmoothR := by
    rw [Spectral.Unbounded.isSymmetric_iff_le_adjoint hD]
    have h2 := Spectral.Unbounded.adjoint_le_adjoint_of_le hD momentumSmoothR_le
    rw [LinearPMap.isSelfAdjoint_def.1 hsa] at h2
    exact momentumSmoothR_le.trans h2
  have hclos : momentumSmoothR.IsClosable := Spectral.Unbounded.isClosable_of_isSymmetric hD hsym
  exact ⟨hsym, hclos, by rw [closure_momentumSmoothR]; exact hsa⟩

/-- `C_c^∞(ℝ)` is a domain of essential self-adjointness with a unique self-adjoint extension:
the generator of the translation group. -/
theorem momentumSmoothR_unique_selfAdjoint_extension :
    ∃! B : L2R →ₗ.[ℂ] L2R, IsSelfAdjoint B ∧ momentumSmoothR ≤ B := by
  have := Spectral.Unbounded.existsUnique_isSelfAdjoint_extension momentumSmoothR_isEssentiallySelfAdjoint
  exact this

/-- **The translation group is generated by the closure of `-i d/dx` on `C_c^∞(ℝ)`**: it is the
group `e^{itP}` of the self-adjoint operator `P = momentumSmoothR.closure`, given by the spectral
theorem. -/
theorem translationGroup_eq_spectralGroup :
    translationGroup = Spectral.Stone.spectralGroup
      momentumSmoothR_isEssentiallySelfAdjoint.isSelfAdjoint_closure :=
  UnitaryGroup.eq_of_generator_eq (by
    rw [Spectral.Stone.spectralGroup_generator, closure_momentumSmoothR])

/-- Operators with the same adjoint have the same deficiency spaces. -/
lemma deficiencySpace_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →ₗ.[ℂ] H} (h : A† = B†) (z : ℂ) :
    deficiencySpace A z = deficiencySpace B z := by
  have key : ∀ (P Q : H →ₗ.[ℂ] H), P = Q → ∀ ψ : H,
      (∃ h : ψ ∈ P.domain, P ⟨ψ, h⟩ = z • ψ) → ∃ h : ψ ∈ Q.domain, Q ⟨ψ, h⟩ = z • ψ := by
    intro P Q hPQ ψ
    subst hPQ
    exact id
  ext ψ
  exact ⟨key _ _ h ψ, key _ _ h.symm ψ⟩

/-- An essentially self-adjoint operator has no deficiency at a non-real `z`. -/
theorem deficiencySpace_of_isEssentiallySelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hT : Spectral.Unbounded.HasDenseDomain T) (h : Spectral.Unbounded.IsEssentiallySelfAdjoint T)
    {z : ℂ} (hz : z.im ≠ 0) : deficiencySpace T z = ⊥ := by
  rw [← deficiencySpace_of_isSelfAdjoint h.isSelfAdjoint_closure hz]
  exact deficiencySpace_congr (Spectral.Unbounded.adjoint_closure_eq_adjoint hT h.isClosable).symm z

/-- **`-i d/dx` on `L²(0, 1)` without boundary conditions has deficiency indices `(1, 1)` and is
not essentially self-adjoint** (in particular the indices are not `(0, 0)`). -/
theorem momentumMin_not_isEssentiallySelfAdjoint :
    ¬ Spectral.Unbounded.IsEssentiallySelfAdjoint momentumMin := by
  intro h
  have hz := deficiencySpace_of_isEssentiallySelfAdjoint dense_momentumMin_domain h
    (z := Complex.I) (by simp)
  have h1 := (deficiency_indices_momentumMin).2.1
  rw [deficiencyDim, hz, rank_bot] at h1
  exact zero_ne_one h1

/-- **Milestone trust check, `L²[0,1]`**: the deficiency indices of `-i d/dx` without boundary
conditions are `(1, 1)`. -/
theorem momentumMin_deficiency_indices :
    Dense (momentumMin.domain : Set L2I) ∧ deficiencyDim momentumMin Complex.I = 1 ∧
      deficiencyDim momentumMin (-Complex.I) = 1 :=
  deficiency_indices_momentumMin

end Lightlike.OperatorAlgebras.StoneMomentum

/-! Deprecated names (kept for one release) -/

@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.OPRow154.closure_momentumSmoothR := _root_.Lightlike.OperatorAlgebras.StoneMomentum.closure_momentumSmoothR
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.OPRow154.deficiencySpace_congr := _root_.Lightlike.OperatorAlgebras.StoneMomentum.deficiencySpace_congr
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.OPRow154.deficiencySpace_of_isEssentiallySelfAdjoint := _root_.Lightlike.OperatorAlgebras.StoneMomentum.deficiencySpace_of_isEssentiallySelfAdjoint
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.OPRow154.momentumMin_deficiency_indices := _root_.Lightlike.OperatorAlgebras.StoneMomentum.momentumMin_deficiency_indices
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.OPRow154.momentumMin_not_isEssentiallySelfAdjoint := _root_.Lightlike.OperatorAlgebras.StoneMomentum.momentumMin_not_isEssentiallySelfAdjoint
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.OPRow154.momentumSmoothR := _root_.Lightlike.OperatorAlgebras.StoneMomentum.momentumSmoothR
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.OPRow154.momentumSmoothR_domain := _root_.Lightlike.OperatorAlgebras.StoneMomentum.momentumSmoothR_domain
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.OPRow154.momentumSmoothR_isEssentiallySelfAdjoint := _root_.Lightlike.OperatorAlgebras.StoneMomentum.momentumSmoothR_isEssentiallySelfAdjoint
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.OPRow154.momentumSmoothR_le := _root_.Lightlike.OperatorAlgebras.StoneMomentum.momentumSmoothR_le
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.OPRow154.momentumSmoothR_ofCS := _root_.Lightlike.OperatorAlgebras.StoneMomentum.momentumSmoothR_ofCS
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.OPRow154.momentumSmoothR_unique_selfAdjoint_extension := _root_.Lightlike.OperatorAlgebras.StoneMomentum.momentumSmoothR_unique_selfAdjoint_extension
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.OPRow154.stone_theorem := _root_.Lightlike.OperatorAlgebras.StoneMomentum.stone_theorem
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.OPRow154.translationGroup_eq_spectralGroup := _root_.Lightlike.OperatorAlgebras.StoneMomentum.translationGroup_eq_spectralGroup
