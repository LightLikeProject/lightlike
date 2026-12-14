import Lightlike.Gauge.Reduction.LevelSet
import Lightlike.Tests.Constraints
import Lightlike.Gauge.ConstraintCount

/-!
# The particle on a circle as a regular level set

The constraint map `(p, q) ↦ (|q|² - 1, ⟨p, q⟩) : ℝ² × ℝ² → ℝ²` of the particle on a circle is smooth, its
zero set is the constraint surface, and `0` is a regular value, so the regular value theorem applies to the
surface.
-/

open scoped Manifold ContDiff
open Manifold
open scoped RealInnerProductSpace

namespace Lightlike.Gauge.Reduction

noncomputable section

/-- **GC4/t1, regularity.** The particle on a circle: the constraint map
`x = (p, q) ↦ (|q|² - 1, ⟨p, q⟩) : ℝ² × ℝ² → ℝ²` is smooth, its zero set is the constraint surface, and
`0` is a regular value of it: at every point of the surface its differential is onto. These are the
hypotheses of the regular value theorem (T-GC4-P2) for the surface. -/
theorem circle_constraintMap_isRegular :
    ContMDiff 𝓘(ℝ, Plane × Plane) 𝓘(ℝ, Fin 2 → ℝ) ∞
        (fun x : Plane × Plane => fun a => circleConstraints a x.1 x.2) ∧
      (fun x : Plane × Plane => fun a => circleConstraints a x.1 x.2) ⁻¹' {0} =
        constraintSet circleConstraints ∧
      ∀ x : Plane × Plane, (fun a => circleConstraints a x.1 x.2) = 0 →
        Function.Surjective (mfderiv 𝓘(ℝ, Plane × Plane) 𝓘(ℝ, Fin 2 → ℝ)
          (fun x : Plane × Plane => fun a => circleConstraints a x.1 x.2) x) := by
  have e0 : ∀ p q : Plane, circleConstraints 0 p q = inner ℝ q q - 1 := fun p q => by simp [circleConstraints]
  have e1 : ∀ p q : Plane, circleConstraints 1 p q = inner ℝ p q := fun p q => by simp [circleConstraints]
  refine ⟨?_, ?_, ?_⟩
  · rw [contMDiff_iff_contDiff]
    refine contDiff_pi.2 fun a => ?_
    fin_cases a
    · simp only [Fin.zero_eta, e0]
      exact (contDiff_snd.inner ℝ contDiff_snd).sub contDiff_const
    · simp only [Fin.mk_one, e1]
      exact contDiff_fst.inner ℝ contDiff_snd
  · ext x
    simp [constraintSet, funext_iff]
  · intro x hx
    have h0 : inner ℝ x.2 x.2 = 1 := by
      have := congrFun hx 0
      simp only [e0, Pi.zero_apply] at this
      linarith
    have h1 : inner ℝ x.1 x.2 = 0 := by
      have := congrFun hx 1
      simpa only [e1, Pi.zero_apply] using this
    let D : Fin 2 → (Plane × Plane →L[ℝ] ℝ) := fun a => if a = 0 then
        (fderivInnerCLM ℝ (x.2, x.2)).comp ((ContinuousLinearMap.snd ℝ Plane Plane).prod
          (ContinuousLinearMap.snd ℝ Plane Plane))
      else (fderivInnerCLM ℝ (x.1, x.2)).comp ((ContinuousLinearMap.fst ℝ Plane Plane).prod
          (ContinuousLinearMap.snd ℝ Plane Plane))
    have hD : HasFDerivAt (fun x : Plane × Plane => fun a => circleConstraints a x.1 x.2)
        (ContinuousLinearMap.pi D) x := by
      refine hasFDerivAt_pi'' fun a => ?_
      fin_cases a
      · simp only [Fin.zero_eta, e0]
        have := (hasFDerivAt_snd (p := x)).inner ℝ (hasFDerivAt_snd (p := x))
        exact this.sub_const 1
      · simp only [Fin.mk_one, e1]
        exact (hasFDerivAt_fst (p := x)).inner ℝ (hasFDerivAt_snd (p := x))
    rw [hD.hasMFDerivAt.mfderiv]
    intro w
    refine ⟨((w 1) • x.2, (w 0 / 2) • x.2), ?_⟩
    funext a
    fin_cases a
    · show D 0 ((w 1) • x.2, (w 0 / 2) • x.2) = w 0
      simp only [D, if_true, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_snd', fderivInnerCLM_apply, real_inner_smul_left, real_inner_smul_right, h0]
      ring
    · show D 1 ((w 1) • x.2, (w 0 / 2) • x.2) = w 1
      simp only [D, show (1 : Fin 2) ≠ 0 by decide, if_false, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        fderivInnerCLM_apply, real_inner_smul_left, real_inner_smul_right, h0, h1]
      ring

/-- The circle's constraint map `x ↦ (a ↦ φ_a(x))`. -/
abbrev circleMap : Plane × Plane → (Fin 2 → ℝ) := fun x a => circleConstraints a x.1 x.2

/-- The differential of the circle's constraint map at `x`, componentwise: the derivative of `|q|² - 1` and of
`⟨p, q⟩`. -/
noncomputable def circleDiff (x : Plane × Plane) : Fin 2 → (Plane × Plane →L[ℝ] ℝ) := fun a =>
  if a = 0 then (fderivInnerCLM ℝ (x.2, x.2)).comp ((ContinuousLinearMap.snd ℝ Plane Plane).prod
      (ContinuousLinearMap.snd ℝ Plane Plane))
  else (fderivInnerCLM ℝ (x.1, x.2)).comp ((ContinuousLinearMap.fst ℝ Plane Plane).prod
      (ContinuousLinearMap.snd ℝ Plane Plane))

theorem circleMap_hasFDerivAt (x : Plane × Plane) :
    HasFDerivAt circleMap (ContinuousLinearMap.pi (circleDiff x)) x := by
  have e0 : ∀ p q : Plane, circleConstraints 0 p q = ⟪q, q⟫ - 1 := fun p q => by simp [circleConstraints]
  have e1 : ∀ p q : Plane, circleConstraints 1 p q = ⟪p, q⟫ := fun p q => by simp [circleConstraints]
  refine hasFDerivAt_pi'' fun a => ?_
  fin_cases a
  · simp only [Fin.zero_eta, e0]
    exact ((hasFDerivAt_snd (p := x)).inner ℝ (hasFDerivAt_snd (p := x))).sub_const 1
  · simp only [Fin.mk_one, e1]
    exact (hasFDerivAt_fst (p := x)).inner ℝ (hasFDerivAt_snd (p := x))

/-- **The kernel of the differential of the constraint map is the tangent space `T` of the constraint
surface** (the common kernel of the constraint gradients). -/
theorem ker_circleDiff (x : Plane × Plane) :
    LinearMap.ker (ContinuousLinearMap.pi (circleDiff x)).toLinearMap =
      tangentSub circleConstraints x.1 x.2 := by
  obtain ⟨p, q⟩ := x
  have g0 : phaseGrad (circleConstraints 0) p q = (0, (2 : ℝ) • q) := by
    have h00 : HasGradientAt (fun p' : Plane => circleConstraints 0 p' q) 0 p := by
      simpa [circleConstraints] using (hasGradientAt_const (c := ⟪q, q⟫ - 1) (x := p))
    have h0q : HasGradientAt (fun q' : Plane => circleConstraints 0 p q') ((2 : ℝ) • q) q := by
      simpa [circleConstraints] using (hasGradientAt_inner_self (F := Plane) q).sub
        (hasGradientAt_const (c := (1 : ℝ)) (x := q))
    simp [phaseGrad, h00.gradient, h0q.gradient]
  have g1 : phaseGrad (circleConstraints 1) p q = (q, p) := by
    have h1p : HasGradientAt (fun p' : Plane => circleConstraints 1 p' q) q p := by
      simpa [circleConstraints] using hasGradientAt_inner_right (F := Plane) q p
    have h1q : HasGradientAt (fun q' : Plane => circleConstraints 1 p q') p q := by
      simpa [circleConstraints] using hasGradientAt_inner_left (F := Plane) p q
    simp [phaseGrad, h1p.gradient, h1q.gradient]
  ext v
  rw [LinearMap.mem_ker, mem_tangentSub_iff, Fin.forall_fin_two, g0, g1]
  simp only [ContinuousLinearMap.coe_coe, funext_iff, Pi.zero_apply, Fin.forall_fin_two,
    ContinuousLinearMap.pi_apply, circleDiff, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', fderivInnerCLM_apply, pairing, inner_zero_left, zero_add,
    real_inner_smul_left]
  rw [real_inner_comm v.2 q, real_inner_comm v.1 q]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩; exact ⟨by linarith, by linarith⟩

/-- **GC4/t1.** The particle on a circle: the constraint surface `{|q|² = 1, ⟨p, q⟩ = 0}` in
`T^*ℝ² = ℝ² × ℝ²` is an embedded submanifold of dimension 2 on which the restriction of the symplectic
form `gradForm` is nondegenerate: the reduced phase space of these second-class constraints, of
dimension 2. -/
theorem circle_reducedSpace_isSymplectic :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (_ : ChartedSpace F (constraintSet circleConstraints)),
      Module.finrank ℝ F = 2 ∧
      IsManifold 𝓘(ℝ, F) ∞ (constraintSet circleConstraints) ∧
      IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, Plane × Plane) ∞
        (Subtype.val : constraintSet circleConstraints → Plane × Plane) ∧
      ∀ (z : constraintSet circleConstraints) (u : F),
        (∀ v : F, gradForm
            (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, Plane × Plane) (Subtype.val : constraintSet circleConstraints → _) z u)
            (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, Plane × Plane) (Subtype.val : constraintSet circleConstraints → _) z v)
            = 0) → u = 0 := by
  obtain ⟨hc, hpre, hreg⟩ := circle_constraintMap_isRegular
  obtain ⟨-, F, i1, i2, cs, -, hdim, hman, hemb, htan⟩ :=
    regularLevelSet_isSubmanifold_vector circleMap hc 0 hreg
  rw [← hpre]
  refine ⟨F, i1, i2, cs, ?_, hman, hemb, ?_⟩
  · -- a point of the surface: `p = 0`, `q = e₀`
    have hne : (circleMap ⁻¹' {0}).Nonempty := by
      refine ⟨(0, EuclideanSpace.single 0 1), ?_⟩
      rw [hpre, circle_mem_constraintSet]
      simp
    have h := hdim hne
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_fin_fun] at h
    omega
  · intro z u hu
    have hinj := hemb.isImmersion.mfderiv_injective (by simp) z
    apply hinj
    erw [map_zero]
    set w : Plane × Plane := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, Plane × Plane)
      (Subtype.val : circleMap ⁻¹' {0} → Plane × Plane) z u with hw
    -- `w` is tangent to the surface
    have hD : mfderiv 𝓘(ℝ, Plane × Plane) 𝓘(ℝ, Fin 2 → ℝ) circleMap (z : Plane × Plane) =
        ContinuousLinearMap.pi (circleDiff z) := (circleMap_hasFDerivAt z).hasMFDerivAt.mfderiv
    have hT : ∀ y : F, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, Plane × Plane)
        (Subtype.val : circleMap ⁻¹' {0} → Plane × Plane) z y ∈
          tangentSub circleConstraints (z : Plane × Plane).1 (z : Plane × Plane).2 := by
      intro y
      rw [← ker_circleDiff]
      have h := htan z
      have hy : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, Plane × Plane) (Subtype.val : circleMap ⁻¹' {0} → Plane × Plane) z y ∈
          LinearMap.range (dmap (F := F) (W := Plane × Plane)
            (Subtype.val : circleMap ⁻¹' {0} → Plane × Plane) z).toLinearMap := ⟨y, rfl⟩
      rw [h] at hy
      unfold dmap at hy
      rwa [hD] at hy
    -- and `Ω`-orthogonal to the tangent space
    have hO : w ∈ (gradForm : LinearMap.BilinForm ℝ (Plane × Plane)).orthogonal
        (tangentSub circleConstraints (z : Plane × Plane).1 (z : Plane × Plane).2) := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro y hy
      -- the tangent space is the range of the differential of the inclusion
      have hr := htan z
      have hy' : y ∈ LinearMap.range (dmap (F := F) (W := Plane × Plane)
          (Subtype.val : circleMap ⁻¹' {0} → Plane × Plane) z).toLinearMap := by
        rw [hr]; unfold dmap; rw [hD, ker_circleDiff]; exact hy
      obtain ⟨v, rfl⟩ := hy'
      have := hu v
      show gradForm _ w = 0
      have hanti : ∀ a b : Plane × Plane, gradForm a b = -gradForm b a := by
        intro a b; simp only [gradForm, LinearMap.mk₂_apply]; rw [real_inner_comm a.2, real_inner_comm a.1]; ring
      rw [hanti, hw, neg_eq_zero]
      exact this
    rw [tangentSub_orthogonal] at hO
    have hmem : w ∈ tangentSub circleConstraints (z : Plane × Plane).1 (z : Plane × Plane).2 ⊓
        hamSpan circleConstraints (z : Plane × Plane).1 (z : Plane × Plane).2 := ⟨hT u, hO⟩
    rw [tangentSub_inf_hamSpan] at hmem
    have hdet : (bracketMatrix circleConstraints (z : Plane × Plane).1 (z : Plane × Plane).2).det ≠ 0 :=
      circle_isSecondClass _ (hpre ▸ z.2)
    have hk : LinearMap.ker (bracketMatrix circleConstraints (z : Plane × Plane).1
        (z : Plane × Plane).2).mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      have hu' : IsUnit (bracketMatrix circleConstraints (z : Plane × Plane).1 (z : Plane × Plane).2).det :=
        isUnit_iff_ne_zero.mpr hdet
      have := congrArg (fun v => (bracketMatrix circleConstraints (z : Plane × Plane).1
        (z : Plane × Plane).2)⁻¹.mulVec v) hc
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu'] using this
    rw [hk, Submodule.map_bot, Submodule.mem_bot] at hmem
    exact hmem

end

end Lightlike.Gauge.Reduction
