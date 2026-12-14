import Lightlike.Gauge.Reduction.LevelSet
import Lightlike.Tests.Constraints

/-!
# The particle on a circle as a regular level set

The constraint map `(p, q) ↦ (|q|² - 1, ⟨p, q⟩) : ℝ² × ℝ² → ℝ²` of the particle on a circle is smooth, its
zero set is the constraint surface, and `0` is a regular value, so the regular value theorem applies to the
surface.
-/

open scoped Manifold ContDiff
open Manifold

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

end

end Lightlike.Gauge.Reduction
