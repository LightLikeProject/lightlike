import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Regular values of an equidimensional map are dense

For a map `f : E → E` of a finite-dimensional real normed space that is differentiable on an open set `U`, the image of
the critical points `{x ∈ U | det Df(x) = 0}` is null for every additive Haar measure
(`addHaar_criticalValues_eq_zero`, the measure-zero half of Sard's theorem in equal dimension, from Mathlib's
`addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`). Hence every nonempty open set contains a regular value
(`exists_regularValue_mem`). This is the regular-value step of the degree computation of a winding number.
-/

open MeasureTheory Set

namespace Lightlike.Gauge.ChernSimons

section RegularValue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- **The critical values have measure zero**: for `f` differentiable on an open set `U`, the image of the points of
`U` where `det Df = 0` is `μ`-null. -/
theorem addHaar_criticalValues_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} {U : Set E} (hU : IsOpen U) (hf : DifferentiableOn ℝ f U) :
    μ (f '' {x ∈ U | (fderiv ℝ f x).det = 0}) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fun x => fderiv ℝ f x)
    (fun x hx => ?_) fun x hx => hx.2
  exact ((hf x hx.1).differentiableAt (hU.mem_nhds hx.1)).hasFDerivAt.hasFDerivWithinAt

/-- **Regular values are dense**: for `f` differentiable on an open set `U`, every nonempty open set `O` contains a
point `u` such that `Df` is invertible at every `x ∈ U` with `f x = u`. -/
theorem exists_regularValue_mem {f : E → E} {U : Set E} (hU : IsOpen U) (hf : DifferentiableOn ℝ f U)
    {O : Set E} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ u ∈ O, ∀ x ∈ U, f x = u → (fderiv ℝ f x).det ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hsub : O ⊆ f '' {x ∈ U | (fderiv ℝ f x).det = 0} := by
    intro u hu
    obtain ⟨x, hxU, hfx, hdet⟩ := hcon u hu
    exact ⟨x, ⟨hxU, hdet⟩, hfx⟩
  have h0 := measure_mono_null hsub (addHaar_criticalValues_eq_zero (Measure.addHaar : Measure E) hU hf)
  exact (hO.measure_pos (Measure.addHaar : Measure E) hne).ne' h0

end RegularValue

end Lightlike.Gauge.ChernSimons
