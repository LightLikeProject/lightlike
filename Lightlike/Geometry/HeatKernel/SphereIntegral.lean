import Mathlib
import Lightlike.Geometry.HeatKernel.SphereCurvatureEverywhere
import Lightlike.Geometry.HeatKernel.SphereCurvatureTie

/-!
# `a₁ = (4π)^{-1} ∫ R/6` on the round 2-sphere, with the integral computed

The round unit 2-sphere is described by its stereographic chart from the north pole: the chart covers the sphere minus
one point, a null set, and in it the round metric is `g = f · δ` with `f(y) = 4/(1 + |y|²)²` (`confMetric (stereoF 2)`).
Its Riemannian measure is `√(det g) dy` (`sphere2Measure`), of total mass `4π` (`sphere2Measure_univ`), the same as
Mathlib's surface measure of the unit sphere of `ℝ³` (`sphere2Measure_univ_eq_toSphere`), an independent check that the
chart density is the Riemannian measure.

The scalar curvature is `2` at every point (`scalarCurvature_stereo_two_everywhere`), so `∫ R = 8π`
(`integral_scalarCurvature_sphere2`), and the heat-trace coefficient `a₁` of the round sphere is
`(4π)^{-1} ∫ R/6 = 1/3` with the integral taken over the sphere with its Riemannian measure (`sphere2_a1_integral`).
-/

open MeasureTheory Set Lightlike Filter Topology
open scoped ENNReal

noncomputable section

namespace Lightlike.HeatKernel

/-- **The Riemannian density** `√(det g)` of the round metric `g = f · δ` of the unit 2-sphere in the stereographic
chart. -/
def sphere2Density (y : Fin 2 → ℝ) : ℝ := Real.sqrt (confMetric (stereoF 2) y).det

/-- **The Riemannian measure of the round unit 2-sphere** in the stereographic chart, `√(det g) dy`. The chart covers
the sphere minus the north pole, a null set, so this is the Riemannian measure of the whole round sphere. -/
def sphere2Measure : Measure (Fin 2 → ℝ) := volume.withDensity fun y => ENNReal.ofReal (sphere2Density y)

lemma stereoF_two_pos (y : Fin 2 → ℝ) : 0 < stereoF 2 y := by
  unfold stereoF; have := stereoQ_pos (n := 2) y; unfold stereoQ at this; positivity

lemma sphere2Density_eq (y : Fin 2 → ℝ) : sphere2Density y = stereoF 2 y := by
  unfold sphere2Density confMetric
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Real.sqrt_sq (stereoF_two_pos y).le]

/-- `∫₀^∞ 4r/(1 + r²)² dr = 2`. -/
lemma integral_Ioi_sphere_radial : ∫ r in Ioi (0 : ℝ), 4 * r / (1 + r ^ 2) ^ 2 = 2 := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun r : ℝ => -2 / (1 + r ^ 2)) (4 * x / (1 + x ^ 2) ^ 2) x := by
    intro x _
    have hq : (1 + x ^ 2) ≠ 0 := by positivity
    have h := ((hasDerivAt_pow 2 x).const_add 1).inv hq
    convert h.const_mul (-2) using 1
    · funext r; simp [div_eq_mul_inv]
    · field_simp; ring
  have hlim : Tendsto (fun r : ℝ => -2 / (1 + r ^ 2)) atTop (𝓝 0) := by
    have : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num))
    exact Tendsto.div_atTop tendsto_const_nhds this
  have hint : IntegrableOn (fun x : ℝ => 4 * x / (1 + x ^ 2) ^ 2) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x hx => by have := hx.out; positivity) hlim
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  norm_num

lemma integrableOn_Ioi_sphere_radial : IntegrableOn (fun x : ℝ => 4 * x / (1 + x ^ 2) ^ 2) (Ioi 0) := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun r : ℝ => -2 / (1 + r ^ 2)) (4 * x / (1 + x ^ 2) ^ 2) x := by
    intro x _
    have hq : (1 + x ^ 2) ≠ 0 := by positivity
    have h := ((hasDerivAt_pow 2 x).const_add 1).inv hq
    convert h.const_mul (-2) using 1
    · funext r; simp [div_eq_mul_inv]
    · field_simp; ring
  have hlim : Tendsto (fun r : ℝ => -2 / (1 + r ^ 2)) atTop (𝓝 0) := by
    have : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num))
    exact Tendsto.div_atTop tendsto_const_nhds this
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x hx => by have := hx.out; positivity) hlim

/-- **The area of the round unit 2-sphere is `4π`**: `∫ 4/(1 + |y|²)² dy = 4π` over the stereographic chart. -/
theorem sphere2Measure_univ : sphere2Measure univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [sphere2Measure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [sphere2Density_eq]
  set g : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (4 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2) with hg
  have hfun : (fun y : Fin 2 → ℝ => ENNReal.ofReal (stereoF 2 y)) = fun y => g (MeasurableEquiv.finTwoArrow y) := by
    funext y; simp [hg, stereoF, Fin.sum_univ_two, MeasurableEquiv.finTwoArrow, add_assoc]
  rw [hfun, (volume_preserving_finTwoArrow ℝ).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
    ← lintegral_comp_polarCoord_symm, polarCoord_target]
  have hpt : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • g (polarCoord.symm p) = ENNReal.ofReal (4 * p.1 / (1 + p.1 ^ 2) ^ 2) * 1 := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    simp only [hg, polarCoord_symm_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_mul hr.le]
    congr 1
    have : 1 + (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = 1 + p.1 ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq p.2]
    rw [this]; ring
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpt, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  have hprod := lintegral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioo (-Real.pi) Real.pi))
    (f := fun r : ℝ => ENNReal.ofReal (4 * r / (1 + r ^ 2) ^ 2)) (g := fun _ : ℝ => (1 : ℝ≥0∞))
    (by fun_prop) aemeasurable_const
  rw [hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal integrableOn_Ioi_sphere_radial
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by have := hx.out; positivity),
    integral_Ioi_sphere_radial, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo, one_mul, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

instance : IsFiniteMeasure sphere2Measure := ⟨by rw [sphere2Measure_univ]; exact ENNReal.ofReal_lt_top⟩

lemma sphere2Measure_real_univ : sphere2Measure.real univ = 4 * Real.pi := by
  rw [measureReal_def, sphere2Measure_univ, ENNReal.toReal_ofReal (by positivity)]

/-- **The chart measure is Mathlib's surface measure of the unit sphere of `ℝ³`**: both give the area `4π`
(`Measure.toSphere`, the measure of the sphere induced by the volume of `ℝ³`). -/
theorem sphere2Measure_univ_eq_toSphere :
    sphere2Measure univ = (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ := by
  rw [sphere2Measure_univ, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- **The total scalar curvature of the round unit 2-sphere is `8π`** (`= 4π χ(S²)`, Gauss–Bonnet). -/
theorem integral_scalarCurvature_sphere2 :
    ∫ y, scalarCurvature (confMetric (stereoF 2)) y ∂sphere2Measure = 8 * Real.pi := by
  simp only [scalarCurvature_stereo_two_everywhere, integral_const, sphere2Measure_real_univ, smul_eq_mul]
  ring

/-- **`a₁ = (4π)^{-1} ∫ R/6` on the round unit 2-sphere**, with `R` the scalar curvature of the round metric at every
point and the integral over the sphere with its Riemannian measure (the stereographic chart covers the sphere minus the
north pole, a null set; `sphere2Measure`), for any expansion of the heat trace of the round sphere to order `≥ 2`. -/
theorem sphere2_a1_integral {a : ℕ → ℝ} (ha : HasHeatExpansionTo 2 3 sphereTrace a) :
    a 1 = (4 * Real.pi)⁻¹ * ∫ y, scalarCurvature (confMetric (stereoF 2)) y / 6 ∂sphere2Measure := by
  rw [sphere2_a1_curv ha, scalarCurvature_stereo_two]
  simp only [scalarCurvature_stereo_two_everywhere, integral_const, sphere2Measure_real_univ, smul_eq_mul]
  have hπ : (0 : ℝ) < 4 * Real.pi := by positivity
  norm_num [Real.rpow_neg_one]
  field_simp
  ring

/-- **Non-vacuity**: the round 2-sphere's heat trace has an expansion to order `2` (`hasHeatExpansionTo_sphereTrace_curv`),
and its `a₁` is `(4π)^{-1} ∫ R/6`. -/
theorem sphere2_a1_integral_exists :
    ∃ a : ℕ → ℝ, HasHeatExpansionTo 2 3 sphereTrace a ∧
      a 1 = (4 * Real.pi)⁻¹ * ∫ y, scalarCurvature (confMetric (stereoF 2)) y / 6 ∂sphere2Measure :=
  ⟨_, hasHeatExpansionTo_sphereTrace_curv, sphere2_a1_integral hasHeatExpansionTo_sphereTrace_curv⟩

/-- **The density matters**: without the factor `√(det g)` the flat measure of the chart gives the sphere infinite area,
so `∫ R/6` against it is not the curvature integral of the round sphere. -/
theorem volume_univ_chart_eq_top : (volume : Measure (Fin 2 → ℝ)) univ = ∞ :=
  MeasureTheory.measure_univ_of_isAddLeftInvariant _

end Lightlike.HeatKernel
