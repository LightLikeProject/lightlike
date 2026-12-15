import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.SphericalSurjective
import Lightlike.Lorentz.SL2RPlancherel.KKChain
import Lightlike.Lorentz.SL2RPlancherel.PolarIntegral

/-!
# `K`-biinvariant functions on `SL(2,ℝ)` and `L²(1, ∞)`

The function `v(g) = ½ Σ g_ij²` is `K`-biinvariant, `K = SO(2)`, and `v(k_α a_ξ k_θ) = cosh ξ`
(`coshRadius_polar`). By the polar integration formula for the Haar measure,
`∫ G(v(g)) dg = 4π² ∫_{v>1} G(v) dv` (`lintegral_haarR_coshRadius`): the image of `haarR` under `v`
is `4π²` times Lebesgue measure on `(1, ∞)` (`map_coshRadius_haarR`). Hence
`F ↦ (2π)⁻¹ F ∘ v` is a linear isometry `L²(1, ∞) → L²(SL(2,ℝ))` whose values are `K`-biinvariant
(`biLift`, `coeFn_biLift`, `coshRadius_rot_mul_mul_rot`), and the spherical Plancherel isometry
`sphericalL2Equiv` is an isometry on these `K`-biinvariant functions
(`norm_biLift_eq_norm_sphericalL2Equiv`). Milestone HA3.

## Main results

* `lintegral_haarR_coshRadius`, `map_coshRadius_haarR`: radial integration on `SL(2,ℝ)`.
* `biLift`: the isometric lift of `L²(1, ∞)` to `K`-biinvariant functions in `L²(SL(2,ℝ))`.
* `norm_biLift_eq_norm_sphericalL2Equiv`: `‖F ∘ v / (2π)‖_{L²(G)} = ‖sphericalL2Equiv F‖`.
-/

open MeasureTheory Set Lightlike.Lorentz.SL2R
open scoped ENNReal

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

/-- `v(g) = ½ Σ g_ij²`; on the hyperbolic plane it is the hyperbolic cosine of the distance
from `i` to `g · i`. -/
def coshRadius (g : SL2R) : ℝ := sumSq g / 2

/-- `v` is continuous. -/
lemma continuous_coshRadius : Continuous coshRadius := continuous_sumSq.div_const 2

/-- `v` is measurable. -/
lemma measurable_coshRadius : Measurable coshRadius := continuous_coshRadius.measurable

/-- `v(k_α a_ξ k_θ) = cosh ξ`. -/
lemma coshRadius_polar (α ξ θ : ℝ) : coshRadius (rot α * aR ξ * rot θ) = Real.cosh ξ := by
  rw [coshRadius, sumSq_polar]
  ring

/-- `Σ g_ij²` is invariant under left multiplication by a rotation. -/
lemma sumSq_rot_mul (α : ℝ) (g : SL2R) : sumSq (rot α * g) = sumSq g := by
  have ha := Real.sin_sq_add_cos_sq α
  simp [sumSq, Matrix.mul_apply, Fin.sum_univ_two, rot]
  linear_combination (g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2) * ha

/-- `Σ g_ij²` is invariant under right multiplication by a rotation. -/
lemma sumSq_mul_rot (θ : ℝ) (g : SL2R) : sumSq (g * rot θ) = sumSq g := by
  have hb := Real.sin_sq_add_cos_sq θ
  simp [sumSq, Matrix.mul_apply, Fin.sum_univ_two, rot]
  linear_combination (g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2) * hb

/-- **`v` is `K`-biinvariant**: `v(k_α g k_θ) = v(g)`. -/
lemma coshRadius_rot_mul_mul_rot (α θ : ℝ) (g : SL2R) :
    coshRadius (rot α * g * rot θ) = coshRadius g := by
  simp only [coshRadius, sumSq_mul_rot, sumSq_rot_mul]

/-- The substitution `v = cosh ξ` on `(1, ∞)`. -/
lemma lintegral_Ioi_one_eq_cosh (G : ℝ → ℝ≥0∞) :
    ∫⁻ v in Ioi (1 : ℝ), G v =
      ∫⁻ ξ in Ioi (0 : ℝ), ENNReal.ofReal (Real.sinh ξ) * G (Real.cosh ξ) := by
  have himg : Real.cosh '' Ioi 0 = Ioi 1 := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact Real.one_lt_cosh.2 (ne_of_gt hr)
    · intro ht
      exact ⟨Real.arcosh t, Real.arcosh_pos ht, Real.cosh_arcosh (le_of_lt ht)⟩
  have key := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
    (f := Real.cosh) (f' := Real.sinh) (fun r _ => (Real.hasDerivAt_cosh r).hasDerivWithinAt)
    (Real.cosh_injOn.mono Ioi_subset_Ici_self) G
  rw [himg] at key
  rw [key]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [abs_of_pos (Real.sinh_pos_iff.2 hr)]

/-- **Radial integration on `SL(2,ℝ)`**: `∫ G(v(g)) dg = 4π² ∫_{v>1} G(v) dv`. -/
theorem lintegral_haarR_coshRadius {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ g, G (coshRadius g) ∂haarR =
      ENNReal.ofReal (4 * Real.pi ^ 2) * ∫⁻ v in Ioi (1 : ℝ), G v := by
  have hP := lintegral_haarR_polar (hG.comp measurable_coshRadius)
  simp only [Function.comp_apply] at hP
  rw [hP]
  simp only [coshRadius_polar, setLIntegral_const, Real.volume_Ioc, sub_zero]
  have hI : ∀ ξ : ℝ, ENNReal.ofReal (Real.sinh ξ) * (G (Real.cosh ξ) * ENNReal.ofReal (2 * Real.pi)) =
      ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (Real.sinh ξ) * G (Real.cosh ξ)) := fun ξ => by
    ring
  simp_rw [hI]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Real.volume_Ioo,
    ← lintegral_Ioi_one_eq_cosh, show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring]
  have e : ENNReal.ofReal (4 * Real.pi ^ 2) =
      2 * ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal Real.pi := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [e]
  ring

/-- **The image of the Haar measure under `v`** is `4π²` times Lebesgue measure on `(1, ∞)`. -/
theorem map_coshRadius_haarR :
    haarR.map coshRadius = ENNReal.ofReal (4 * Real.pi ^ 2) • volume.restrict (Ioi (1 : ℝ)) := by
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  rw [lintegral_map hG measurable_coshRadius, lintegral_haarR_coshRadius hG,
    lintegral_smul_measure, smul_eq_mul]

/-- The weight `4π²` of `map_coshRadius_haarR` is finite. -/
lemma ofReal_four_pi_sq_ne_top : ENNReal.ofReal (4 * Real.pi ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top

/-- `F ∘ v` is square integrable on `SL(2,ℝ)` for `F ∈ L²(1, ∞)`. -/
lemma memLp_comp_coshRadius (F : Lp ℂ 2 (volume.restrict (Ioi (1 : ℝ)))) :
    MemLp (fun g => ((2 * Real.pi : ℂ))⁻¹ • F (coshRadius g)) 2 haarR := by
  have hF : MemLp F 2 (haarR.map coshRadius) := by
    rw [map_coshRadius_haarR]
    exact (Lp.memLp F).smul_measure ofReal_four_pi_sq_ne_top
  exact ((memLp_map_measure_iff hF.aestronglyMeasurable measurable_coshRadius.aemeasurable).1 hF).const_smul ((2 * Real.pi : ℂ))⁻¹

/-- Almost-everywhere statements on `(1, ∞)` pull back along `v`. -/
lemma ae_comp_coshRadius {p : ℝ → Prop} (h : ∀ᵐ v ∂(volume.restrict (Ioi (1 : ℝ))), p v) :
    ∀ᵐ g ∂haarR, p (coshRadius g) := by
  refine ae_of_ae_map measurable_coshRadius.aemeasurable ?_
  rw [map_coshRadius_haarR]
  exact Measure.ae_smul_measure h _

/-- The norm of `(2π)⁻¹ F ∘ v` in `L²(SL(2,ℝ))` is the norm of `F` in `L²(1, ∞)`. -/
lemma eLpNorm_comp_coshRadius (F : Lp ℂ 2 (volume.restrict (Ioi (1 : ℝ)))) :
    eLpNorm (fun g => ((2 * Real.pi : ℂ))⁻¹ • F (coshRadius g)) 2 haarR =
      eLpNorm F 2 (volume.restrict (Ioi (1 : ℝ))) := by
  have hF : AEStronglyMeasurable F (haarR.map coshRadius) := by
    rw [map_coshRadius_haarR]
    exact (Lp.aestronglyMeasurable F).smul_measure _
  rw [show (fun g => ((2 * Real.pi : ℂ))⁻¹ • F (coshRadius g)) =
      ((2 * Real.pi : ℂ))⁻¹ • (F ∘ coshRadius) from rfl, eLpNorm_const_smul,
    ← eLpNorm_map_measure hF measurable_coshRadius.aemeasurable, map_coshRadius_haarR,
    eLpNorm_smul_measure_of_ne_top (by norm_num)]
  case hf => exact Lp.aestronglyMeasurable F
  have hc : (ENNReal.ofReal (4 * Real.pi ^ 2)) ^ (1 / (2 : ℝ≥0∞)).toReal =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [show (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      show 4 * Real.pi ^ 2 = (2 * Real.pi) ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hc, smul_eq_mul, ← mul_assoc]
  have hn : ‖((2 * Real.pi : ℂ))⁻¹‖ₑ * ENNReal.ofReal (2 * Real.pi) = 1 := by
    have hnorm : ‖((2 * Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv]
      simp [abs_of_pos Real.pi_pos]
    rw [← ofReal_norm, hnorm, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [hn, one_mul]

/-- **The `K`-biinvariant lift** `L²(1, ∞) → L²(SL(2,ℝ))`, `F ↦ (2π)⁻¹ F ∘ v`, a linear isometry. -/
def biLift : Lp ℂ 2 (volume.restrict (Ioi (1 : ℝ))) →ₗᵢ[ℂ] Lp ℂ 2 haarR where
  toFun F := (memLp_comp_coshRadius F).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [ae_comp_coshRadius (Lp.coeFn_add F G)] with g hg
    simp only [hg, Pi.add_apply, smul_add]
  map_smul' c F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [ae_comp_coshRadius (Lp.coeFn_smul c F)] with g hg
    simp only [hg, Pi.smul_apply, smul_comm c]
  norm_map' F := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def]
    rw [eLpNorm_congr_ae (memLp_comp_coshRadius F).coeFn_toLp, eLpNorm_comp_coshRadius]

/-- `biLift F` is the class of the `K`-biinvariant function `g ↦ (2π)⁻¹ F(v(g))`. -/
theorem coeFn_biLift (F : Lp ℂ 2 (volume.restrict (Ioi (1 : ℝ)))) :
    biLift F =ᵐ[haarR] fun g => ((2 * Real.pi : ℂ))⁻¹ • F (coshRadius g) :=
  (memLp_comp_coshRadius F).coeFn_toLp

/-- **The spherical Plancherel isometry on `K`-biinvariant functions**: for `F ∈ L²(1, ∞)`, the
`K`-biinvariant function `f = (2π)⁻¹ F ∘ v` on `SL(2,ℝ)` has
`‖f‖_{L²(SL(2,ℝ))} = ‖sphericalL2Equiv F‖_{L²(0, ∞)}`, the spherical transform with the density
`ρ tanh(πρ)`; `sphericalL2Equiv` is onto. -/
theorem norm_biLift_eq_norm_sphericalL2Equiv (F : Lp ℂ 2 (volume.restrict (Ioi (1 : ℝ)))) :
    ‖biLift F‖ = ‖sphericalL2Equiv F‖ := by
  rw [biLift.norm_map, sphericalL2Equiv.norm_map]

end Lightlike.Lorentz.SL2RPlancherel
