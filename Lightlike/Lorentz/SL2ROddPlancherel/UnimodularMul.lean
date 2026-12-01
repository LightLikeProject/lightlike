import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.KKL2

/-!
# Multiplication of `L²(0, ∞)` by a unimodular function

`mulU ω` multiplies a vector of `L²(0, ∞)` by a measurable function `ω` of modulus one on `(0, ∞)`; it is a linear isometry.
It is the isometry that removes the phase of a block output of the Plancherel formula, so that the output becomes the
matrix coefficient of a principal series times a positive density.
-/

open MeasureTheory Set Complex Filter Topology

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

section MulU

variable (ω : ℝ → ℂ) (hm : Measurable ω) (h1 : ∀ ρ : ℝ, 0 < ρ → ‖ω ρ‖ = 1)

include h1 in
lemma ae_norm_eq_one_Ioi : ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))), ‖ω ρ‖ = 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
  exact h1 ρ hρ

include hm h1 in
lemma memLp_mulU (f : L2Ioi) : MemLp (fun ρ => ω ρ * (f : ℝ → ℂ) ρ) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (Lp.memLp f).of_le (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (by
      filter_upwards [ae_norm_eq_one_Ioi ω h1] with ρ hρ
      rw [norm_mul, hρ, one_mul])

/-- **Multiplication by a unimodular function** `ω` on `L²(0, ∞)`: `(mulU ω f)(ρ) = ω(ρ) f(ρ)`. -/
def mulU : L2Ioi →ₗᵢ[ℂ] L2Ioi where
  toFun f := (memLp_mulU ω hm h1 f).toLp _
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_mulU ω hm h1 (f + g)),
      Lp.coeFn_add ((memLp_mulU ω hm h1 f).toLp _) ((memLp_mulU ω hm h1 g).toLp _),
      MemLp.coeFn_toLp (memLp_mulU ω hm h1 f), MemLp.coeFn_toLp (memLp_mulU ω hm h1 g),
      Lp.coeFn_add f g] with ρ e1 e2 e3 e4 e5
    rw [e1, e2, Pi.add_apply, e3, e4, e5, Pi.add_apply, mul_add]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_mulU ω hm h1 (c • f)),
      Lp.coeFn_smul c ((memLp_mulU ω hm h1 f).toLp _), MemLp.coeFn_toLp (memLp_mulU ω hm h1 f),
      Lp.coeFn_smul c f] with ρ e1 e2 e3 e4
    simp only [RingHom.id_apply]
    rw [e1, e2, Pi.smul_apply, e3, e4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' f := by
    show ‖(memLp_mulU ω hm h1 f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (Lp.aestronglyMeasurable f) ?_
    filter_upwards [ae_norm_eq_one_Ioi ω h1] with ρ hρ
    rw [norm_mul, hρ, one_mul]

include hm h1 in
/-- **The value of `mulU`**: `(mulU ω f)(ρ) = ω(ρ) f(ρ)` almost everywhere. -/
lemma coeFn_mulU (f : L2Ioi) :
    (mulU ω hm h1 f : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun ρ => ω ρ * (f : ℝ → ℂ) ρ :=
  MemLp.coeFn_toLp (memLp_mulU ω hm h1 f)

end MulU

end Lightlike.Lorentz.SL2RPlancherel
