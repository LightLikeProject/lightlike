import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddCoeffRot
import Lightlike.Lorentz.SL2RPlancherel.PrincipalGroupCoeff

/-!
# Matrix coefficients of the odd principal series as functions on `SL(2,ℝ)`

For `f` integrable on `SL(2,ℝ)` the coefficient `∫ f(g) ⟪e_m, π_ν(g) e_n⟫ dg` of the odd principal series
(`piCoeffO`) is, in polar coordinates, `∫_{ξ>0} sinh ξ Φ_{m,n}(ξ) ∫∫ e^{-i((2m+1)α + (2n+1)θ)} f(k_α a_ξ k_θ) dθ dα dξ`
(`piCoeffO_eq_polar`), and for continuous compactly supported `f` the angle integral is the `K × K` component
(`integral_angles_eq_kkCoeff_weights`), `piCoeffO ν f m n = (2π)² ∫_{ξ>0} sinh ξ Φ_{m,n}(ξ) kkCoeff f (2m+1, 2n+1) ξ dξ`
(`piCoeffO_eq_kkCoeff`).
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The `(m, n)` matrix coefficient of `π_ν(f) = ∫ f(g) π_ν(g) dg` for the odd principal series. -/
def piCoeffO (ν : ℝ) (f : SL2R → ℂ) (m n : ℤ) : ℂ :=
  ∫ g, f g * inner ℂ (weightL2 1 ν m) (principalSeries 1 ν g (weightL2 1 ν n)) ∂haarR

lemma continuous_inner_principalSeries_weightL2 (ν : ℝ) (m n : ℤ) :
    Continuous fun g : SL2R => inner ℂ (weightL2 1 ν m) (principalSeries 1 ν g (weightL2 1 ν n)) :=
  continuous_const.inner (continuous_principalSeries 1 ν (weightL2 1 ν n))

lemma norm_inner_principalSeries_weightL2_le (ν : ℝ) (m n : ℤ) (g : SL2R) :
    ‖inner ℂ (weightL2 1 ν m) (principalSeries 1 ν g (weightL2 1 ν n))‖ ≤
      ‖weightL2 1 ν m‖ * ‖weightL2 1 ν n‖ :=
  calc _ ≤ ‖weightL2 1 ν m‖ * ‖principalSeries 1 ν g (weightL2 1 ν n)‖ := norm_inner_le_norm _ _
    _ = _ := by rw [principalSeries_apply, (piIso 1 ν g).norm_map]

lemma integrable_mul_inner_principalSeries_odd (ν : ℝ) {f : SL2R → ℂ} (hf : Integrable f haarR) (m n : ℤ) :
    Integrable (fun g => f g * inner ℂ (weightL2 1 ν m) (principalSeries 1 ν g (weightL2 1 ν n))) haarR :=
  hf.mul_bdd (continuous_inner_principalSeries_weightL2 ν m n).aestronglyMeasurable
    (Eventually.of_forall (norm_inner_principalSeries_weightL2_le ν m n))

/-- **The matrix coefficients of the odd `π_ν(f)` in polar coordinates.** -/
theorem piCoeffO_eq_polar (ν : ℝ) {f : SL2R → ℂ} (hf : Integrable f haarR) (m n : ℤ) :
    piCoeffO ν f m n = ∫ ξ in Ioi (0 : ℝ), (Real.sinh ξ : ℂ) * (mcoefO 1 ν m n ξ *
      ∫ α in Ioc 0 (2 * π), ∫ θ in Ioc 0 (2 * π),
        Complex.exp (-(((2 * m + 1 : ℤ) : ℂ) * (α : ℂ) * I + ((2 * n + 1 : ℤ) : ℂ) * (θ : ℂ) * I)) *
          f (rot α * aR ξ * rot θ)) := by
  rw [piCoeffO, integral_haarR_torus (integrable_mul_inner_principalSeries_odd ν hf m n)]
  congr 1
  funext ξ
  congr 1
  have hpt : ∀ α θ : ℝ, f (rot α * aR ξ * rot θ) *
      inner ℂ (weightL2 1 ν m) (principalSeries 1 ν (rot α * aR ξ * rot θ) (weightL2 1 ν n)) =
      mcoefO 1 ν m n ξ * (Complex.exp (-(((2 * m + 1 : ℤ) : ℂ) * (α : ℂ) * I +
        ((2 * n + 1 : ℤ) : ℂ) * (θ : ℂ) * I)) * f (rot α * aR ξ * rot θ)) := fun α θ => by
    rw [inner_weightL2_kak]; ring
  simp only [hpt, integral_const_mul]

/-- **The angle integral is a `K × K` component**: for continuous `f`,
`∫_0^{2π} ∫_0^{2π} e^{-i(w₁ α + w₂ θ)} f(k_α a_ξ k_θ) dθ dα = (2π)² kkCoeff f (w₁, w₂) ξ`. -/
theorem integral_angles_eq_kkCoeff_weights {f : SL2R → ℂ} (hf : Continuous f) (ξ : ℝ) (w₁ w₂ : ℤ) :
    ∫ α in Ioc 0 (2 * π), ∫ θ in Ioc 0 (2 * π),
        Complex.exp (-((w₁ : ℂ) * (α : ℂ) * I + (w₂ : ℂ) * (θ : ℂ) * I)) * f (rot α * aR ξ * rot θ) =
      ((2 * π : ℝ) : ℂ) ^ 2 * kkCoeff f ![w₁, w₂] ξ := by
  simp only [integral_Ioc_two_pi_eq (fun θ => Complex.exp (-((w₁ : ℂ) * (_ : ℂ) * I + (w₂ : ℂ) * (θ : ℂ) * I)) *
    f (rot _ * aR ξ * rot θ))]
  rw [integral_Ioc_two_pi_eq, integral_const_mul, kkCoeff,
    integral_box_eq (by
      have := continuous_kkProfile hf ξ
      fun_prop)]
  rw [sq, mul_assoc]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  simp only [kkProfile, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  congr 1
  push_cast
  ring

/-- **The matrix coefficients of the odd `π_ν(f)` through the `K × K` components**: for continuous compactly supported
`f`, `∫ f(g) ⟪e_m, π_ν(g) e_n⟫ dg = (2π)² ∫_{ξ>0} sinh ξ Φ_{m,n}(ξ) kkCoeff f (2m+1, 2n+1) ξ dξ`. -/
theorem piCoeffO_eq_kkCoeff (ν : ℝ) {f : SL2R → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (m n : ℤ) :
    piCoeffO ν f m n = ((2 * π : ℝ) : ℂ) ^ 2 * ∫ ξ in Ioi (0 : ℝ), (Real.sinh ξ : ℂ) *
      (mcoefO 1 ν m n ξ * kkCoeff f ![2 * m + 1, 2 * n + 1] ξ) := by
  rw [piCoeffO_eq_polar ν (hf.integrable_of_hasCompactSupport hc), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
  rw [integral_angles_eq_kkCoeff_weights hf ξ (2 * m + 1) (2 * n + 1)]
  ring

end Lightlike.Lorentz.SL2ROddPlancherel
