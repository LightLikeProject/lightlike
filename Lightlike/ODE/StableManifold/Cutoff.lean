import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Cutting off the nonlinearity near a fixed point

The radial retraction onto the closed ball of radius `r` is `2`-Lipschitz (`lipschitzWith_radialRetract`). For a `C¹`
map `N` with `N 0 = 0` and `DN(0) = 0`, and any `ε > 0`, there is `r > 0` such that `N ∘ radialRetract r` is globally
`ε`-Lipschitz and agrees with `N` on the closed ball of radius `r` (`exists_cutoff`). This turns the local problem near
a hyperbolic fixed point into a global one with a small Lipschitz nonlinearity.
-/

namespace Lightlike.ODE

open Metric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The radial retraction onto the closed ball of radius `r` about `0`. -/
noncomputable def radialRetract (r : ℝ) (x : F) : F := if ‖x‖ ≤ r then x else (r / ‖x‖) • x

theorem radialRetract_of_le {r : ℝ} {x : F} (h : ‖x‖ ≤ r) : radialRetract r x = x := if_pos h

theorem norm_radialRetract_le {r : ℝ} (hr : 0 ≤ r) (x : F) : ‖radialRetract r x‖ ≤ r := by
  unfold radialRetract
  split_ifs with h
  · exact h
  · have hx : 0 < ‖x‖ := lt_of_le_of_lt hr (not_le.mp h)
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hr, abs_of_pos hx, div_mul_cancel₀ _ hx.ne']

/-- `‖x/‖x‖ − y/‖y‖‖ ≤ 2‖x − y‖/‖x‖` for `x ≠ 0`, in the form used below. -/
theorem norm_smul_inv_sub_le {x y : F} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖(‖x‖⁻¹) • x - (‖y‖⁻¹) • y‖ ≤ 2 * ‖x - y‖ / ‖x‖ := by
  have e : (‖x‖⁻¹) • x - (‖y‖⁻¹) • y = (‖x‖⁻¹) • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hx]
  have h2 : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = |‖y‖ - ‖x‖| / ‖x‖ := by
    rw [inv_sub_inv hx.ne' hy.ne', abs_div, abs_mul, abs_of_pos hx, abs_of_pos hy]
    field_simp
  rw [h2]
  have h3 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
  rw [inv_mul_eq_div]
  have : ‖x - y‖ / ‖x‖ + |‖y‖ - ‖x‖| / ‖x‖ ≤ ‖x - y‖ / ‖x‖ + ‖x - y‖ / ‖x‖ := by gcongr
  linarith [this, show ‖x - y‖ / ‖x‖ + ‖x - y‖ / ‖x‖ = 2 * ‖x - y‖ / ‖x‖ by ring]

/-- One outside point: `‖r x/‖x‖ − y‖ ≤ 2‖x − y‖` when `‖y‖ ≤ r < ‖x‖`. -/
theorem norm_retract_sub_le_of_out {r : ℝ} (hr : 0 ≤ r) {x y : F} (hx : r < ‖x‖) (hy : ‖y‖ ≤ r) :
    ‖(r / ‖x‖) • x - y‖ ≤ 2 * ‖x - y‖ := by
  have hx0 : 0 < ‖x‖ := lt_of_le_of_lt hr hx
  have h1 : ‖(r / ‖x‖) • x - x‖ = ‖x‖ - r := by
    rw [show (r / ‖x‖) • x - x = (r / ‖x‖ - 1) • x by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonpos (by rw [sub_nonpos, div_le_one hx0]; exact hx.le), neg_sub, sub_mul, one_mul,
      div_mul_cancel₀ _ hx0.ne']
  have h2 : ‖x‖ - r ≤ ‖x - y‖ := by
    have := norm_sub_norm_le x y
    linarith
  calc ‖(r / ‖x‖) • x - y‖ ≤ ‖(r / ‖x‖) • x - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ‖x - y‖ := by rw [h1]; linarith

/-- **The radial retraction is `2`-Lipschitz.** -/
theorem lipschitzWith_radialRetract {r : ℝ} (hr : 0 ≤ r) : LipschitzWith 2 (radialRetract r : F → F) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_two]
  unfold radialRetract
  split_ifs with hx hy hy
  · linarith [norm_nonneg (x - y)]
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact norm_retract_sub_le_of_out hr (not_le.mp hy) hx
  · exact norm_retract_sub_le_of_out hr (not_le.mp hx) hy
  · have hx0 : 0 < ‖x‖ := lt_of_le_of_lt hr (not_le.mp hx)
    have hy0 : 0 < ‖y‖ := lt_of_le_of_lt hr (not_le.mp hy)
    have e : (r / ‖x‖) • x - (r / ‖y‖) • y = r • ((‖x‖⁻¹) • x - (‖y‖⁻¹) • y) := by
      rw [smul_sub, smul_smul, smul_smul, div_eq_mul_inv, div_eq_mul_inv]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    calc r * ‖(‖x‖⁻¹) • x - (‖y‖⁻¹) • y‖ ≤ r * (2 * ‖x - y‖ / ‖x‖) :=
          mul_le_mul_of_nonneg_left (norm_smul_inv_sub_le hx0 hy0) hr
      _ = (r / ‖x‖) * (2 * ‖x - y‖) := by ring
      _ ≤ 1 * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_right ((div_le_one hx0).mpr (not_le.mp hx).le)
          (by positivity)
      _ = 2 * ‖x - y‖ := one_mul _

/-- **The cutoff.** For `N` `C¹` with `N 0 = 0` and `DN(0) = 0`, and `ε > 0`, there is `r > 0` with
`N ∘ radialRetract r` globally `ε`-Lipschitz and equal to `N` on the closed ball of radius `r`. -/
theorem exists_cutoff {N : F → F} (hN : ContDiff ℝ 1 N) (hD : fderiv ℝ N 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, (∀ x y, ‖N (radialRetract r x) - N (radialRetract r y)‖ ≤ ε * ‖x - y‖) ∧
      ∀ x, ‖x‖ ≤ r → N (radialRetract r x) = N x := by
  have hcont : ContinuousAt (fderiv ℝ N) 0 := (hN.continuous_fderiv one_ne_zero).continuousAt
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by positivity)
  refine ⟨ρ / 2, by positivity, fun x y => ?_, fun x hx => by rw [radialRetract_of_le hx]⟩
  have hbound : ∀ z ∈ closedBall (0 : F) (ρ / 2), ‖fderiv ℝ N z‖ ≤ ε / 2 := by
    intro z hz
    have hz' : dist z 0 < ρ := lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith)
    have := hball hz'
    rw [hD, dist_zero_right] at this
    exact this.le
  have hdiff : ∀ z ∈ closedBall (0 : F) (ρ / 2), DifferentiableAt ℝ N z := fun z _ =>
    (hN.differentiable one_ne_zero) z
  have hmem : ∀ w : F, radialRetract (ρ / 2) w ∈ closedBall (0 : F) (ρ / 2) := fun w => by
    rw [mem_closedBall, dist_zero_right]; exact norm_radialRetract_le (by positivity) w
  have hmv := (convex_closedBall (0 : F) (ρ / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound (hmem y) (hmem x)
  have hlip := (lipschitzWith_radialRetract (F := F) (r := ρ / 2) (by positivity)).dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_two] at hlip
  calc ‖N (radialRetract (ρ / 2) x) - N (radialRetract (ρ / 2) y)‖
      ≤ ε / 2 * ‖radialRetract (ρ / 2) x - radialRetract (ρ / 2) y‖ := hmv
    _ ≤ ε / 2 * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left hlip (by positivity)
    _ = ε * ‖x - y‖ := by ring

end Lightlike.ODE
