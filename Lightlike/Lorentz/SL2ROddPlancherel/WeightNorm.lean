import Mathlib
import Lightlike.Lorentz.SL2RIrreducible.PrincipalWeights

/-!
# The norm of the `K`-weight vectors of the principal series

The `K`-weight vector `e_k = weightL2 ε ν k` of the principal series on `L²(ℝ)` has `|e_k(x)|² = (1 + x²)⁻¹`
(`norm_weightVec_sq`), so `‖e_k‖² = ∫ (1 + x²)⁻¹ dx = π` (`norm_sq_weightL2`), for every parity `ε`, parameter `ν` and
weight `k`. Hence `π^{-1/2} e_k` is an orthonormal basis vector.
-/

open MeasureTheory

noncomputable section

namespace Lightlike.Lorentz.SL2R

/-- **The `K`-weight vectors of the principal series have squared norm `π`**: `‖e_k‖² = ∫ (1 + x²)⁻¹ dx = π`. -/
theorem norm_sq_weightL2 (ε : ℤ) (ν : ℝ) (k : ℤ) : ‖weightL2 ε ν k‖ ^ 2 = Real.pi := by
  have h : ‖weightL2 ε ν k‖ ^ 2 = ∫ x, ‖weightVec ε ν k x‖ ^ 2 := by
    rw [weightL2, Lp.norm_toLp, (memLp_weightVec ε ν k).eLpNorm_eq_integral_rpow_norm (by norm_num)
      (by norm_num), ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
    norm_num
  rw [h, ← integral_univ_inv_one_add_sq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => norm_weightVec_sq ε ν k x)

end Lightlike.Lorentz.SL2R
