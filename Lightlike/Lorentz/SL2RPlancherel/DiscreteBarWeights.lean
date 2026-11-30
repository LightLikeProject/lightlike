import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.DiscretePlancherelTotal
import Lightlike.Lorentz.SL2RPlancherel.DiscretePlancherelTerm

/-!
# The antiholomorphic discrete series term of the Plancherel formula

The coefficients of `D_n⁻` are the complex conjugates of those of `D_n⁺`, so the pairing with `conj u_p` is `d_n^{-1/2} ∫ f(g) ⟨ê_j, D_n(g) ê_l⟩ dg`
(`inner_uLpBar_eq_integral`) and `‖P_n⁻ f‖² = d_n Σ_{j,l} |∫ f(g) ⟨ê_j, D_n(g) ê_l⟩ dg|²`, `d_n = (n - 1)/(8π²)`
(`norm_sq_starProjection_discreteBar_eq`): the same formal degree as the holomorphic series (`norm_sq_starProjection_discrete_eq`).
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

/-- `⟨conj u_p, f⟩ = d^{-1/2} ∫ ⟨ê_j, D(g) ê_l⟩ f(g) dg`. -/
lemma inner_uLpBar_eq_integral {n : ℕ} (hn : 2 ≤ n) (p : ℕ × ℕ) (f : Lp ℂ 2 (haarR : Measure SL2R)) :
    ⟪uLpBar hn p, f⟫_ℂ = (((Real.sqrt (schurRatio hn))⁻¹ : ℝ) : ℂ) *
      ∫ g, mcoef n ((kUnit hn p.1 : holoSubmodule n) : Hn n)
        ((kUnit hn p.2 : holoSubmodule n) : Hn n) g * f g ∂haarR := by
  have hae : ∀ᵐ g ∂haarR, ⟪(uLpBar hn p : SL2R → ℂ) g, f g⟫_ℂ =
      (((Real.sqrt (schurRatio hn))⁻¹ : ℝ) : ℂ) * (mcoef n
        ((kUnit hn p.1 : holoSubmodule n) : Hn n) ((kUnit hn p.2 : holoSubmodule n) : Hn n) g * f g) := by
    filter_upwards [((memLp_uFun hn p).star).coeFn_toLp] with g h1
    simp only [uLpBar]
    rw [h1, mcoef_kUnit]
    simp only [uFun, uConst, RCLike.inner_apply, Pi.star_apply, RCLike.star_def, map_mul, Complex.conj_conj,
      Complex.conj_ofReal]
    have hs := Real.sqrt_pos.2 (schurRatio_pos hn)
    have h1' := norm_kClass_pos hn p.1
    have h2' := norm_kClass_pos hn p.2
    push_cast
    rw [mul_inv, mul_inv, mul_comm]
    ring
  rw [L2.inner_def, integral_congr_ae hae, integral_const_mul]

/-- **The antiholomorphic discrete series term of the Plancherel formula**: for `f ∈ L²(SL(2,ℝ))`,
`‖P_n⁻ f‖² = d_n Σ_{j,l} |∫ f(g) ⟨ê_j, D_n(g) ê_l⟩ dg|²`, `d_n = (n - 1)/(8π²)`. -/
theorem norm_sq_starProjection_discreteBar_eq {n : ℕ} (hn : 2 ≤ n) (f : Lp ℂ 2 (haarR : Measure SL2R)) :
    ‖(discreteSpaceBar hn).starProjection f‖ ^ 2 = formalDegree n * ∑' p : ℕ × ℕ,
      ‖∫ g, mcoef n ((kUnit hn p.1 : holoSubmodule n) : Hn n)
        ((kUnit hn p.2 : holoSubmodule n) : Hn n) g * f g ∂haarR‖ ^ 2 := by
  rw [norm_sq_starProjection_discreteBar hn f, ← tsum_mul_left]
  refine tsum_congr (fun p => ?_)
  rw [inner_uLpBar_eq_integral hn p f, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    formalDegree_eq_inv hn, inv_pow, Real.sq_sqrt (schurRatio_pos hn).le]

end Lightlike.Lorentz.SL2RPlancherel
