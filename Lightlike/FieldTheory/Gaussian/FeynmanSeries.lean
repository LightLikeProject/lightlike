import Lightlike.FieldTheory.Gaussian.FeynmanGraphs
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The Feynman graph expansion as one formal power series in the coupling

The formal expansion in `g` of the Gaussian expectation `E_S[e^{-g V/d!}]` of a homogeneous potential `V` of degree `d`
is the power series whose coefficient of `g^m` is `(-1)^m E_S[(V/d!)^m]/m!` (`gaussianSeries`), the termwise expansion of
the exponential. It equals the power series of the Feynman graphs, `Σ_m (-g)^m Σ_Γ W(Γ)/|Aut Γ|` over the graphs with `m`
vertices of degree `d` (`graphSeries`), as one identity of formal power series (`gaussianSeries_eq_graphSeries`), from the
graph expansion order by order (`integral_homogPoly_pow_graphs`).

For the quartic model this is the expansion of `∫ e^{-x²/2 - g x⁴/4!} dx` itself (`quartic_expansion_eq_graphs`): the power
series with the coefficients `(-1)^m/m! ∫ e^{-x²/2} (x⁴/4!)^m dx` is `√(2π)` times the series of the vacuum graphs with
`m` quartic vertices, each with the symmetry factor `1/|Aut Γ|` (Borinsky, arXiv:1807.02046, Proposition 2.2.2 and
Corollary 2.3.1).
-/

namespace Lightlike.FieldTheory

open MeasureTheory MulAction PowerSeries
open scoped Real

section Series

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The formal expansion in the coupling `g`** of `E_S[e^{-g V/d!}]`, `V = Σ_i c_i x_{i 0} ⋯ x_{i (d-1)}`: the power
series with the coefficients `(-1)^m E_S[(V/d!)^m]/m!`. -/
noncomputable def gaussianSeries (S : Matrix ι ι ℝ) {d : ℕ} (c : (Fin d → ι) → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m => (-1) ^ m *
    ((∫ x, (homogPoly c x / d.factorial) ^ m ∂(ProbabilityTheory.multivariateGaussian 0 S)) / m.factorial)

open Classical in
/-- **The series of the Feynman graphs**: the coefficient of `g^m` is `(-1)^m Σ_Γ W(Γ)/|Aut Γ|`, the sum over the graphs
(orbits of pairings of the `m d` legs under `S_d ≀ S_m`) with `m` vertices of degree `d`. -/
noncomputable def graphSeries (S : Matrix ι ι ℝ) (hSym : S.IsSymm) {d : ℕ} (c : (Fin d → ι) → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m => (-1) ^ m * ∑ Γ : Quotient (orbitRel (legPerm m d) (LegPairing m d)),
    graphWeight S hSym c Γ.out / Nat.card (stabilizer (legPerm m d) Γ.out)

/-- **The Feynman graph expansion as one formal power series**: for a symmetric coefficient tensor `c`, the formal
expansion of `E_S[e^{-g V/d!}]` in `g` is the series of the Feynman graphs with their symmetry factors. -/
theorem gaussianSeries_eq_graphSeries {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hSym : S.IsSymm) {d : ℕ} (hd : 0 < d)
    {c : (Fin d → ι) → ℝ} (hc : ∀ (j : Fin d → ι) (τ : Equiv.Perm (Fin d)), c (j ∘ τ) = c j) :
    gaussianSeries S c = graphSeries S hSym c := by
  classical
  ext m
  simp only [gaussianSeries, graphSeries, coeff_mk]
  congr 1
  convert integral_homogPoly_pow_graphs hS hSym hd hc m using 2

end Series

section Quartic

/-- The covariance of the one-dimensional model, `S = 1`. -/
def quarticCov : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- The coefficient tensor of the quartic vertex, `V = x⁴`. -/
def quarticCoef : (Fin 4 → Fin 1) → ℝ := fun _ => 1

lemma quarticCov_isSymm : quarticCov.IsSymm := Matrix.isSymm_one

lemma quarticCov_posSemidef : quarticCov.PosSemidef := Matrix.PosSemidef.one

lemma homogPoly_quarticCoef (x : EuclideanSpace ℝ (Fin 1)) : homogPoly quarticCoef x = x 0 ^ 4 := by
  unfold homogPoly quarticCoef
  rw [Fintype.sum_unique]
  simp

/-- `∫ e^{-x²/2} f(x) dx = √(2π) E[f]` for the standard Gaussian, read through the coordinate of the one-dimensional
`multivariateGaussian 0 1`. -/
lemma integral_exp_mul_eq_sqrt_mul (m : ℕ) :
    ∫ t : ℝ, Real.exp (-t ^ 2 / 2) * (t ^ 4 / 24) ^ m =
      Real.sqrt (2 * π) * ∫ x, (homogPoly quarticCoef x / (Nat.factorial 4 : ℝ)) ^ m
        ∂(ProbabilityTheory.multivariateGaussian 0 quarticCov) := by
  have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian (μ := 0) quarticCov_posSemidef
    (i := (0 : Fin 1))
  have hf : Continuous fun t : ℝ => (t ^ 4 / 24) ^ m := by fun_prop
  have h1 : ∫ x, (homogPoly quarticCoef x / (Nat.factorial 4 : ℝ)) ^ m
      ∂(ProbabilityTheory.multivariateGaussian 0 quarticCov) =
      ∫ t, (t ^ 4 / 24) ^ m ∂(ProbabilityTheory.gaussianReal 0 1) := by
    have e : (fun x : EuclideanSpace ℝ (Fin 1) => (homogPoly quarticCoef x / (Nat.factorial 4 : ℝ)) ^ m) =
        fun x => (x 0 ^ 4 / 24) ^ m := by
      funext x; simp [homogPoly_quarticCoef, Nat.factorial]
    rw [e, ← integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable, hmp.map_eq]
    simp [quarticCov]
  rw [h1, ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp only [ProbabilityTheory.gaussianPDFReal_def, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have h2 : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

/-- **The expansion of `∫ e^{-x²/2 - g x⁴/4!} dx` as a formal power series in `g` is the sum over the Feynman graphs with
their symmetry factors**: the series with the coefficients `(-1)^m/m! ∫ e^{-x²/2} (x⁴/4!)^m dx`, the termwise expansion of
`e^{-g x⁴/4!}`, is `√(2π)` times the series of the vacuum graphs with `m` quartic vertices, each weighted `1/|Aut Γ|`
(Borinsky, arXiv:1807.02046, Corollary 2.3.1). -/
theorem quartic_expansion_eq_graphs :
    PowerSeries.mk (fun m => (-1) ^ m / (m.factorial : ℝ) * ∫ t : ℝ, Real.exp (-t ^ 2 / 2) * (t ^ 4 / 24) ^ m) =
      Real.sqrt (2 * π) • graphSeries quarticCov quarticCov_isSymm quarticCoef := by
  rw [← gaussianSeries_eq_graphSeries quarticCov_posSemidef quarticCov_isSymm (by norm_num)
    (fun _ _ => rfl)]
  ext m
  simp only [coeff_mk, gaussianSeries, map_smul, coeff_smul, smul_eq_mul, integral_exp_mul_eq_sqrt_mul]
  ring

end Quartic

end Lightlike.FieldTheory
