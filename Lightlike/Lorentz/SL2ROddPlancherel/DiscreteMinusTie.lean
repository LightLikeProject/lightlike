import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.DiscreteTie
import Lightlike.Lorentz.SL2RIrreducible.Discrete
import Lightlike.Lorentz.SL2RPlancherel.DiscreteProfileReal

/-!
# The antiholomorphic discrete terms of the Plancherel formula are the matrix coefficients of the library's `D_n⁻`

Every `g ∈ SL(2,ℝ)` is `k_α a(ξ) k_θ` (`exists_rot_aR_rot`, the Cartan decomposition, from the explicit `2 × 2` formulas).
On `k_α a(ξ) k_θ` the matrix coefficients `⟨e_j, D_n⁺(g) e_l⟩` of the holomorphic discrete series are a character of the angles
times a real function of `ξ` (`mcoef_rot`, `mcoef_aR`, `conj_profPoly`), and the outer automorphism `g ↦ J g J` negates the
angles and fixes `a(ξ)`.  So the coefficients of the library's antiholomorphic discrete series `discreteSeriesMinus n`
(`D_n⁺` composed with `g ↦ J g J`) in the `K`-type basis are the complex conjugates of those of `D_n⁺`
(`inner_discreteSeriesMinus_kUnit`), and the discrete term `hsPlus n F` of `plancherel_L2_weights` is the
Hilbert–Schmidt-type sum `∑_{j,l} |∫ F(g) ⟨ê_j, D_n⁻(g) ê_l⟩ dg|²` of the library's `D_n⁻`, for every `F ∈ L²(SL(2,ℝ))`
(`hsPlus_eq_discreteSeriesMinus`).

Differences from the Plancherel theorem as it is stated for `L²(SL(2,ℝ))`: (3) the weight `formalDegree n = (n - 1)/(8π²)` of
the term is `(n/2 - 1/2)/(4π²)`, with `n/2` the half weight of the lowest `K`-type.
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- **The Cartan decomposition of `SL(2,ℝ)`**: every `g` is `k_α a(ξ) k_θ`. -/
theorem exists_rot_aR_rot (g : SL2R) : ∃ α ξ θ : ℝ, g = rot α * aR ξ * rot θ := by
  set a := g 0 0
  set b := g 0 1
  set c := g 1 0
  set d := g 1 1
  have hdet : a * d - b * c = 1 := by
    have := g.2
    rw [Matrix.det_fin_two] at this
    exact this
  set z : ℂ := ⟨a + d, b - c⟩ with hz
  set w : ℂ := ⟨a - d, -(b + c)⟩ with hw
  set P := ‖z‖ with hP
  set Q := ‖w‖ with hQ
  set σ := Complex.arg z
  set δ := Complex.arg w
  have hPc : P * Real.cos σ = a + d := Complex.norm_mul_cos_arg z
  have hPs : P * Real.sin σ = b - c := Complex.norm_mul_sin_arg z
  have hQc : Q * Real.cos δ = a - d := Complex.norm_mul_cos_arg w
  have hQs : Q * Real.sin δ = -(b + c) := Complex.norm_mul_sin_arg w
  have hP2 : P ^ 2 = (a + d) ^ 2 + (b - c) ^ 2 := by
    rw [hP, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring
  have hQ2 : Q ^ 2 = (a - d) ^ 2 + (b + c) ^ 2 := by
    rw [hQ, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring
  have hP0 : 0 ≤ P := norm_nonneg _
  have hQ0 : 0 ≤ Q := norm_nonneg _
  set u := (P + Q) / 2 with hu
  set v := (P - Q) / 2 with hv
  have huv : u * v = 1 := by
    have : P ^ 2 - Q ^ 2 = 4 := by rw [hP2, hQ2]; linear_combination 4 * hdet
    rw [hu, hv]; linear_combination this / 4
  have hu0 : 0 < u := by
    rcases (show 0 ≤ u by rw [hu]; positivity).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at huv; exact absurd huv zero_ne_one
  have hvu : v = u⁻¹ := by field_simp; linarith [huv]
  refine ⟨(σ + δ) / 2, 2 * Real.log u, (σ - δ) / 2, ?_⟩
  have hexp : Real.exp (2 * Real.log u / 2) = u := by
    rw [show 2 * Real.log u / 2 = Real.log u by ring, Real.exp_log hu0]
  have hcσ : Real.cos σ = Real.cos ((σ + δ) / 2) * Real.cos ((σ - δ) / 2) -
      Real.sin ((σ + δ) / 2) * Real.sin ((σ - δ) / 2) := by
    rw [← Real.cos_add]; congr 1; ring
  have hsσ : Real.sin σ = Real.sin ((σ + δ) / 2) * Real.cos ((σ - δ) / 2) +
      Real.cos ((σ + δ) / 2) * Real.sin ((σ - δ) / 2) := by
    rw [← Real.sin_add]; congr 1; ring
  have hcδ : Real.cos δ = Real.cos ((σ + δ) / 2) * Real.cos ((σ - δ) / 2) +
      Real.sin ((σ + δ) / 2) * Real.sin ((σ - δ) / 2) := by
    rw [← Real.cos_sub]; congr 1; ring
  have hsδ : Real.sin δ = Real.sin ((σ + δ) / 2) * Real.cos ((σ - δ) / 2) -
      Real.cos ((σ + δ) / 2) * Real.sin ((σ - δ) / 2) := by
    rw [← Real.sin_sub]; congr 1; ring
  apply ext_of_entries <;>
    simp only [aR, diagSL, Matrix.SpecialLinearGroup.coe_mul, coe_rot, coe_mk, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, hexp, ← hvu] <;>
    [skip; skip; skip; skip]
  · show a = _
    rw [hcσ] at hPc; rw [hcδ] at hQc
    linear_combination -(1 / 2) * hPc - (1 / 2) * hQc
  · show b = _
    rw [hsσ] at hPs; rw [hsδ] at hQs
    linear_combination -(1 / 2) * hPs + (1 / 2) * hQs
  · show c = _
    rw [hsσ] at hPs; rw [hsδ] at hQs
    linear_combination (1 / 2) * hPs + (1 / 2) * hQs
  · show d = _
    rw [hcσ] at hPc; rw [hcδ] at hQc
    linear_combination -(1 / 2) * hPc + (1 / 2) * hQc

lemma flipHom_aR (ξ : ℝ) : flipHom (aR ξ) = aR ξ := by
  apply ext_of_entries <;> simp [flipHom, flipSL, aR, diagSL]

/-- The coefficient of `D_n⁺` on `a(ξ)` is real. -/
lemma conj_mcoef_aR {n : ℕ} (hn : 2 ≤ n) (j k : ℕ) (ξ : ℝ) :
    (starRingEnd ℂ) (mcoef n (kClass hn j) (kClass hn k) (aR ξ)) = mcoef n (kClass hn j) (kClass hn k) (aR ξ) := by
  rw [mcoef_aR, map_mul, map_mul, Complex.conj_ofReal, map_inv₀, map_pow, Complex.conj_ofReal,
    conj_profPoly _ _ _ (abs_tanh_half_lt_one ξ)]

/-- **The coefficients of `D_n⁺` at `J g J` are the conjugates of those at `g`**, for the `K`-weight vectors. -/
theorem mcoef_flipHom {n : ℕ} (hn : 2 ≤ n) (j k : ℕ) (g : SL2R) :
    mcoef n (kClass hn j) (kClass hn k) (flipHom g) = (starRingEnd ℂ) (mcoef n (kClass hn j) (kClass hn k) g) := by
  obtain ⟨α, ξ, θ, rfl⟩ := exists_rot_aR_rot g
  rw [map_mul, map_mul, flipHom_rot, flipHom_rot, flipHom_aR, mcoef_rot, mcoef_rot, map_mul, map_mul,
    conj_mcoef_aR, ← Complex.exp_conj, ← Complex.exp_conj]
  congr 3 <;> simp only [map_neg, map_mul, Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I] <;> push_cast <;> ring

/-- **The matrix coefficients of the library's `D_n⁻` in the `K`-type basis are the conjugates of those of `D_n⁺`**:
`⟨ê_j, D_n⁻(g) ê_l⟩ = conj ⟨ê_j, D_n⁺(g) ê_l⟩`. -/
theorem inner_discreteSeriesMinus_kUnit {n : ℕ} (hn : 2 ≤ n) (j l : ℕ) (g : SL2R) :
    ⟪kUnit hn j, discreteSeriesMinus n g (kUnit hn l)⟫_ℂ =
      (starRingEnd ℂ) (mcoef n ((kUnit hn j : holoSubmodule n) : Hn n) ((kUnit hn l : holoSubmodule n) : Hn n) g) := by
  rw [discreteSeriesMinus_apply, ← mcoef_kUnit_eq_inner, mcoef_kUnit hn (j, l), mcoef_kUnit hn (j, l), map_mul,
    Complex.conj_ofReal, mcoef_flipHom]

/-- **The discrete term `hsPlus` is the Hilbert–Schmidt-type sum of the matrix coefficients of the library's antiholomorphic
discrete series `D_n⁻` in its `K`-type basis**, for every `F ∈ L²(SL(2,ℝ))`. -/
theorem hsPlus_eq_discreteSeriesMinus {n : ℕ} (hn : 2 ≤ n) (F : Lp ℂ 2 (haarR : Measure SL2R)) :
    hsPlus n hn F = ∑' p : ℕ × ℕ,
      ‖∫ g, ⟪kUnit hn p.1, discreteSeriesMinus n g (kUnit hn p.2)⟫_ℂ * F g ∂haarR‖ ^ 2 := by
  unfold hsPlus
  refine tsum_congr fun p => ?_
  simp only [inner_discreteSeriesMinus_kUnit]

end Lightlike.Lorentz.SL2ROddPlancherel
