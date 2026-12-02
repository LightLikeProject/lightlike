import Lightlike.Poincare.PauliLubanskiMassless

/-!
# `W_μ W^μ = 0` on the massless helicity representation, from the generators

`hasDerivAt_pauliLubanski_massless` computes the Pauli–Lubanski combination of the Lorentz generators once:
`W^μ ψ = i (n/2) p^μ ψ` at every momentum `P` of the chart `P₀₀ > 0`. Here it is applied a second time. The wave
function `W^μ ψ` (`plMasslessAct n ψ μ`) is again differentiable in the chart of the spatial momentum, because on the
light cone `p⁰ = |p|` (`coord0_eq_sqrt_lightCone`) is smooth away from `p = 0`; so the generators act on it by the
same formula, `W^μ (W^μ ψ) = (i (n/2) p^μ)² ψ` (`hasDerivAt_pauliLubanski_massless_twice`), and the Minkowski sum
`Σ_μ η_{μμ} (i (n/2) p^μ)² ψ = −(n/2)² p² ψ` vanishes because `p² = 0` on the cone
(`pauliLubanski_sq_massless`): **`W² = 0` from the generators**, at every momentum of the chart `P₀₀ > 0`. The chart has
full invariant measure, so the identity holds almost everywhere on the light cone: it is an identity in `L²`.
-/

open Matrix Lightlike.Lorentz
open scoped ComplexOrder

namespace Lightlike.Poincare

/-- On the light cone `(p⁰)² = |p|²`. -/
lemma coord0_sq_lightCone (Q : LightCone) :
    coord0 Q.1 ^ 2 = coordV Q.1 0 ^ 2 + coordV Q.1 1 ^ 2 + coordV Q.1 2 ^ 2 := by
  have hH := momH_coords Q.2.1.1
  have hdet := det_momH (coord0 Q.1) (coordV Q.1)
  rw [hH, Q.2.2.1] at hdet
  have h0 : (0 : ℝ) = coord0 Q.1 ^ 2 - coordV Q.1 0 ^ 2 - coordV Q.1 1 ^ 2 - coordV Q.1 2 ^ 2 := by
    exact_mod_cast hdet
  linarith

/-- On the light cone `p⁰ ≥ 0`. -/
lemma coord0_nonneg_lightCone (Q : LightCone) : 0 ≤ coord0 Q.1 := by
  have ht := Q.2.1.trace_nonneg
  rw [Matrix.trace_fin_two] at ht
  have hre := (Complex.nonneg_iff.mp ht).1
  simp only [coord0, Complex.div_re, Complex.add_re] at hre ⊢
  norm_num at hre ⊢
  linarith

/-- The norm `|p|` of a spatial momentum. -/
noncomputable def spNorm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)

/-- **On the light cone `p⁰ = |p|`.** -/
lemma coord0_eq_sqrt_lightCone (Q : LightCone) : coord0 Q.1 = spNorm (coordV Q.1) := by
  rw [spNorm, ← coord0_sq_lightCone, Real.sqrt_sq (coord0_nonneg_lightCone Q)]

/-- On the light cone the spatial momentum is not zero. -/
lemma coordV_ne_zero_lightCone (Q : LightCone) : coordV Q.1 ≠ 0 := by
  intro h
  have h0 : coord0 Q.1 = 0 := by
    rw [coord0_eq_sqrt_lightCone, h, spNorm]; simp
  apply Q.2.2.2
  rw [← momH_coords Q.2.1.1, h0, h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [momH]

/-- The momentum components as functions of the spatial momentum on the light cone. -/
noncomputable def momOf (v : Fin 3 → ℝ) : Fin 4 → ℝ := ![spNorm v, v 0, v 1, v 2]

lemma momVec_eq_momOf (Q : LightCone) : momVec Q.1 = momOf (coordV Q.1) := by
  funext μ
  fin_cases μ <;> simp [momVec, momOf, coord0_eq_sqrt_lightCone]

lemma differentiableAt_momOf {v : Fin 3 → ℝ} (hv : v ≠ 0) (μ : Fin 4) :
    DifferentiableAt ℝ (fun w => momOf w μ) v := by
  have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    by_contra h
    apply hv
    funext i
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    fin_cases i <;> simp [h0, h1, h2]
  fin_cases μ
  · show DifferentiableAt ℝ (fun w : Fin 3 → ℝ => Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) v
    exact ((by fun_prop : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) v)).sqrt hpos.ne'
  · show DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 0) v; fun_prop
  · show DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 1) v; fun_prop
  · show DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 2) v; fun_prop

/-- **The Pauli–Lubanski operator applied once**: `W^μ ψ = i (n/2) p^μ ψ` (the value given by the generators on the
chart, `hasDerivAt_pauliLubanski_massless`). -/
noncomputable def plMasslessAct (n : ℤ) (ψ : LightCone → ℂ) (μ : Fin 4) (Q : LightCone) : ℂ :=
  Complex.I * ((n : ℂ) * ((momVec Q.1 μ / 2 : ℝ) : ℂ)) * ψ Q

/-- **`W^μ` applied twice, from the generators**: for `ψ` differentiable in the chart of the spatial momentum at `P`
(`P₀₀ > 0`), the Pauli–Lubanski combination of the generators acting on `W^μ ψ` gives `i (n/2) p^μ (W^μ ψ)(P)`. -/
theorem hasDerivAt_pauliLubanski_massless_twice (n : ℤ) (γ : Fin 4 → Fin 4 → ℝ → SL2C)
    (hγ : ∀ ν ρ, IsCurveAt (γ ν ρ) (lorGen ν ρ)) (P : LightCone) (hP : 0 < alphaC P.1) {ψ : LightCone → ℂ}
    {φ : (Fin 3 → ℝ) → ℂ} (hψ : ∀ Q : LightCone, ψ Q = φ (coordV Q.1))
    (hd : DifferentiableAt ℝ φ (coordV P.1)) (μ : Fin 4) :
    HasDerivAt (fun t => ∑ ν, ∑ ρ, ∑ σ,
        ((1 / 2 * levi μ ν ρ σ * pLow (coord0 P.1) (coordV P.1) σ : ℝ) : ℂ) *
          helicityAct n (γ ν ρ t) (plMasslessAct n ψ μ) P)
      (Complex.I * ((n : ℂ) * ((momVec P.1 μ / 2 : ℝ) : ℂ)) * plMasslessAct n ψ μ P) 0 := by
  set φ₂ : (Fin 3 → ℝ) → ℂ := fun v => Complex.I * ((n : ℂ) * ((momOf v μ / 2 : ℝ) : ℂ)) * φ v with hφ₂
  have hψ₂ : ∀ Q : LightCone, plMasslessAct n ψ μ Q = φ₂ (coordV Q.1) := fun Q => by
    simp only [plMasslessAct, hφ₂, momVec_eq_momOf, hψ Q]
  have hd₂ : DifferentiableAt ℝ φ₂ (coordV P.1) := by
    have hm := differentiableAt_momOf (coordV_ne_zero_lightCone P) μ
    have hm2 : DifferentiableAt ℝ (fun v => momOf v μ / 2) (coordV P.1) := by
      simpa only [div_eq_mul_inv] using hm.mul_const ((2 : ℝ)⁻¹)
    have hc : DifferentiableAt ℝ (fun v => (((momOf v μ / 2 : ℝ)) : ℂ)) (coordV P.1) :=
      Complex.ofRealCLM.differentiableAt.comp (coordV P.1) hm2
    exact (hc.const_mul _ |>.const_mul _).mul hd
  exact hasDerivAt_pauliLubanski_massless n γ hγ P hP hψ₂ hd₂.hasFDerivAt μ

/-- **`W_μ W^μ = 0` on the massless helicity representation, from the generators**: with `W^μ` applied twice by the
generators (`hasDerivAt_pauliLubanski_massless_twice`), the Minkowski sum `Σ_μ η_{μμ} W^μ (W^μ ψ)(P)` vanishes at every
momentum `P` with `P₀₀ > 0`, because `p² = 0` on the light cone. -/
theorem pauliLubanski_sq_massless (n : ℤ) (P : LightCone) (ψ : LightCone → ℂ) :
    ∑ μ, minkW μ * (Complex.I * ((n : ℂ) * ((momVec P.1 μ / 2 : ℝ) : ℂ)) * plMasslessAct n ψ μ P) = 0 := by
  have hsq := coord0_sq_lightCone P
  simp only [plMasslessAct, Fin.sum_univ_four, minkW, momVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hsqC : ((coord0 P.1 : ℝ) : ℂ) ^ 2 =
      ((coordV P.1 0 : ℝ) : ℂ) ^ 2 + ((coordV P.1 1 : ℝ) : ℂ) ^ 2 + ((coordV P.1 2 : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast hsq
  push_cast
  linear_combination (Complex.I ^ 2 * (n : ℂ) ^ 2 / 4 * ψ P) * hsqC

end Lightlike.Poincare
