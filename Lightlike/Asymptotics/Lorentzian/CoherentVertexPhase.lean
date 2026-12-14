import Lightlike.Asymptotics.Lorentzian.CoherentVertex

/-!
# The coherent Lorentzian vertex with the edge constants of BDFHP

`eprlVertex_eq_lorVertex` writes the coherent principal-series vertex as a Haar factor times
`lorVertex` with the positive edge constants `(n_e + 1)/π`. Barrett, Dowdall, Fairbairn, Hellmann
and Pereira (arXiv:0907.2440, Section 4, eq. (17)) put `d_k c_ab` on each edge, with `d_k = 2k + 1`
and the unit-modulus constant `c_ab = (1/π) √(k² + p²)/(k − i p)` of their Section 3.3 (after eq. (11);
its form at `p = γ k` is used in Section 6, eq. (57)).
`lorVertex` is linear in the product of its edge constants (`lorVertex_const_change`), so the two
normalisations differ by the product of the ten phases `√(k² + p²)/(k − i p)`
(`eprlVertex_eq_lorVertex_bdfhp`). The overall sign `(−1)^χ` of the source, determined by its graphical
calculus, is not part of `lorVertex` and is not compared.
-/

open MeasureTheory Finset
open scoped NNReal
open Lightlike Lightlike.SU2 Lightlike.Lorentz Lightlike.SpinFoam
open Lightlike.Asymptotics.EPRL

namespace Lightlike.Asymptotics.Lorentzian

/-- The unit-modulus part `√(k² + p²)/(k − i p)` of the BDFHP edge constant. -/
noncomputable def bdfhpPhase (k p : ℝ) : ℂ :=
  ((Real.sqrt (k ^ 2 + p ^ 2) : ℝ) : ℂ) / ((k : ℂ) - Complex.I * p)

/-- The BDFHP edge constant `c_ab = (1/π) √(k² + p²)/(k − i p)` (arXiv:0907.2440, Section 3.3). -/
noncomputable def bdfhpConst (k p : ℝ) : ℂ := ((1 / Real.pi : ℝ) : ℂ) * bdfhpPhase k p

lemma bdfhpPhase_ne_zero {k p : ℝ} (hk : 0 < k) : bdfhpPhase k p ≠ 0 := by
  unfold bdfhpPhase
  have h1 : (Real.sqrt (k ^ 2 + p ^ 2) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : (k : ℂ) - Complex.I * p ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr h1) h2

/-- `lorVertex` is linear in the product of its edge constants. -/
theorem lorVertex_const_change (j p : Fin 10 → ℝ) (c c' : Fin 10 → ℂ) (hc : ∀ e, c e ≠ 0)
    (g : BdryData) : lorVertex j p c' g = (∏ e, c' e / c e) * lorVertex j p c g := by
  unfold lorVertex
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun e _ => (div_mul_cancel₀ (c' e) (hc e)).symm

/-- **The coherent vertex with the edge constants of BDFHP.** For positive spins, the coherent
principal-series vertex is the Haar factor times the inverse of the product of the ten phases
`√(k² + p²)/(k − i p)` times `lorVertex` with the BDFHP edge constants `d_k c_ab`,
`d_k = 2k + 1 = n_e + 1`. -/
theorem eprlVertex_eq_lorVertex_bdfhp (γ : ℝ) (J : Sym2 (Fin 5) → ℕ) (G : Fin 5 → Fin 5 → SU2)
    (hJ : ∀ e, 0 < edgeSpin J e) :
    eprlVertex γ J (iotaProd (uCoh J G)) =
      (((((Measure.haarScalarFactor haarC SL2C.haar) ^ 4 : ℝ≥0) : ℝ)) : ℂ) *
        (∏ e, bdfhpPhase ((edgeSpin J e : ℝ) / 2) (eprlRho γ (edgeSpin J e)))⁻¹ *
        lorVertex (fun e => (edgeSpin J e : ℝ) / 2) (fun e => eprlRho γ (edgeSpin J e))
          (fun e => (((edgeSpin J e : ℝ) + 1 : ℝ) : ℂ) *
            bdfhpConst ((edgeSpin J e : ℝ) / 2) (eprlRho γ (edgeSpin J e))) (bdry G) := by
  have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn : ∀ e, (((edgeSpin J e : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := fun e =>
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hlib : ∀ e, ((((edgeSpin J e : ℝ) + 1) / Real.pi : ℝ) : ℂ) ≠ 0 := fun e =>
    Complex.ofReal_ne_zero.mpr (div_ne_zero (by positivity) Real.pi_ne_zero)
  have hph : ∀ e, bdfhpPhase ((edgeSpin J e : ℝ) / 2) (eprlRho γ (edgeSpin J e)) ≠ 0 := fun e =>
    bdfhpPhase_ne_zero (by have := hJ e; positivity)
  rw [eprlVertex_eq_lorVertex, lorVertex_const_change _ _
    (fun e => ((((edgeSpin J e : ℝ) + 1) / Real.pi : ℝ) : ℂ))
    (fun e => (((edgeSpin J e : ℝ) + 1 : ℝ) : ℂ) *
      bdfhpConst ((edgeSpin J e : ℝ) / 2) (eprlRho γ (edgeSpin J e))) hlib]
  have hratio : ∀ e, (((edgeSpin J e : ℝ) + 1 : ℝ) : ℂ) *
      bdfhpConst ((edgeSpin J e : ℝ) / 2) (eprlRho γ (edgeSpin J e)) /
        ((((edgeSpin J e : ℝ) + 1) / Real.pi : ℝ) : ℂ) =
      bdfhpPhase ((edgeSpin J e : ℝ) / 2) (eprlRho γ (edgeSpin J e)) := by
    intro e
    rw [div_eq_iff (hlib e)]
    unfold bdfhpConst
    push_cast
    ring
  rw [Finset.prod_congr rfl fun e _ => hratio e]
  have hP : (∏ e, bdfhpPhase ((edgeSpin J e : ℝ) / 2) (eprlRho γ (edgeSpin J e))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e _ => hph e
  rw [mul_assoc _ _⁻¹, inv_mul_cancel_left₀ hP]

end Lightlike.Asymptotics.Lorentzian
