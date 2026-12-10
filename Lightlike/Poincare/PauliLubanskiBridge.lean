import Lightlike.Poincare.PauliLubanskiGenerators
import Lightlike.Lorentz.PoincareIrreps.PauliLubanski
import Lightlike.SU2.Completeness

/-!
# The generator-built Pauli–Lubanski matrix is the little-group Pauli–Lubanski vector

At a point `P` of the mass shell of mass `m > 0`, write `L = L(P)` for the standard lift. The matrix
`plMat P μ = dSpin(L⁻¹ X^μ_P L)` by which the Pauli–Lubanski operator built from the Lorentz generators acts
(`Lightlike.Poincare.plMat`) is `i` times the little-group Pauli–Lubanski vector
`W^μ = m Σ_k Λ(L)^μ{}_{k+1} J_k` at the momentum `L · (m, 0, 0, 0)` (`Lightlike.Lorentz.Poincare.pauliLubanski`):
`plMat P μ = i · pauliLubanski m n L μ`, with the same upper index `μ` on both sides.

The proof rests on the covariance of the combination `X^μ_P` of generators: for `A ∈ SL(2,ℂ)` and `P = m A A†`,
`A⁻¹ X^μ_P A = Σ_k Λ(A)^μ{}_{k+1} X^{k+1}_{(m,0)}` (`conj_plGen_actRest`), a polynomial identity of degree four in the
entries of `A`, valid for every `2 × 2` matrix with `det A` as a factor on the right-hand side
(`adjugate_mul_plGen_mul`).
-/

noncomputable section

open Matrix Lightlike.Lorentz Lightlike.SU2 Complex

namespace Lightlike.Poincare

/-- The four real components of a `2 × 2` complex matrix, as for a Hermitian one:
`((X₀₀ + X₁₁)/2, Re X₁₀, Im X₁₀, (X₀₀ − X₁₁)/2)` (real parts of the diagonal terms). -/
def coordM (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![(X 0 0 + X 1 1).re / 2, (X 1 0).re, (X 1 0).im, (X 0 0 - X 1 1).re / 2]

/-- The entries of `A (m·1) A†` for `A = [[a, b], [c, d]]`. -/
lemma actRest_entries (a b c d : ℂ) (m : ℝ) :
    (!![a, b; c, d] * ((m : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (!![a, b; c, d])ᴴ) =
      !![(m : ℂ) * (a * star a + b * star b), (m : ℂ) * (a * star c + b * star d);
         (m : ℂ) * (c * star a + d * star b), (m : ℂ) * (c * star c + d * star d)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The energy coordinate of `A (m·1) A†`. -/
lemma coord0_actRest (a b c d : ℂ) (m : ℝ) :
    coord0 (!![a, b; c, d] * ((m : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (!![a, b; c, d])ᴴ) =
      m * (a.re * a.re + a.im * a.im + b.re * b.re + b.im * b.im + c.re * c.re + c.im * c.im +
        d.re * d.re + d.im * d.im) / 2 := by
  rw [actRest_entries]
  simp [coord0, Complex.mul_re, Complex.mul_im]
  ring

/-- The spatial coordinates of `A (m·1) A†`. -/
lemma coordV_actRest (a b c d : ℂ) (m : ℝ) :
    coordV (!![a, b; c, d] * ((m : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (!![a, b; c, d])ᴴ) =
      ![m * (c.re * a.re + c.im * a.im + d.re * b.re + d.im * b.im),
        m * (c.im * a.re - c.re * a.im + d.im * b.re - d.re * b.im),
        m * (a.re * a.re + a.im * a.im + b.re * b.re + b.im * b.im - c.re * c.re - c.im * c.im -
          d.re * d.re - d.im * d.im) / 2] := by
  rw [actRest_entries]
  ext i
  fin_cases i <;> simp [coordV, Complex.mul_re, Complex.mul_im, -mul_eq_mul_left_iff] <;> ring

lemma unitVec_succ_zero :
    (Lightlike.Lorentz.Poincare.unitVec (0 : Fin 3).succ).1 = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lightlike.Lorentz.Poincare.unitVec, Lightlike.Lorentz.Poincare.ofVec]

lemma unitVec_succ_one :
    (Lightlike.Lorentz.Poincare.unitVec (1 : Fin 3).succ).1 = !![0, -Complex.I; Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lightlike.Lorentz.Poincare.unitVec, Lightlike.Lorentz.Poincare.ofVec]

lemma unitVec_succ_two :
    (Lightlike.Lorentz.Poincare.unitVec (2 : Fin 3).succ).1 = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lightlike.Lorentz.Poincare.unitVec, Lightlike.Lorentz.Poincare.ofVec]

set_option maxHeartbeats 2000000 in
/-- **Covariance of the Pauli–Lubanski combination, as a polynomial identity**: for every `2 × 2` matrix
`A = [[a, b], [c, d]]` and `P = m A A†`,
`adj(A) X^μ_P A = det(A) Σ_k Λ(A)^μ{}_{k+1} X^{k+1}_{(m,0)}`. -/
lemma adjugate_mul_plGen_mul (a b c d : ℂ) (m : ℝ) (μ : Fin 4) :
    adjugate !![a, b; c, d] *
      plGen (coord0 (!![a, b; c, d] * ((m : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (!![a, b; c, d])ᴴ))
        (coordV (!![a, b; c, d] * ((m : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (!![a, b; c, d])ᴴ)) μ *
      !![a, b; c, d] =
    (a * d - b * c) • ∑ k : Fin 3,
      ((coordM (!![a, b; c, d] * (Lightlike.Lorentz.Poincare.unitVec k.succ).1 * (!![a, b; c, d])ᴴ) μ : ℝ) : ℂ) •
        plGen m 0 k.succ := by
  rw [coord0_actRest, coordV_actRest, Fin.sum_univ_three, unitVec_succ_zero, unitVec_succ_one,
    unitVec_succ_two]
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
  · simp [plGen, pauliM, coordM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    apply Complex.ext <;> simp <;> ring

end Lightlike.Poincare
