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

/-- The spatial unit vector `e₁` as a Hermitian matrix is the Pauli matrix `σ₁`. -/
lemma unitVec_succ_zero :
    (Lightlike.Lorentz.Poincare.unitVec (0 : Fin 3).succ).1 = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lightlike.Lorentz.Poincare.unitVec, Lightlike.Lorentz.Poincare.ofVec]

/-- The spatial unit vector `e₂` as a Hermitian matrix is the Pauli matrix `σ₂`. -/
lemma unitVec_succ_one :
    (Lightlike.Lorentz.Poincare.unitVec (1 : Fin 3).succ).1 = !![0, -Complex.I; Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lightlike.Lorentz.Poincare.unitVec, Lightlike.Lorentz.Poincare.ofVec]

/-- The spatial unit vector `e₃` as a Hermitian matrix is the Pauli matrix `σ₃`. -/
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

/-- **Covariance of the Pauli–Lubanski combination**: for `A ∈ SL(2,ℂ)` and `P = A (m·1) A†`,
`A⁻¹ X^μ_P A = Σ_k Λ(A)^μ{}_{k+1} X^{k+1}_{(m,0)}`, where `Λ(A)^μ{}_ν` are the components of `A • e_ν`. -/
lemma conj_plGen_actRest (m : ℝ) (A : SL2C) (μ : Fin 4) :
    (((A⁻¹ : SL2C) : Matrix (Fin 2) (Fin 2) ℂ)) *
      plGen (coord0 (actP A ((m : ℂ) • 1))) (coordV (actP A ((m : ℂ) • 1))) μ *
        (A : Matrix (Fin 2) (Fin 2) ℂ) =
    ∑ k : Fin 3, ((Lightlike.Lorentz.Poincare.coord (A • Lightlike.Lorentz.Poincare.unitVec k.succ) μ : ℝ) : ℂ) •
      plGen m 0 k.succ := by
  have hA : (A : Matrix (Fin 2) (Fin 2) ℂ) = !![A 0 0, A 0 1; A 1 0, A 1 1] := Matrix.eta_fin_two _
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have h := A.2
    rwa [Matrix.det_fin_two] at h
  have hinv : (((A⁻¹ : SL2C)) : Matrix (Fin 2) (Fin 2) ℂ) = adjugate (A : Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.SpecialLinearGroup.coe_inv A
  have h := adjugate_mul_plGen_mul (A 0 0) (A 0 1) (A 1 0) (A 1 1) m μ
  rw [hdet, one_smul, ← hA] at h
  rw [hinv]
  exact h

/-- `σ_x = E + F`. -/
lemma pauliM_zero : pauliM 0 = matE + matF := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliM, matE, matF]

/-- `σ_y = −i (E − F)`. -/
lemma pauliM_one : pauliM 1 = (-Complex.I) • (matE - matF) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliM, matE, matF]

/-- `σ_z = H`. -/
lemma pauliM_two : pauliM 2 = matH := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliM, matH]

/-- The raising operator of the spin representation is the differential of `E`. -/
lemma opE_spin_eq (n : ℕ) : SU2Spin.opE (SU2Spin.σ n) = dSpin n matE := by
  have h : SU2Spin.opE (SU2Spin.σ n) = Lightlike.SU2.opE (Lightlike.SU2.σ n) := rfl
  rw [h, Lightlike.SU2.opE, dσ_eq n isSu2_Y, dσ_eq n isSu2_X, suY_eq, suX_eq, dSpin_sub, dSpin_smul,
    dSpin_add, smul_smul, Complex.I_mul_I]
  module

/-- The lowering operator of the spin representation is the differential of `F`. -/
lemma opF_spin_eq (n : ℕ) : SU2Spin.opF (SU2Spin.σ n) = dSpin n matF := by
  have h : SU2Spin.opF (SU2Spin.σ n) = Lightlike.SU2.opF (Lightlike.SU2.σ n) := rfl
  rw [h, Lightlike.SU2.opF, dσ_eq n isSu2_Y, dσ_eq n isSu2_X, suY_eq, suX_eq, dSpin_sub, dSpin_smul,
    dSpin_add, smul_smul, Complex.I_mul_I]
  module

/-- The Cartan operator of the spin representation is the differential of `H`. -/
lemma opH_spin_eq (n : ℕ) : SU2Spin.opH (SU2Spin.σ n) = dSpin n matH := by
  have h : SU2Spin.opH (SU2Spin.σ n) = Lightlike.SU2.opH (Lightlike.SU2.σ n) := rfl
  rw [h, Lightlike.SU2.opH, dσ_eq n isSu2_Z, suZ_eq, dSpin_smul, smul_smul]
  have h1 : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [h1, one_smul]

/-- **The spin matrices are half the differentials of the Pauli matrices**: `J_k = ½ dSpin(σ_k)`. -/
theorem dSpin_pauliM (n : ℕ) (k : Fin 3) :
    dSpin n (pauliM k) = (2 : ℂ) • Lightlike.Lorentz.Poincare.spinJ n k := by
  fin_cases k
  · show dSpin n (pauliM 0) = (2 : ℂ) • Lightlike.Lorentz.Poincare.spinJ n 0
    rw [pauliM_zero, dSpin_add]
    simp only [Lightlike.Lorentz.Poincare.spinJ, Matrix.cons_val_zero, opE_spin_eq, opF_spin_eq, smul_add,
      smul_smul]
    module
  · show dSpin n (pauliM 1) = (2 : ℂ) • Lightlike.Lorentz.Poincare.spinJ n 1
    rw [pauliM_one, dSpin_smul, dSpin_sub]
    simp only [Lightlike.Lorentz.Poincare.spinJ, Matrix.cons_val_one, Matrix.cons_val_zero, opE_spin_eq,
      opF_spin_eq, smul_sub, smul_smul]
    module
  · show dSpin n (pauliM 2) = (2 : ℂ) • Lightlike.Lorentz.Poincare.spinJ n 2
    rw [pauliM_two]
    simp only [Lightlike.Lorentz.Poincare.spinJ, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      opH_spin_eq]
    module

/-- `dSpin n` commutes with finite combinations. -/
lemma dSpin_sum_smul (n : ℕ) (c : Fin 3 → ℂ) (Y : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    dSpin n (∑ k, c k • Y k) = ∑ k, c k • dSpin n (Y k) := by
  change dSpinL n _ = _
  simp only [map_sum, map_smul]
  rfl

/-- **The generator-built Pauli–Lubanski matrix is `i` times the little-group Pauli–Lubanski vector**: for a
momentum `P` of the mass shell of mass `m > 0`, with the standard lift `L(P)`,
`dSpin(L(P)⁻¹ X^μ_P L(P)) = i · m Σ_k Λ(L(P))^μ{}_{k+1} J_k`, the same upper index `μ` on both sides. -/
theorem plMat_eq_pauliLubanski {m : ℝ} (hm : 0 < m) (n : ℕ) (P : MassShell m) (μ : Fin 4) :
    plMat hm n P μ = Complex.I • Lightlike.Lorentz.Poincare.pauliLubanski m n (stdLift hm P) μ := by
  have key := conj_plGen_actRest m (stdLift hm P) μ
  rw [stdLift_act_rest hm P] at key
  unfold plMat
  rw [key, dSpin_sum_smul]
  unfold Lightlike.Lorentz.Poincare.pauliLubanski
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [plGen_rest, dSpin_smul, dSpin_pauliM]
  module

/-- **The little-group Pauli–Lubanski vector is the Stone generator's matrix**: `W^μ = (1/i) plMat`, so that the
operator `W^μ = ½ ε^{μνρσ} A_{νρ} p_σ` built from the Stone generators (`(1/i) plMat`) acts at `P` by
`pauliLubanski m n (L(P)) μ`. -/
theorem pauliLubanski_eq_plMat {m : ℝ} (hm : 0 < m) (n : ℕ) (P : MassShell m) (μ : Fin 4) :
    Lightlike.Lorentz.Poincare.pauliLubanski m n (stdLift hm P) μ = Complex.I⁻¹ • plMat hm n P μ := by
  rw [plMat_eq_pauliLubanski, smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]

/-- The Minkowski sum `Σ_μ η_{μμ} X^μ X^μ` in signature `(+,−,−,−)`. -/
lemma sum_minkW_smul_mul {d : ℕ} (X : Fin 4 → Matrix (Fin d) (Fin d) ℂ) :
    ∑ μ, minkW μ • (X μ * X μ) = X 0 * X 0 - X 1 * X 1 - X 2 * X 2 - X 3 * X 3 := by
  simp only [Fin.sum_univ_four, minkW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, one_smul, neg_smul]
  abel

/-- **The square of the generator-built Pauli–Lubanski operator is the little-group square**:
`Σ_μ η_{μμ} (i plMat)^μ (i plMat)^μ = W⁰W⁰ − W¹W¹ − W²W² − W³W³` for the little-group vector `W` at `L(P)`. -/
theorem sq_plMat_eq_pauliLubanski_sq {m : ℝ} (hm : 0 < m) (n : ℕ) (P : MassShell m) :
    ∑ μ, minkW μ • ((Complex.I • plMat hm n P μ) * (Complex.I • plMat hm n P μ)) =
      Lightlike.Lorentz.Poincare.pauliLubanski m n (stdLift hm P) 0 *
          Lightlike.Lorentz.Poincare.pauliLubanski m n (stdLift hm P) 0 -
        Lightlike.Lorentz.Poincare.pauliLubanski m n (stdLift hm P) 1 *
          Lightlike.Lorentz.Poincare.pauliLubanski m n (stdLift hm P) 1 -
        Lightlike.Lorentz.Poincare.pauliLubanski m n (stdLift hm P) 2 *
          Lightlike.Lorentz.Poincare.pauliLubanski m n (stdLift hm P) 2 -
        Lightlike.Lorentz.Poincare.pauliLubanski m n (stdLift hm P) 3 *
          Lightlike.Lorentz.Poincare.pauliLubanski m n (stdLift hm P) 3 := by
  have h : ∀ μ, (Complex.I • plMat hm n P μ) * (Complex.I • plMat hm n P μ) =
      Lightlike.Lorentz.Poincare.pauliLubanski m n (stdLift hm P) μ *
        Lightlike.Lorentz.Poincare.pauliLubanski m n (stdLift hm P) μ := fun μ => by
    rw [plMat_eq_pauliLubanski, smul_smul, Complex.I_mul_I, neg_one_smul, neg_mul_neg]
  simp only [h]
  exact sum_minkW_smul_mul fun μ => Lightlike.Lorentz.Poincare.pauliLubanski m n (stdLift hm P) μ

/-- **`W² = −m² s(s+1)` for the little-group vector at every momentum**: with `s = n/2`,
`Σ_μ η_{μμ} W^μ W^μ = −m² s(s+1)` for `W = pauliLubanski m n (L(P))`, the vector the generator-built operator
`(1/i) plMat` has at `P`. -/
theorem pauliLubanski_sq_stdLift {m : ℝ} (hm : 0 < m) (n : ℕ) (P : MassShell m) :
    ∑ μ, minkW μ • (Lightlike.Lorentz.Poincare.pauliLubanski m n (stdLift hm P) μ *
        Lightlike.Lorentz.Poincare.pauliLubanski m n (stdLift hm P) μ) =
      (-((m : ℂ) ^ 2 * ((n : ℂ) * (n + 2) / 4))) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  rw [sum_minkW_smul_mul fun μ => Lightlike.Lorentz.Poincare.pauliLubanski m n (stdLift hm P) μ]
  exact Lightlike.Lorentz.Poincare.pauliLubanski_square m n (stdLift hm P)

end Lightlike.Poincare
