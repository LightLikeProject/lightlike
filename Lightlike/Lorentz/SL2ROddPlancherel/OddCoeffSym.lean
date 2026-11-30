import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddCoeffRot
import Lightlike.Lorentz.SL2RPlancherel.PrincipalPairing
import Lightlike.Lorentz.SL2ROddPlancherel.OddBlockClaims

/-!
# Symmetries of the matrix coefficients and the ladder relations in the left index

`Φ_{m,n}(-ξ) = (-1)^{m-n} Φ_{m,n}(ξ)` (`mcoefO_neg_arg`, conjugation by the rotation `k_{π/2}`),
`Φ_{m,n}(ξ) = conj Φ_{n,m}(-ξ)` (`mcoefO_swap`, unitarity), hence `Φ_{m,n} = (-1)^{m-n} conj Φ_{n,m}`.
Applying the ladder relations of `OddCoeffRot.lean` to `Φ_{n,m}` and conjugating gives the relations in the left
index: with `a = n + ε/2`, `b = -(m + ε/2)`,
`ladUp_{b,a} Φ_{m,n} = -conj(s + m + ε) Φ_{m-1,n}` and `ladDown_{b,a} Φ_{m,n} = conj(s - m) Φ_{m+1,n}`.
-/

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz Lightlike.Lorentz.SL2RPlancherel

variable (ε : ℤ) (ν : ℝ)

/-- **The Weyl symmetry**: `Φ_{m,n}(-ξ) = (-1)^{m-n} Φ_{m,n}(ξ)`. -/
theorem mcoefO_neg_arg (ξ : ℝ) (m n : ℤ) :
    mcoefO ε ν m n (-ξ) = (-1 : ℂ) ^ (m - n) * mcoefO ε ν m n ξ := by
  have h := inner_weightL2_kak ε ν (Real.pi / 2) ξ (-(Real.pi / 2)) m n
  rw [rot_mul_aR_mul_rot] at h
  have h' : mcoefO ε ν m n (-ξ) = _ := h
  rw [h']
  congr 1
  have e : -(((2 * m + ε : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * I +
      ((2 * n + ε : ℤ) : ℂ) * ((-(Real.pi / 2) : ℝ) : ℂ) * I) = ((m - n : ℤ) : ℂ) * (-(Real.pi * I)) := by
    push_cast; ring
  rw [e, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- **Unitarity**: `Φ_{m,n}(ξ) = conj Φ_{n,m}(-ξ)`. -/
theorem mcoefO_swap (ξ : ℝ) (m n : ℤ) :
    mcoefO ε ν m n ξ = (starRingEnd ℂ) (mcoefO ε ν n m (-ξ)) := by
  rw [show mcoefO ε ν n m (-ξ) =
      inner ℂ (weightL2 ε ν n) (principalSeries ε ν (aR (-ξ)) (weightL2 ε ν m)) from rfl,
    inner_conj_symm, inner_aR_neg_weightL2]

/-- `Φ_{m,n} = (-1)^{n-m} conj Φ_{n,m}`. -/
theorem mcoefO_eq_conj (ξ : ℝ) (m n : ℤ) :
    mcoefO ε ν m n ξ = (-1 : ℂ) ^ (n - m) * (starRingEnd ℂ) (mcoefO ε ν n m ξ) := by
  rw [mcoefO_swap, mcoefO_neg_arg, map_mul, map_zpow₀, map_neg, map_one]

lemma differentiable_mcoefO (m n : ℤ) : Differentiable ℝ (mcoefO ε ν m n) := fun ξ =>
  (hasDerivAt_mcoefO ε ν m n ξ).differentiableAt

lemma neg_one_zpow_sub_one (k : ℤ) : (-1 : ℂ) ^ (k - 1) = -(-1 : ℂ) ^ k := by
  rw [zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; simp

lemma neg_one_zpow_ne_zero (k : ℤ) : (-1 : ℂ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)

lemma neg_one_zpow_add_one (k : ℤ) : (-1 : ℂ) ^ (k + 1) = -(-1 : ℂ) ^ k := by
  rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring

/-- Conjugating a function and applying a ladder with real parameters commute (at points of differentiability). -/
lemma ladDown_conj_apply (a b : ℝ) (c : ℂ) {F : ℝ → ℂ} {ξ : ℝ} (hF : DifferentiableAt ℝ F ξ) :
    ladDown a b (fun x => c * (starRingEnd ℂ) (F x)) ξ =
      c * (starRingEnd ℂ) (ladDown a b F ξ) := by
  have h : HasDerivAt (fun x => (starRingEnd ℂ) (F x)) ((starRingEnd ℂ) (deriv F ξ)) ξ :=
    hF.hasDerivAt.star
  have h2 := h.const_mul c
  unfold ladDown
  rw [h2.deriv]
  simp only [map_sub, map_neg, map_mul, Complex.conj_ofReal]
  ring

lemma ladUp_conj_apply (a b : ℝ) (c : ℂ) {F : ℝ → ℂ} {ξ : ℝ} (hF : DifferentiableAt ℝ F ξ) :
    ladUp a b (fun x => c * (starRingEnd ℂ) (F x)) ξ = c * (starRingEnd ℂ) (ladUp a b F ξ) := by
  have h : HasDerivAt (fun x => (starRingEnd ℂ) (F x)) ((starRingEnd ℂ) (deriv F ξ)) ξ :=
    hF.hasDerivAt.star
  have h2 := h.const_mul c
  unfold ladUp
  rw [h2.deriv]
  simp only [map_sub, map_mul, Complex.conj_ofReal]
  ring

/-- **The raising ladder in the left index**: `ladUp_{b,a} Φ_{m,n} = -conj(s + m + ε) Φ_{m-1,n}`,
`a = n + ε/2`, `b = -(m + ε/2)`. -/
theorem ladUp_mcoefO_left (m n : ℤ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ladUp (-((m : ℝ) + (ε : ℝ) / 2)) ((n : ℝ) + (ε : ℝ) / 2) (mcoefO ε ν m n) ξ =
      -(starRingEnd ℂ) (weightExp ε ν + m + ε) * mcoefO ε ν (m - 1) n ξ := by
  have hD := ladDown_mcoefO ε ν n m hξ
  have e1 : mcoefO ε ν n m = fun x => (-1 : ℂ) ^ (m - n) * (starRingEnd ℂ) (mcoefO ε ν m n x) := by
    funext x; exact mcoefO_eq_conj ε ν x n m
  have e2 : mcoefO ε ν n (m - 1) ξ = (-1 : ℂ) ^ (m - 1 - n) * (starRingEnd ℂ) (mcoefO ε ν (m - 1) n ξ) :=
    mcoefO_eq_conj ε ν ξ n (m - 1)
  rw [e1] at hD
  rw [ladDown_conj_apply _ _ _ (differentiable_mcoefO ε ν m n ξ), e2] at hD
  have hneg : ladUp (-((m : ℝ) + (ε : ℝ) / 2)) ((n : ℝ) + (ε : ℝ) / 2) (mcoefO ε ν m n) ξ =
      -ladDown ((m : ℝ) + (ε : ℝ) / 2) (-((n : ℝ) + (ε : ℝ) / 2)) (mcoefO ε ν m n) ξ := by
    have := ladUp_eq_neg_ladDown ((m : ℝ) + (ε : ℝ) / 2) (-((n : ℝ) + (ε : ℝ) / 2)) (mcoefO ε ν m n) ξ
    simpa using this
  rw [hneg]
  have hs : (-1 : ℂ) ^ (m - 1 - n) = -(-1 : ℂ) ^ (m - n) := by
    rw [show m - 1 - n = (m - n) - 1 by ring, neg_one_zpow_sub_one]
  rw [hs] at hD
  have hz := neg_one_zpow_ne_zero (m - n)
  have : (starRingEnd ℂ) (ladDown ((m : ℝ) + (ε : ℝ) / 2) (-((n : ℝ) + (ε : ℝ) / 2)) (mcoefO ε ν m n) ξ) =
      (weightExp ε ν + m + ε) * (starRingEnd ℂ) (mcoefO ε ν (m - 1) n ξ) := by
    apply mul_left_cancel₀ hz
    linear_combination hD
  have h2 := congrArg (starRingEnd ℂ) this
  simp only [Complex.conj_conj, map_mul] at h2
  rw [h2]
  ring

/-- **The lowering ladder in the left index**: `ladDown_{b,a} Φ_{m,n} = conj(s - m) Φ_{m+1,n}`. -/
theorem ladDown_mcoefO_left (m n : ℤ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ladDown (-((m : ℝ) + (ε : ℝ) / 2)) ((n : ℝ) + (ε : ℝ) / 2) (mcoefO ε ν m n) ξ =
      (starRingEnd ℂ) (weightExp ε ν - m) * mcoefO ε ν (m + 1) n ξ := by
  have hU := ladUp_mcoefO ε ν n m hξ
  have e1 : mcoefO ε ν n m = fun x => (-1 : ℂ) ^ (m - n) * (starRingEnd ℂ) (mcoefO ε ν m n x) := by
    funext x; exact mcoefO_eq_conj ε ν x n m
  have e2 : mcoefO ε ν n (m + 1) ξ =
      (-1 : ℂ) ^ (m + 1 - n) * (starRingEnd ℂ) (mcoefO ε ν (m + 1) n ξ) :=
    mcoefO_eq_conj ε ν ξ n (m + 1)
  rw [e1] at hU
  rw [ladUp_conj_apply _ _ _ (differentiable_mcoefO ε ν m n ξ), e2] at hU
  have hneg : ladDown (-((m : ℝ) + (ε : ℝ) / 2)) ((n : ℝ) + (ε : ℝ) / 2) (mcoefO ε ν m n) ξ =
      -ladUp ((m : ℝ) + (ε : ℝ) / 2) (-((n : ℝ) + (ε : ℝ) / 2)) (mcoefO ε ν m n) ξ := by
    have := ladUp_eq_neg_ladDown (-((m : ℝ) + (ε : ℝ) / 2)) ((n : ℝ) + (ε : ℝ) / 2) (mcoefO ε ν m n) ξ
    simp only [neg_neg] at this
    rw [this]; ring
  rw [hneg]
  have hs : (-1 : ℂ) ^ (m + 1 - n) = -(-1 : ℂ) ^ (m - n) := by
    rw [show m + 1 - n = (m - n) + 1 by ring, neg_one_zpow_add_one]
  rw [hs] at hU
  have hz := neg_one_zpow_ne_zero (m - n)
  have : (starRingEnd ℂ) (ladUp ((m : ℝ) + (ε : ℝ) / 2) (-((n : ℝ) + (ε : ℝ) / 2)) (mcoefO ε ν m n) ξ) =
      -(weightExp ε ν - m) * (starRingEnd ℂ) (mcoefO ε ν (m + 1) n ξ) := by
    apply mul_left_cancel₀ hz
    linear_combination hU
  have h2 := congrArg (starRingEnd ℂ) this
  simp only [Complex.conj_conj, map_mul, map_neg] at h2
  rw [h2]
  ring

end Lightlike.Lorentz.SL2ROddPlancherel
