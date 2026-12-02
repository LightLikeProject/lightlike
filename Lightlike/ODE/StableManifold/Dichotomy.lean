import Lightlike.ODE.StableManifold.Splitting

/-!
# The exponential dichotomy of a hyperbolic matrix

For a hyperbolic real matrix `A` there are complementary projections `P_s`, `P_u` commuting with `A` and constants
`K, α > 0` with `‖e^{tA} P_s‖ ≤ K e^{−αt}` and `‖e^{−tA} P_u‖ ≤ K e^{−αt}` for all `t ≥ 0` (`exists_dichotomy`): the
flow contracts the stable subspace forward in time and the unstable subspace backward in time. The projections are
annihilated by polynomials in `A` whose complex roots lie in the left, resp. right, half-plane.
-/

namespace Lightlike.ODE

open Polynomial Matrix NormedSpace

variable {n : ℕ}

local notation "E" => (Fin n → ℝ)

theorem matCLM_mul (M N : Matrix (Fin n) (Fin n) ℝ) : matCLM (M * N) = matCLM M * matCLM N := by
  ext v i; simp [matCLM, Matrix.toLin'_mul, ContinuousLinearMap.mul_apply]

theorem matCLM_one : matCLM (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext v i; simp [matCLM]

theorem matCLM_add (M N : Matrix (Fin n) (Fin n) ℝ) : matCLM (M + N) = matCLM M + matCLM N := by
  ext v i; simp [matCLM, Matrix.add_mulVec]

theorem matCLM_smul (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : matCLM (c • M) = c • matCLM M := by
  ext v i; simp [matCLM, Matrix.smul_mulVec]

theorem matCLM_neg (M : Matrix (Fin n) (Fin n) ℝ) : matCLM (-M) = -matCLM M := by
  ext v i; simp [matCLM, Matrix.neg_mulVec]

theorem commute_matCLM {M N : Matrix (Fin n) (Fin n) ℝ} (h : Commute M N) : Commute (matCLM M) (matCLM N) := by
  unfold Commute SemiconjBy; rw [← matCLM_mul, ← matCLM_mul, h.eq]

/-- `e^x y = y` when `x y = 0`. -/
theorem exp_mul_of_mul_eq_zero {x y : E →L[ℝ] E} (h : x * y = 0) : exp x * y = y := by
  rw [exp_eq_tsum ℝ, ← (expSeries_summable' (𝕂 := ℝ) x).tsum_mul_right]
  rw [tsum_eq_single 0 fun k hk => ?_]
  · simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [smul_mul_assoc, pow_succ, mul_assoc, h, mul_zero, smul_zero]

/-- For an idempotent `P` commuting with `S`, `e^{tS} P = e^{t S P} P`. -/
theorem exp_smul_mul_proj {S P : E →L[ℝ] E} (hc : Commute S P) (hP : P * P = P) (t : ℝ) :
    exp (t • S) * P = exp (t • (S * P)) * P := by
  set Q : E →L[ℝ] E := 1 - P with hQ
  have hPQ : P * Q = 0 := by rw [hQ, mul_sub, mul_one, hP, sub_self]
  have hQP : Q * P = 0 := by rw [hQ, sub_mul, one_mul, hP, sub_self]
  have hcQ : S * Q = Q * S := by rw [hQ, mul_sub, sub_mul, mul_one, one_mul, hc.eq]
  have h1 : (S * P) * (S * Q) = 0 := by
    calc (S * P) * (S * Q) = S * ((P * S) * Q) := by simp only [mul_assoc]
      _ = S * ((S * P) * Q) := by rw [hc.eq]
      _ = S * S * (P * Q) := by simp only [mul_assoc]
      _ = 0 := by rw [hPQ, mul_zero]
  have h2 : (S * Q) * (S * P) = 0 := by
    calc (S * Q) * (S * P) = S * ((Q * S) * P) := by simp only [mul_assoc]
      _ = S * ((S * Q) * P) := by rw [hcQ]
      _ = S * S * (Q * P) := by simp only [mul_assoc]
      _ = 0 := by rw [hQP, mul_zero]
  have hsplit : t • S = t • (S * P) + t • (S * Q) := by
    rw [← smul_add, ← mul_add, hQ, add_sub_cancel, mul_one]
  have hcomm : Commute (t • (S * P)) (t • (S * Q)) := by
    have : Commute (S * P) (S * Q) := by unfold Commute SemiconjBy; rw [h1, h2]
    exact (this.smul_left t).smul_right t
  have hkill : (t • (S * Q)) * P = 0 := by
    rw [smul_mul_assoc, mul_assoc, hQP, mul_zero, smul_zero]
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ (E →L[ℝ] E)
  rw [hsplit, exp_add_of_commute hcomm, mul_assoc, exp_mul_of_mul_eq_zero hkill]

theorem idem_of_split {P Q : Matrix (Fin n) (Fin n) ℝ} (h : P + Q = 1) (h0 : P * Q = 0) : P * P = P := by
  have : P * (P + Q) = P := by rw [h, mul_one]
  rwa [mul_add, h0, add_zero] at this

/-- The exponential of `t A` against an idempotent `P` commuting with `A` depends only on `A P`. -/
theorem exp_matCLM_mul_eq {A A' P : Matrix (Fin n) (Fin n) ℝ} (hP : P * P = P) (hA : Commute A P)
    (hA' : Commute A' P) (hAP : A' * P = A * P) (t : ℝ) :
    exp (t • matCLM A) * matCLM P = exp (t • matCLM A') * matCLM P := by
  have hPm : matCLM P * matCLM P = matCLM P := by rw [← matCLM_mul, hP]
  rw [exp_smul_mul_proj (commute_matCLM hA) hPm, exp_smul_mul_proj (commute_matCLM hA') hPm, ← matCLM_mul,
    ← matCLM_mul, hAP]

/-- A matrix whose complex eigenvalues all have negative real part, against an idempotent, decays. -/
theorem norm_exp_mul_le {A' P : Matrix (Fin n) (Fin n) ℝ} (h : ∀ μ, IsComplexEigenvalue A' μ → μ.re < 0) :
    ∃ K ≥ 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t → ‖exp (t • matCLM A') * matCLM P‖ ≤ K * Real.exp (-α * t) := by
  obtain ⟨C, hC, α, hα, hb⟩ := norm_exp_le_of_re_neg A' h
  refine ⟨C * ‖matCLM P‖, by positivity, α, hα, fun t ht => ?_⟩
  calc ‖exp (t • matCLM A') * matCLM P‖ ≤ ‖exp (t • matCLM A')‖ * ‖matCLM P‖ := norm_mul_le _ _
    _ ≤ C * Real.exp (-α * t) * ‖matCLM P‖ := mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg _)
    _ = C * ‖matCLM P‖ * Real.exp (-α * t) := by ring

/-- **The exponential dichotomy of a hyperbolic matrix.** -/
theorem exists_dichotomy {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHyperbolicMatrix A) :
    ∃ Ps Pu : Matrix (Fin n) (Fin n) ℝ, Ps + Pu = 1 ∧ Ps * Pu = 0 ∧ Pu * Ps = 0 ∧ Commute Ps A ∧ Commute Pu A ∧
      (∃ qs qu : ℝ[X], aeval A qs * Ps = 0 ∧ (∀ z, IsCRoot qs z → z.re < 0) ∧ aeval A qu * Pu = 0 ∧
        ∀ z, IsCRoot qu z → 0 < z.re) ∧
      ∃ K ≥ 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t →
        ‖exp (t • matCLM A) * matCLM Ps‖ ≤ K * Real.exp (-α * t) ∧
        ‖exp ((-t) • matCLM A) * matCLM Pu‖ ≤ K * Real.exp (-α * t) := by
  obtain ⟨qs, Ps, Pu, hsum, h1, h2, hcs, hcu, hqs, hrs, qu, hqu, hru⟩ := hyperbolicSplit hA
  have hPs := idem_of_split hsum h1
  have hPu := idem_of_split (by rwa [add_comm] : Pu + Ps = 1) h2
  have hcPuPs : Commute Pu Ps := by unfold Commute SemiconjBy; rw [h1, h2]
  -- the stable part
  set A1 := A * Ps + (-1 : ℝ) • Pu
  have he1 : ∀ μ, IsComplexEigenvalue A1 μ → μ.re < 0 := fun μ hμ =>
    (isComplexEigenvalue_split hsum h1 h2 hcs hqs (-1) hμ).elim (hrs μ) (fun h => by rw [h]; norm_num)
  have hc1 : Commute A1 Ps := (hcs.symm.mul_left (Commute.refl Ps)).add_left (hcPuPs.smul_left _)
  have hA1 : A1 * Ps = A * Ps := by rw [add_mul, mul_assoc, hPs, smul_mul_assoc, h2, smul_zero, add_zero]
  obtain ⟨K1, hK1, α1, hα1, hb1⟩ := norm_exp_mul_le (P := Ps) he1
  -- the unstable part, for `−A`
  set A2 := (-A) * Pu + (-1 : ℝ) • Ps
  have hq2 : aeval (-A) (qu.comp (-X)) * Pu = 0 := by
    rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, neg_neg, hqu]
  have hr2 : ∀ z, IsCRoot (qu.comp (-X)) z → z.re < 0 := by
    intro z hz
    unfold IsCRoot at hz
    rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X] at hz
    have := hru (-z) hz
    simpa using this
  have he2 : ∀ μ, IsComplexEigenvalue A2 μ → μ.re < 0 := fun μ hμ =>
    (isComplexEigenvalue_split (by rwa [add_comm] : Pu + Ps = 1) h2 h1 hcu.neg_right hq2 (-1) hμ).elim (hr2 μ)
      (fun h => by rw [h]; norm_num)
  have hc2 : Commute A2 Pu := (hcu.symm.neg_left.mul_left (Commute.refl Pu)).add_left (hcPuPs.symm.smul_left _)
  have hA2 : A2 * Pu = (-A) * Pu := by rw [add_mul, mul_assoc, hPu, smul_mul_assoc, h1, smul_zero, add_zero]
  obtain ⟨K2, hK2, α2, hα2, hb2⟩ := norm_exp_mul_le (P := Pu) he2
  refine ⟨Ps, Pu, hsum, h1, h2, hcs, hcu, ⟨qs, qu, hqs, hrs, hqu, hru⟩, max K1 K2, le_max_of_le_left hK1, min α1 α2, lt_min hα1 hα2,
    fun t ht => ⟨?_, ?_⟩⟩
  · rw [exp_matCLM_mul_eq hPs hcs.symm hc1 hA1]
    refine (hb1 t ht).trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (le_max_of_le_left hK1))
    nlinarith [min_le_left α1 α2]
  · have hneg : (-t) • matCLM A = t • matCLM (-A) := by
      rw [matCLM_neg, smul_neg]; exact neg_smul t (matCLM A)
    rw [hneg, exp_matCLM_mul_eq hPu hcu.symm.neg_left hc2 hA2]
    refine (hb2 t ht).trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (le_max_of_le_left hK1))
    nlinarith [min_le_right α1 α2]

end Lightlike.ODE
