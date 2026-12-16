import Lightlike.FieldTheory.DimReg.OneLoopGeneral
import Lightlike.FieldTheory.DimReg.Continuation

/-!
# The general master formula continued to complex dimension

The right side of the one-loop integral with a numerator power (`integral_oneLoop_general`, Weinzierl,
arXiv:hep-ph/0604068, eq. (2.63)), as a function of the dimension:
`G(D) = π^{D/2} Γ(D/2 + b) Γ(ν - b - D/2) / (Γ(D/2) Γ(ν)) · U^{-D/2-b} F^{D/2+b-ν}`, `D ∈ ℂ`
(`dimRegMasterGen`). It is meromorphic on `ℂ` (`meromorphic_dimRegMasterGen`), equal to the integral at the integer
dimensions `d ≥ 1` with `-d/2 < b < ν - d/2` (`integral_oneLoop_general_eq_dimRegMasterGen`), and analytic at every `D`
where neither `D/2 + b` nor `ν - b - D/2` is a pole of `Γ` (`analyticAt_dimRegMasterGen`). The case `b = 0`, `U = 1`
is `dimRegMaster` (`dimRegMasterGen_zero_one`).

The exact pole set is not stated: the zeros of `1/Γ(D/2)` can cancel poles of `Γ(D/2 + b)` (for integer `b`), so the
poles are a subset of the two families `D = -2b - 2j` and `D = 2(ν - b) + 2j`, `j ∈ ℕ`.
-/

open Real

namespace Lightlike.FieldTheory.DimReg

/-- **The general master formula as a function of the dimension** `D ∈ ℂ`:
`G(D) = π^{D/2} Γ(D/2 + b) Γ(ν - b - D/2)/Γ(ν) · Γ(D/2)⁻¹ · U^{-D/2-b} F^{D/2+b-ν}`. -/
noncomputable def dimRegMasterGen (ν b U F : ℝ) (D : ℂ) : ℂ :=
  (π : ℂ) ^ (D / 2) * Complex.Gamma (D / 2 + b) * Complex.Gamma (ν - b - D / 2) / Complex.Gamma ν *
    (Complex.Gamma (D / 2))⁻¹ * (U : ℂ) ^ (-(D / 2 + b)) * (F : ℂ) ^ (D / 2 + b - ν)

variable {ν b U F : ℝ}

/-- `c^{g(D)}` with `c > 0` real and `g` affine in `D` is entire. -/
lemma differentiable_cpow_affine {c : ℝ} (hc : 0 < c) (α β : ℂ) :
    Differentiable ℂ fun D : ℂ => (c : ℂ) ^ (α * D + β) :=
  ((differentiable_id.const_mul α).add_const β).const_cpow (Or.inl (by exact_mod_cast hc.ne'))

/-- **The general master formula is meromorphic in the dimension.** -/
theorem meromorphic_dimRegMasterGen (hU : 0 < U) (hF : 0 < F) : Meromorphic (dimRegMasterGen ν b U F) := fun D => by
  have hpi : AnalyticAt ℂ (fun D : ℂ => (π : ℂ) ^ (D / 2)) D := by
    have := (differentiable_cpow_affine pi_pos (1 / 2) 0).analyticAt D
    simpa [div_eq_inv_mul, mul_comm] using this
  have hUa : AnalyticAt ℂ (fun D : ℂ => (U : ℂ) ^ (-(D / 2 + b))) D := by
    have := (differentiable_cpow_affine hU (-(1 / 2)) (-b)).analyticAt D
    convert this using 2 with D; ring_nf
  have hFa : AnalyticAt ℂ (fun D : ℂ => (F : ℂ) ^ (D / 2 + b - ν)) D := by
    have := (differentiable_cpow_affine hF (1 / 2) (b - ν)).analyticAt D
    convert this using 2 with D; ring_nf
  have hinv : AnalyticAt ℂ (fun D : ℂ => (Complex.Gamma (D / 2))⁻¹) D :=
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const 2)).analyticAt D
  have hG1 : MeromorphicAt (fun D : ℂ => Complex.Gamma (D / 2 + b)) D :=
    (Meromorphic.Gamma _).comp_analyticAt (g := fun D : ℂ => D / 2 + (b : ℂ)) (by fun_prop)
  have hG2 : MeromorphicAt (fun D : ℂ => Complex.Gamma (ν - b - D / 2)) D :=
    (Meromorphic.Gamma _).comp_analyticAt (g := fun D : ℂ => (ν : ℂ) - b - D / 2) (by fun_prop)
  exact (((((hpi.meromorphicAt.mul hG1).mul hG2).div (MeromorphicAt.const _ D)).mul hinv.meromorphicAt).mul
    hUa.meromorphicAt).mul hFa.meromorphicAt

/-- At an integer dimension the general master formula is the real value of `integral_oneLoop_general`. -/
theorem dimRegMasterGen_natCast (hU : 0 < U) (hF : 0 < F) (d : ℕ) :
    dimRegMasterGen ν b U F d = ((π ^ ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2 + b) * Gamma (ν - b - d / 2) /
      (Gamma ((d : ℝ) / 2) * Gamma ν) * U ^ (-((d : ℝ) / 2 + b)) * F ^ ((d : ℝ) / 2 + b - ν) : ℝ) : ℂ) := by
  unfold dimRegMasterGen
  have h1 : (π : ℂ) ^ ((d : ℂ) / 2) = ((π ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow pi_pos.le]; push_cast; rfl
  have h2 : (U : ℂ) ^ (-((d : ℂ) / 2 + b)) = ((U ^ (-((d : ℝ) / 2 + b)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hU.le]; push_cast; rfl
  have h3 : (F : ℂ) ^ ((d : ℂ) / 2 + b - ν) = ((F ^ ((d : ℝ) / 2 + b - ν) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hF.le]; push_cast; rfl
  have g1 : Complex.Gamma ((d : ℂ) / 2 + b) = ((Gamma ((d : ℝ) / 2 + b) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have g2 : Complex.Gamma ((ν : ℂ) - b - (d : ℂ) / 2) = ((Gamma (ν - b - d / 2) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have g3 : Complex.Gamma ((d : ℂ) / 2) = ((Gamma ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [h1, h2, h3, g1, g2, g3, Complex.Gamma_ofReal]
  push_cast; ring

/-- **The general one-loop integral equals the continuation at its integer dimensions**: for `d ≥ 1`,
`-d/2 < b < ν - d/2` and `U, F > 0`, `∫ dᵈk (k²)^b (U k² + F)^{-ν} = G(d)`. -/
theorem integral_oneLoop_general_eq_dimRegMasterGen {d : ℕ} (hd : 0 < d) (hb : -((d : ℝ) / 2) < b)
    (hbν : b < ν - d / 2) (hU : 0 < U) (hF : 0 < F) :
    ((∫ k : EuclideanSpace ℝ (Fin d), (‖k‖ ^ 2) ^ b * (U * ‖k‖ ^ 2 + F) ^ (-ν) : ℝ) : ℂ) =
      dimRegMasterGen ν b U F d := by
  rw [(integral_oneLoop_general hd hb hbν hU hF).2, dimRegMasterGen_natCast hU hF]

/-- **The general master formula is analytic away from the poles of its two Gamma factors**: at every `D` with
`D/2 + b` and `ν - b - D/2` not in `{0, -1, -2, …}`. -/
theorem analyticAt_dimRegMasterGen (hU : 0 < U) (hF : 0 < F) {D : ℂ}
    (h1 : ∀ m : ℕ, D / 2 + b ≠ -m) (h2 : ∀ m : ℕ, (ν : ℂ) - b - D / 2 ≠ -m) :
    AnalyticAt ℂ (dimRegMasterGen ν b U F) D := by
  refine (meromorphic_dimRegMasterGen hU hF D).analyticAt (DifferentiableAt.continuousAt (𝕜 := ℂ) ?_)
  have dG1 : DifferentiableAt ℂ (fun D : ℂ => Complex.Gamma (D / 2 + b)) D := by
    have hf : DifferentiableAt ℂ (fun D : ℂ => D / 2 + (b : ℂ)) D := by fun_prop
    exact (Complex.differentiableAt_Gamma _ h1).comp D hf
  have dG2 : DifferentiableAt ℂ (fun D : ℂ => Complex.Gamma (ν - b - D / 2)) D := by
    have hf : DifferentiableAt ℂ (fun D : ℂ => (ν : ℂ) - b - D / 2) D := by fun_prop
    exact (Complex.differentiableAt_Gamma _ h2).comp D hf
  have dpi : DifferentiableAt ℂ (fun D : ℂ => (π : ℂ) ^ (D / 2)) D :=
    (differentiableAt_id.div_const _).const_cpow (Or.inl (by exact_mod_cast pi_pos.ne'))
  have dU : DifferentiableAt ℂ (fun D : ℂ => (U : ℂ) ^ (-(D / 2 + b))) D :=
    ((differentiableAt_id.div_const _).add_const _).neg.const_cpow (Or.inl (by exact_mod_cast hU.ne'))
  have dF : DifferentiableAt ℂ (fun D : ℂ => (F : ℂ) ^ (D / 2 + b - ν)) D :=
    (((differentiableAt_id.div_const _).add_const _).sub_const _).const_cpow (Or.inl (by exact_mod_cast hF.ne'))
  have dinv : DifferentiableAt ℂ (fun D : ℂ => (Complex.Gamma (D / 2))⁻¹) D :=
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const 2)) D
  exact (((((dpi.mul dG1).mul dG2).div_const _).mul dinv).mul dU).mul dF

/-- For `b = 0` and `U = 1` the general master formula is `dimRegMaster` with `a = F`, at every `D` with `D/2` not a
pole of `Γ` (where Mathlib's `Γ` takes the value `0`, so `Γ(D/2) · Γ(D/2)⁻¹` is `0` there). -/
theorem dimRegMasterGen_zero_one {D : ℂ} (hD : ∀ m : ℕ, D / 2 ≠ -m) :
    dimRegMasterGen ν 0 1 F D = dimRegMaster ν F D := by
  have h := Complex.Gamma_ne_zero hD
  unfold dimRegMasterGen dimRegMaster
  simp only [Complex.ofReal_zero, add_zero, sub_zero, Complex.ofReal_one, Complex.one_cpow, mul_one]
  field_simp

end Lightlike.FieldTheory.DimReg
