import Lightlike.Poincare.ConeGeneratorL2
import Lightlike.Poincare.PauliLubanskiStone

/-!
# The Pauli–Lubanski operator of the massless representation from the Stone generators

For an invariant measure `ν` on the light cone, finite on compacts, the one-parameter subgroups `γ_{ij}` of the
Lorentz generators act on `L²(ν)` by the one-parameter unitary groups `t ↦ U(γ_{ij}(t))` of the massless helicity
representation of helicity `n/2` (`isOneParameterUnitaryGroup_lorGroupCone`). Every test function `ψ` of the cone
(`ConeTest`) lies in the domain of their Stone generator `A_{ij}` (`(1/i) d/dt` at `0`), and
`A_{ij} ψ = (1/i) M_{ij} ψ` with the pointwise generator `M_{ij}` (`generator_lorGroupCone`). Hence the
Pauli–Lubanski operator built from the Stone generators, `W^μ ψ = ½ ε^{μijk} A_{ij} (p_k ψ)`, acts on `ψ` by
`(n/2) p^μ`: `W^μ ψ = (n/2) p^μ ψ` in `L²(ν)` (`pauliLubanski_stone_massless`, the massless relation `W = h P` with
`h = n/2`), and `W_μ W^μ ψ = Σ_μ η_{μμ} (n/2)² p^μ p^μ ψ = 0` because `p² = 0` on the cone
(`pauliLubanski_sq_stone_massless`).

## References

* X. Bekaert, N. Boulanger, *The unitary representations of the Poincaré group in any spacetime dimension*,
  arXiv:hep-th/0611263v2, §1.2 (page 4 of v2: `W^μ = ½ ε^{μνρσ} M_{νρ} P_σ`), §3.3 (pages 14–15: the helicity
  representations of the massless little group, `W = h P`).
-/

open MeasureTheory Filter Topology Matrix Lightlike.Lorentz Lightlike.OperatorAlgebras.Spectral.Stone

namespace Lightlike.Poincare

noncomputable section

/-! ## Multiplication of a test function by a function smooth near its support -/

/-- The norm of `p = 0` is `0`. -/
lemma spNorm_zero : spNorm 0 = 0 := by simp [spNorm]

/-- `|p| + p₃ > 0` forces `p ≠ 0`. -/
lemma ne_zero_of_good {v : Fin 3 → ℝ} (hv : 0 < spNorm v + v 2) : v ≠ 0 := by
  rintro rfl
  simp [spNorm] at hv

/-- The norm `|p|` is continuously differentiable away from `p = 0`. -/
lemma contDiffAt_spNorm {v : Fin 3 → ℝ} (hv : v ≠ 0) : ContDiffAt ℝ 1 spNorm v := by
  have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    by_contra h
    apply hv
    funext i
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    fin_cases i <;> simp [h0, h1, h2]
  unfold spNorm
  have hin : ContDiffAt ℝ 1 (fun w : Fin 3 → ℝ => w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) v := by
    have h : ∀ i : Fin 3, ContDiff ℝ 1 fun p : Fin 3 → ℝ => p i := fun i =>
      contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i
    exact ((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)).contDiffAt
  exact hin.sqrt hpos.ne'

/-- The lowered momentum coordinate `p_k` as a function of the spatial momentum on the cone. -/
def pLowC (k : Fin 4) (v : Fin 3 → ℝ) : ℝ := pLow (spNorm v) v k

/-- The lowered momentum coordinates `p_k` of the cone are continuously differentiable away from `p = 0`. -/
lemma contDiffAt_pLowC {v : Fin 3 → ℝ} (hv : v ≠ 0) (k : Fin 4) : ContDiffAt ℝ 1 (pLowC k) v := by
  have h : ∀ i : Fin 3, ContDiff ℝ 1 fun p : Fin 3 → ℝ => p i := fun i =>
    contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i
  unfold pLowC
  fin_cases k
  · simpa [pLow] using contDiffAt_spNorm hv
  · simpa [pLow] using (h 0).contDiffAt.neg
  · simpa [pLow] using (h 1).contDiffAt.neg
  · simpa [pLow] using (h 2).contDiffAt.neg

/-- The momentum coordinates `p^μ` of the cone are continuously differentiable away from `p = 0`. -/
lemma contDiffAt_momOf {v : Fin 3 → ℝ} (hv : v ≠ 0) (μ : Fin 4) :
    ContDiffAt ℝ 1 (fun w => momOf w μ) v := by
  have h : ∀ i : Fin 3, ContDiff ℝ 1 fun p : Fin 3 → ℝ => p i := fun i =>
    contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i
  fin_cases μ
  · simpa [momOf] using contDiffAt_spNorm hv
  · simpa [momOf] using (h 0).contDiffAt
  · simpa [momOf] using (h 1).contDiffAt
  · simpa [momOf] using (h 2).contDiffAt

namespace ConeTest

variable (F : ConeTest)

/-- **Multiplication of a test function** by a function that is continuously differentiable near the support. -/
def mulFun (g : (Fin 3 → ℝ) → ℂ) (hg : ∀ v ∈ tsupport F.φ, ContDiffAt ℝ 1 g v) : ConeTest where
  φ := fun v => g v * F.φ v
  contDiff := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v ∈ tsupport F.φ
    · exact (hg v hv).mul F.contDiff.contDiffAt
    · have hev : F.φ =ᶠ[𝓝 v] 0 := notMem_tsupport_iff_eventuallyEq.1 hv
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with w hw
      simp [hw]
  hasCompactSupport := F.hasCompactSupport.mul_left
  good := fun v hv => F.good v (tsupport_mul_subset_right hv)

/-- The wave function of the product is the product of the function with the wave function. -/
lemma mulFun_ψ (g : (Fin 3 → ℝ) → ℂ) (hg : ∀ v ∈ tsupport F.φ, ContDiffAt ℝ 1 g v) (Q : LightCone) :
    (F.mulFun g hg).ψ Q = g (coordV Q.1) * F.ψ Q := rfl

/-- The support of a product lies in the support of the test function. -/
lemma supp_mulFun_subset (g : (Fin 3 → ℝ) → ℂ) (hg : ∀ v ∈ tsupport F.φ, ContDiffAt ℝ 1 g v) :
    (F.mulFun g hg).supp ⊆ F.supp := fun _ hQ => tsupport_mul_subset_right hQ

/-- The complex-valued `p_k` is continuously differentiable near the support. -/
lemma contDiffAt_pLowC_complex (k : Fin 4) {v : Fin 3 → ℝ} (hv : v ∈ tsupport F.φ) :
    ContDiffAt ℝ 1 (fun w => ((pLowC k w : ℝ) : ℂ)) v :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp v (contDiffAt_pLowC (ne_zero_of_good (F.good v hv)) k)

/-- The test function `p_k ψ`. -/
def mulP (k : Fin 4) : ConeTest :=
  F.mulFun (fun w => ((pLowC k w : ℝ) : ℂ)) fun _ hv => F.contDiffAt_pLowC_complex k hv

/-- The coefficient `(n/2) p^μ` is continuously differentiable near the support. -/
lemma contDiffAt_mom (n : ℤ) (μ : Fin 4) {v : Fin 3 → ℝ} (hv : v ∈ tsupport F.φ) :
    ContDiffAt ℝ 1 (fun w => (n : ℂ) * ((momOf w μ / 2 : ℝ) : ℂ)) v := by
  have h1 : ContDiffAt ℝ 1 (fun w => momOf w μ / 2) v :=
    (contDiffAt_momOf (ne_zero_of_good (F.good v hv)) μ).div_const 2
  exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp v h1)

/-- The test function `(n/2) p^μ ψ`, the result of `W^μ` on `ψ`. -/
def mulMom (n : ℤ) (μ : Fin 4) : ConeTest :=
  F.mulFun (fun w => (n : ℂ) * ((momOf w μ / 2 : ℝ) : ℂ)) fun _ hv => F.contDiffAt_mom n μ hv

/-- The wave function of `(n/2) p^μ ψ` is `(n/2) p^μ ψ`. -/
lemma mulMom_ψ (n : ℤ) (μ : Fin 4) (Q : LightCone) :
    (F.mulMom n μ).ψ Q = (n : ℂ) * ((momVec Q.1 μ / 2 : ℝ) : ℂ) * F.ψ Q := by
  simp only [mulMom, mulFun_ψ, momVec_eq_momOf]

/-- The wave function of `p_k ψ` is `p_k ψ`. -/
lemma mulP_ψ (k : Fin 4) (Q : LightCone) :
    (F.mulP k).ψ Q = ((pLow (coord0 Q.1) (coordV Q.1) k : ℝ) : ℂ) * F.ψ Q := by
  simp only [mulP, mulFun_ψ, pLowC, coord0_eq_sqrt_lightCone]

/-! ## The generator of `p_k ψ` -/

/-- **The generator of `p_k ψ`**: `M (p_k ψ) = (d p_k)(M p) ψ + p_k M ψ`. -/
lemma genFun_mulP (n : ℤ) (k i j : Fin 4) (Q : LightCone) :
    (F.mulP k).genFun n (lorGen i j) Q =
      ((pLow (coord0 (moveVel Q.1 (lorGen i j))) (coordV (moveVel Q.1 (lorGen i j))) k : ℝ) : ℂ) * F.ψ Q +
        ((pLow (coord0 Q.1) (coordV Q.1) k : ℝ) : ℂ) * F.genFun n (lorGen i j) Q := by
  have h1 := (F.mulP k).hasDerivAt_curveStep n i j Q
  have hc : ∀ a b, HasDerivAt (fun t => (((lorCurve i j t)⁻¹ • Q : LightCone) : Matrix (Fin 2) (Fin 2) ℂ) a b)
      (moveVel Q.1 (lorGen i j) a b) 0 := fun a b => by
    change HasDerivAt (fun t => actP (lorCurve i j t)⁻¹ Q.1 a b) (moveVel Q.1 (lorGen i j) a b) 0
    simpa only [moveVel, Matrix.neg_apply] using hasDerivAt_actP_inv (isCurveAt_lorCurve i j) Q.1 a b
  have hp : HasDerivAt (fun t => ((pLow (coord0 (((lorCurve i j t)⁻¹ • Q : LightCone) : Matrix (Fin 2) (Fin 2) ℂ))
      (coordV (((lorCurve i j t)⁻¹ • Q : LightCone) : Matrix (Fin 2) (Fin 2) ℂ)) k : ℝ) : ℂ))
      ((pLow (coord0 (moveVel Q.1 (lorGen i j))) (coordV (moveVel Q.1 (lorGen i j))) k : ℝ) : ℂ) 0 :=
    (hasDerivAt_pLow hc k).ofReal_comp
  have H := hp.mul (F.hasDerivAt_curveStep n i j Q)
  have e : (fun t => helicityAct n (lorCurve i j t) (F.mulP k).ψ Q) =
      fun t => ((pLow (coord0 (((lorCurve i j t)⁻¹ • Q : LightCone) : Matrix (Fin 2) (Fin 2) ℂ))
        (coordV (((lorCurve i j t)⁻¹ • Q : LightCone) : Matrix (Fin 2) (Fin 2) ℂ)) k : ℝ) : ℂ) *
          helicityAct n (lorCurve i j t) F.ψ Q := by
    funext t
    simp only [helicityAct_eq, mulP_ψ]
    ring
  rw [e] at h1
  have h0 : ((lorCurve i j 0)⁻¹ • Q : LightCone) = Q := by simp [lorCurve_zero]
  have hv : helicityAct n (lorCurve i j 0) F.ψ Q = F.ψ Q := by rw [lorCurve_zero, helicityAct_one]
  rw [h0, hv] at H
  exact h1.unique H

/-- The generator of `p_k ψ` vanishes off the support of `ψ`. -/
lemma genFun_mulP_eq_zero (n : ℤ) (k : Fin 4) (X : Matrix (Fin 2) (Fin 2) ℂ) {Q : LightCone} (hQ : Q ∉ F.supp) :
    (F.mulP k).genFun n X Q = 0 :=
  (F.mulP k).genFun_eq_zero n X fun h => hQ (F.supp_mulFun_subset _ _ h)

/-- **The Pauli–Lubanski combination of the generators on test functions**, pointwise:
`½ ε^{μijk} M_{ij} (p_k ψ)(Q) = i (n/2) p^μ ψ(Q)`: the orbital terms `(d p_k)(M_{ij} p)` drop out in the contraction
with `ε`, and the helicity phase gives `i h p^μ`. -/
lemma sum_genFun_mulP (n : ℤ) (μ : Fin 4) (Q : LightCone) :
    ∑ i, ∑ j, ∑ k, ((1 / 2 * levi μ i j k : ℝ) : ℂ) * (F.mulP k).genFun n (lorGen i j) Q =
      Complex.I * ((n : ℂ) * ((momVec Q.1 μ / 2 : ℝ) : ℂ)) * F.ψ Q := by
  by_cases hQ : Q ∈ F.supp
  · have hmv : ∀ i j k, pLow (coord0 (moveVel Q.1 (lorGen i j))) (coordV (moveVel Q.1 (lorGen i j))) k =
        -(![1, -1, -1, -1] k * lorAct (coord0 Q.1) (coordV Q.1) i j k) := by
      intro i j k
      have := pLow_moveVel (coord0 Q.1) (coordV Q.1) i j k
      rwa [momH_coords Q.2.1.1] at this
    have hzero : ∀ i j, ∑ k, ((1 / 2 * levi μ i j k : ℝ) : ℂ) *
        ((pLow (coord0 (moveVel Q.1 (lorGen i j))) (coordV (moveVel Q.1 (lorGen i j))) k : ℝ) : ℂ) = 0 := by
      intro i j
      have h := levi_contract_lorAct (coord0 Q.1) (coordV Q.1) μ i j
      have h' := congrArg (fun x : ℝ => (x : ℂ)) h
      simp only [hmv]
      push_cast at h' ⊢
      linear_combination h'
    have hmain := plComb_genValM n Q (F.alphaC_pos_of_mem hQ) F.ψ (fderiv ℝ F.φ (coordV Q.1)) μ
    simp only [genFun_mulP]
    have hsplit : ∀ i j k, ((1 / 2 * levi μ i j k : ℝ) : ℂ) *
        (((pLow (coord0 (moveVel Q.1 (lorGen i j))) (coordV (moveVel Q.1 (lorGen i j))) k : ℝ) : ℂ) * F.ψ Q +
          ((pLow (coord0 Q.1) (coordV Q.1) k : ℝ) : ℂ) * F.genFun n (lorGen i j) Q) =
        (((1 / 2 * levi μ i j k : ℝ) : ℂ) *
          ((pLow (coord0 (moveVel Q.1 (lorGen i j))) (coordV (moveVel Q.1 (lorGen i j))) k : ℝ) : ℂ)) * F.ψ Q +
        ((1 / 2 * levi μ i j k * pLow (coord0 Q.1) (coordV Q.1) k : ℝ) : ℂ) *
          genValM n Q F.ψ (fderiv ℝ F.φ (coordV Q.1)) (lorGen i j) := by
      intro i j k
      simp only [genFun]
      push_cast
      ring
    have hS1 : ∑ i, ∑ j, ∑ k, (((1 / 2 * levi μ i j k : ℝ) : ℂ) *
        ((pLow (coord0 (moveVel Q.1 (lorGen i j))) (coordV (moveVel Q.1 (lorGen i j))) k : ℝ) : ℂ)) *
          F.ψ Q = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, hzero i j, zero_mul]
    simp only [hsplit, Finset.sum_add_distrib]
    rw [hS1, zero_add]
    exact hmain
  · simp only [genFun_mulP_eq_zero F n _ _ hQ, F.ψ_eq_zero hQ, mul_zero, Finset.sum_const_zero]

end ConeTest

/-! ## The Stone generators -/

variable {ν : Measure LightCone}

/-- `U(A)` acts on `L²` as the isometry `helL2`. -/
lemma helL2E_apply (n : ℤ) (hν : ∀ A : SL2C, MeasurePreserving (fun Q : LightCone => A • Q) ν ν) (A : SL2C)
    (f : Lp ℂ 2 ν) : helL2E n hν A f = helL2 n hν A f := rfl

/-- The one-parameter unitary group of the Lorentz generator `M_{ij}` on `L²` of the cone. -/
def lorGroupCone (n : ℤ) (hν : ∀ A : SL2C, MeasurePreserving (fun Q : LightCone => A • Q) ν ν) (i j : Fin 4) :
    ℝ → (Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν) :=
  fun t => helL2E n hν (lorCurve i j t)

/-- **The Lorentz generators give one-parameter unitary groups on `L²` of the cone.** -/
theorem isOneParameterUnitaryGroup_lorGroupCone (n : ℤ)
    (hν : ∀ A : SL2C, MeasurePreserving (fun Q : LightCone => A • Q) ν ν) (i j : Fin 4) :
    IsOneParameterUnitaryGroup (lorGroupCone n hν i j) where
  map_zero f := by
    simp only [lorGroupCone, helL2E_apply, lorCurve_zero, helL2_one]
  map_add s t f := by
    simp only [lorGroupCone, helL2E_apply, lorCurve_add, helL2_mul]

/-- **The Stone generator on test functions**: `ψ` lies in the domain of the Stone generator `A_{ij}` of
`t ↦ U(γ_{ij}(t))`, and `A_{ij} ψ = (1/i) M_{ij} ψ`. -/
theorem generator_lorGroupCone (n : ℤ) [IsFiniteMeasureOnCompacts ν]
    (hν : ∀ A : SL2C, MeasurePreserving (fun Q : LightCone => A • Q) ν ν) (F : ConeTest) (i j : Fin 4) :
    ∃ h : F.toL2 ν ∈ (generator (lorGroupCone n hν i j)).domain,
      generator (lorGroupCone n hν i j) ⟨F.toL2 ν, h⟩ = Complex.I⁻¹ • F.genL2 n ν (lorGen i j) := by
  rw [exists_generator_eq_iff]
  have h := (F.tendsto_diffQuot_cone n hν i j).const_smul Complex.I⁻¹
  refine h.congr' (Filter.Eventually.of_forall fun t => ?_)
  simp only [generatorQuotient, lorGroupCone, helL2E_apply, mul_inv, mul_smul]

/-! ## The Pauli–Lubanski operator -/

/-- **The Pauli–Lubanski operator from the Stone generators**: `W^μ ψ = ½ ε^{μijk} A_{ij} (p_k ψ)` for a test
function `ψ`, where `A_{ij}` is the Stone generator of `t ↦ U(γ_{ij}(t))`. -/
def plStone (n : ℤ) [IsFiniteMeasureOnCompacts ν]
    (hν : ∀ A : SL2C, MeasurePreserving (fun Q : LightCone => A • Q) ν ν) (μ : Fin 4) (F : ConeTest) :
    Lp ℂ 2 ν :=
  ∑ i, ∑ j, ∑ k, ((1 / 2 * levi μ i j k : ℝ) : ℂ) •
    generator (lorGroupCone n hν i j)
      ⟨(F.mulP k).toL2 ν, (generator_lorGroupCone n hν (F.mulP k) i j).fst⟩

/-- The class of a triple sum is almost everywhere the sum of the classes. -/
lemma coeFn_sum3 (g : Fin 4 → Fin 4 → Fin 4 → Lp ℂ 2 ν) :
    ⇑(∑ i, ∑ j, ∑ k, g i j k) =ᵐ[ν] fun Q => ∑ i, ∑ j, ∑ k, g i j k Q := by
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h : ∀ i, ⇑(∑ j, ∑ k, g i j k) =ᵐ[ν] fun Q => ∑ j, ∑ k, g i j k Q := fun i =>
    (Lp.coeFn_finsetSum _ _).trans (by
      refine (eventuallyEq_sum fun j _ => Lp.coeFn_finsetSum _ _).trans ?_
      filter_upwards with Q
      simp [Finset.sum_apply])
  filter_upwards [ae_all_iff.2 h] with Q hQ
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hQ i

namespace ConeTest

variable (F : ConeTest)

/-- **`W^μ ψ = (n/2) p^μ ψ` in `L²`**: the Pauli–Lubanski operator built from the Stone generators of the massless
representation of helicity `n/2` acts on a test function by multiplication by `(n/2) p^μ`. -/
theorem plStone_eq (n : ℤ) [IsFiniteMeasureOnCompacts ν]
    (hν : ∀ A : SL2C, MeasurePreserving (fun Q : LightCone => A • Q) ν ν) (μ : Fin 4) :
    plStone n hν μ F = (F.mulMom n μ).toL2 ν := by
  have hg : ∀ i j k, generator (lorGroupCone n hν i j)
      ⟨(F.mulP k).toL2 ν, (generator_lorGroupCone n hν (F.mulP k) i j).fst⟩ =
        Complex.I⁻¹ • (F.mulP k).genL2 n ν (lorGen i j) :=
    fun i j k => (generator_lorGroupCone n hν (F.mulP k) i j).snd
  unfold plStone
  simp only [hg]
  apply Lp.ext
  have hA : ∀ᵐ Q ∂ν, ∀ i j k,
      (((1 / 2 * levi μ i j k : ℝ) : ℂ) • (Complex.I⁻¹ • (F.mulP k).genL2 n ν (lorGen i j)) : Lp ℂ 2 ν) Q =
        ((1 / 2 * levi μ i j k : ℝ) : ℂ) * (Complex.I⁻¹ * (F.mulP k).genFun n (lorGen i j) Q) := by
    simp only [ae_all_iff]
    intro i j k
    filter_upwards [Lp.coeFn_smul (((1 / 2 * levi μ i j k : ℝ) : ℂ))
      (Complex.I⁻¹ • (F.mulP k).genL2 n ν (lorGen i j)),
      Lp.coeFn_smul Complex.I⁻¹ ((F.mulP k).genL2 n ν (lorGen i j)),
      (F.mulP k).coeFn_genL2 n (ν := ν) (lorGen i j)] with Q e1 e2 e3
    rw [e1, Pi.smul_apply, smul_eq_mul, e2, Pi.smul_apply, smul_eq_mul, e3]
  filter_upwards [coeFn_sum3 (fun i j k => ((1 / 2 * levi μ i j k : ℝ) : ℂ) •
    (Complex.I⁻¹ • (F.mulP k).genL2 n ν (lorGen i j))), hA, (F.mulMom n μ).coeFn_toL2 (ν := ν)] with Q h1 h2 h3
  rw [h1, h3]
  simp only [h2]
  have key := F.sum_genFun_mulP n μ Q
  have e : ∀ i j k, ((1 / 2 * levi μ i j k : ℝ) : ℂ) * (Complex.I⁻¹ * (F.mulP k).genFun n (lorGen i j) Q) =
      Complex.I⁻¹ * (((1 / 2 * levi μ i j k : ℝ) : ℂ) * (F.mulP k).genFun n (lorGen i j) Q) :=
    fun i j k => mul_left_comm _ _ _
  simp only [e, ← Finset.mul_sum, key, F.mulMom_ψ]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp

/-- `i (n/2) p^μ ψ` is `i` times the wave function of `(n/2) p^μ ψ`. -/
lemma plMasslessAct_eq (n : ℤ) (μ : Fin 4) :
    plMasslessAct n F.ψ μ = fun Q => Complex.I * (F.mulMom n μ).ψ Q := by
  funext Q
  rw [F.mulMom_ψ]
  simp only [plMasslessAct]
  ring

/-- `i (n/2) p^μ ψ` is square integrable for every measure finite on compacts. -/
lemma memLp_plMasslessAct (n : ℤ) [IsFiniteMeasureOnCompacts ν] (μ : Fin 4) :
    MemLp (plMasslessAct n F.ψ μ) 2 ν := by
  rw [F.plMasslessAct_eq]
  exact ((F.mulMom n μ).continuous_ψ.const_mul Complex.I).memLp_of_hasCompactSupport
    ((F.mulMom n μ).hasCompactSupport_ψ.comp_left (g := fun x : ℂ => Complex.I * x) (by simp))

/-- **`W^μ ψ = (n/2) p^μ ψ`, the Pauli–Lubanski operator from the Stone generators**: for a test function `ψ`,
`½ ε^{μijk} A_{ij} (p_k ψ) = (1/i) (i (n/2) p^μ ψ)` in `L²(ν)`, where `A_{ij}` is the Stone generator of
`t ↦ U(γ_{ij}(t))` (`generator_lorGroupCone`): the generators of the massless representation of helicity `n/2` give
`W = h P` with `h = n/2`. -/
theorem pauliLubanski_stone_massless (n : ℤ) [IsFiniteMeasureOnCompacts ν]
    (hν : ∀ A : SL2C, MeasurePreserving (fun Q : LightCone => A • Q) ν ν) (μ : Fin 4) :
    ∑ i, ∑ j, ∑ k, ((1 / 2 * levi μ i j k : ℝ) : ℂ) •
        generator (lorGroupCone n hν i j)
          ⟨(F.mulP k).toL2 ν, (generator_lorGroupCone n hν (F.mulP k) i j).fst⟩ =
      Complex.I⁻¹ • (F.memLp_plMasslessAct n (ν := ν) μ).toLp (plMasslessAct n F.ψ μ) := by
  have h := F.plStone_eq n hν μ
  unfold plStone at h
  rw [h]
  apply Lp.ext
  filter_upwards [(F.mulMom n μ).coeFn_toL2 (ν := ν),
    Lp.coeFn_smul Complex.I⁻¹ ((F.memLp_plMasslessAct n (ν := ν) μ).toLp (plMasslessAct n F.ψ μ)),
    (F.memLp_plMasslessAct n (ν := ν) μ).coeFn_toLp] with Q h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, F.plMasslessAct_eq]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp

/-- **`W²` vanishes pointwise**: `Σ_μ η_{μμ} ((n/2) p^μ)² = (n²/4) p² = 0` on the cone. -/
lemma sum_mulMom_sq (n : ℤ) (Q : LightCone) :
    ∑ μ, minkW μ * ((F.mulMom n μ).mulMom n μ).ψ Q = 0 := by
  have hsq := coord0_sq_lightCone Q
  simp only [mulMom_ψ, Fin.sum_univ_four, minkW, momVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hsqC : ((coord0 Q.1 : ℝ) : ℂ) ^ 2 =
      ((coordV Q.1 0 : ℝ) : ℂ) ^ 2 + ((coordV Q.1 1 : ℝ) : ℂ) ^ 2 + ((coordV Q.1 2 : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast hsq
  push_cast
  linear_combination ((n : ℂ) ^ 2 / 4 * F.ψ Q) * hsqC

/-- **`W_μ W^μ ψ = 0`, from the Stone generators**: applying the Pauli–Lubanski operator built from the Stone
generators twice, `W^μ ψ = (n/2) p^μ ψ` and then `W^μ (W^μ ψ) = ((n/2) p^μ)² ψ`, the Minkowski sum
`Σ_μ η_{μμ} W^μ (W^μ ψ)` vanishes in `L²(ν)` because `p² = 0` on the cone. -/
theorem pauliLubanski_sq_stone_massless (n : ℤ) [IsFiniteMeasureOnCompacts ν]
    (hν : ∀ A : SL2C, MeasurePreserving (fun Q : LightCone => A • Q) ν ν) :
    ∑ μ, minkW μ • plStone n hν μ (F.mulMom n μ) = 0 := by
  have e : ∀ μ, plStone n hν μ (F.mulMom n μ) = ((F.mulMom n μ).mulMom n μ).toL2 ν :=
    fun μ => (F.mulMom n μ).plStone_eq n hν μ
  simp only [e]
  apply Lp.ext
  have hT : ∀ᵐ Q ∂ν, ∀ μ, (minkW μ • ((F.mulMom n μ).mulMom n μ).toL2 ν : Lp ℂ 2 ν) Q =
      minkW μ * ((F.mulMom n μ).mulMom n μ).ψ Q := by
    simp only [ae_all_iff]
    intro μ
    filter_upwards [Lp.coeFn_smul (minkW μ) (((F.mulMom n μ).mulMom n μ).toL2 ν),
      ((F.mulMom n μ).mulMom n μ).coeFn_toL2 (ν := ν)] with Q e1 e2
    rw [e1, Pi.smul_apply, smul_eq_mul, e2]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun μ => minkW μ • ((F.mulMom n μ).mulMom n μ).toL2 ν),
    hT, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := ν)] with Q h1 h2 h3
  rw [h1, h3]
  simp only [h2]
  exact F.sum_mulMom_sq n Q

end ConeTest

end

end Lightlike.Poincare
