import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelTransform
import Lightlike.Lorentz.SL2ROddPlancherel.UnitaryField
import Lightlike.Lorentz.SL2RIrreducible.PrincipalComplete

/-!
# The principal parts of the left and right actions of `SL(2,ℝ)` on the target of the Plancherel transform

On one parity of the principal part `ℓ²(ℤ × ℤ; L²(0, ∞))` of the target of the Plancherel transform, `g ∈ SL(2,ℝ)` acts
on the left by the matrices of `π_{-2ρ}(g)` in the orthonormal `K`-type basis, `C_{(a,b)}(ρ) ↦ Σ_c M_{ac}(g, ρ) C_{(c,b)}(ρ)`
with `M_{ac}(g, ρ) = ⟨ê_a, π_{-2ρ}(g) ê_c⟩` (`princEquiv`), and on the right by those of `π_{-2ρ}(g⁻¹)`,
`C_{(a,b)}(ρ) ↦ Σ_c C_{(a,c)}(ρ) M_{cb}(g⁻¹, ρ)` (`princREquiv`). Both are linear isometric equivalences and
representations of `SL(2,ℝ)` (`princOp_mul`, `princREquiv_mul`), for the even and for the odd series.

The matrix of an isometry in a Hilbert basis acts isometrically on `ℓ²` (`hbMatrix_hasSum`, `tsum_norm_sq_hbMatrix`) and
multiplicatively (`hbMatrix_comp`). The vectors `ê_k = e_k/√π` of both parities form Hilbert bases (`hatBasis`, from
`weightL2_complete`; the even ones are `eHat`, `kVecL2_eq_weightL2_zero`). The entries are measurable in `ρ`
(`measurable_princCoef`, dominated convergence in the radial integral, `continuous_mcoefO_param`), so the measurable
unitary field of `UnitaryField.lean` applies (`isUnitaryField_princCoef`). The right action is the conjugate field
(`princCoefR_eq`: `conj M_{bc}(g) = M_{cb}(g⁻¹)`) acting after the exchange of the two indices (`swapPFam`).
-/

open MeasureTheory Set Filter Topology Complex Lightlike.Lorentz.SL2R
open scoped InnerProductSpace ComplexConjugate ENNReal Real

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

section hilbert

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma norm_sq_l2 (f : lp (fun _ : ι => ℂ) 2) : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num) f
  simpa [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using h

lemma summable_norm_sq_l2 (f : lp (fun _ : ι => ℂ) 2) : Summable fun i => ‖f i‖ ^ 2 := by
  have h := (lp.memℓp f).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
  simpa [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using h

lemma memℓp_two_of_summable_sq {v : ι → ℂ} (hv : Summable fun i => ‖v i‖ ^ 2) : Memℓp v 2 :=
  (memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)).2 (by
    simpa [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using hv)

/-- **The matrix of an operator in a Hilbert basis**, applied to a square-summable vector. -/
theorem hbMatrix_hasSum (b : HilbertBasis ι ℂ E) (U : E →L[ℂ] E) (v : lp (fun _ : ι => ℂ) 2) (a : ι) :
    HasSum (fun c => ⟪b a, U (b c)⟫_ℂ * v c) ⟪b a, U (b.repr.symm v)⟫_ℂ := by
  have h := (b.hasSum_repr_symm v).mapL ((innerSL ℂ (b a)).comp U)
  simpa [map_smul, inner_smul_right, mul_comm] using h

lemma norm_sq_eq_tsum_hb (b : HilbertBasis ι ℂ E) (x : E) : ‖x‖ ^ 2 = ∑' a, ‖⟪b a, x⟫_ℂ‖ ^ 2 := by
  rw [← b.repr.norm_map x, norm_sq_l2]
  exact tsum_congr fun a => by rw [b.repr_apply_apply]

lemma summable_hb (b : HilbertBasis ι ℂ E) (x : E) : Summable fun a => ‖⟪b a, x⟫_ℂ‖ ^ 2 :=
  (summable_norm_sq_l2 (b.repr x)).congr fun a => by rw [b.repr_apply_apply]

/-- The vector of `ℓ²` of a square-summable family. -/
def l2OfSummable {v : ι → ℂ} (hv : Summable fun i => ‖v i‖ ^ 2) : lp (fun _ : ι => ℂ) 2 := ⟨v, memℓp_two_of_summable_sq hv⟩

/-- **The matrix of an isometry in a Hilbert basis acts isometrically on `ℓ²`.** -/
theorem tsum_norm_sq_hbMatrix (b : HilbertBasis ι ℂ E) (U : E →L[ℂ] E) (hU : ∀ x, ‖U x‖ = ‖x‖) {v : ι → ℂ}
    (hv : Summable fun i => ‖v i‖ ^ 2) :
    Summable (fun a => ‖∑' c, ⟪b a, U (b c)⟫_ℂ * v c‖ ^ 2) ∧
      ∑' a, ‖∑' c, ⟪b a, U (b c)⟫_ℂ * v c‖ ^ 2 = ∑' c, ‖v c‖ ^ 2 := by
  have e : ∀ a, ∑' c, ⟪b a, U (b c)⟫_ℂ * v c = ⟪b a, U (b.repr.symm (l2OfSummable hv))⟫_ℂ := fun a =>
    (hbMatrix_hasSum b U (l2OfSummable hv) a).tsum_eq
  simp only [e]
  refine ⟨summable_hb b _, ?_⟩
  rw [← norm_sq_eq_tsum_hb, hU, LinearIsometryEquiv.norm_map, norm_sq_l2]
  rfl

/-- **Matrices of operators in a Hilbert basis multiply.** -/
theorem hbMatrix_comp (b : HilbertBasis ι ℂ E) (U U' : E →L[ℂ] E) {v : ι → ℂ} (hv : Summable fun i => ‖v i‖ ^ 2)
    (a : ι) :
    ∑' c, ⟪b a, U (b c)⟫_ℂ * ∑' d, ⟪b c, U' (b d)⟫_ℂ * v d = ∑' d, ⟪b a, U (U' (b d))⟫_ℂ * v d := by
  set w := b.repr.symm (l2OfSummable hv)
  have e1 : ∀ c, ∑' d, ⟪b c, U' (b d)⟫_ℂ * v d = b.repr (U' w) c := fun c => by
    rw [b.repr_apply_apply]
    exact (hbMatrix_hasSum b U' (l2OfSummable hv) c).tsum_eq
  have e2 := (hbMatrix_hasSum b U (b.repr (U' w)) a).tsum_eq
  have e3 := (hbMatrix_hasSum b (U.comp U') (l2OfSummable hv) a).tsum_eq
  simp only [e1]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.symm_apply_apply] at e2 e3
  rw [e2]
  exact e3.symm

end hilbert

/-- The even `K`-type vectors are the weight vectors of parity `0`. -/
theorem kVecL2_eq_weightL2_zero (ν : ℝ) (k : ℤ) : kVecL2 ν k = weightL2 0 ν k := by
  refine Lp.ext ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_kVecP ν k), weightL2_ae 0 ν k] with x h1 h2
  rw [show (kVecL2 ν k : ℝ → ℂ) x = _ from h1, h2]
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  simp only [kVecP, weightVec, weightExp, add_zero, Int.cast_zero, sub_zero]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), ← Complex.ofReal_log hpos.le, div_zpow,
    zpow_neg, div_eq_mul_inv, mul_comm (↑(Real.log (1 + x ^ 2)) : ℂ), mul_assoc]
  ring

/-- The normalized weight vectors `ê_k = e_k/√π` of parity `ε`. -/
def hatVec (ε : ℤ) (ν : ℝ) (k : ℤ) : L2R := (((Real.sqrt π)⁻¹ : ℝ) : ℂ) • weightL2 ε ν k

lemma eHat_eq_hatVec (ν : ℝ) (k : ℤ) : eHat ν k = hatVec 0 ν k := by
  rw [eHat, hatVec, kVecL2_eq_weightL2_zero]

lemma oHat_eq_hatVec (ν : ℝ) (k : ℤ) : oHat ν k = hatVec 1 ν k := rfl

lemma orthonormal_hatVec (ε : ℤ) (ν : ℝ) : Orthonormal ℂ (hatVec ε ν) := by
  refine ⟨fun k => norm_sqrt_pi_inv_smul _ (norm_sq_weightL2 ε ν k), fun j k hjk => ?_⟩
  simp only [hatVec, inner_smul_left, inner_smul_right, inner_weightL2_of_ne ε ν hjk, mul_zero]

lemma orthogonal_span_hatVec (ε : ℤ) (ν : ℝ) : (Submodule.span ℂ (Set.range (hatVec ε ν)))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => weightL2_complete ε ν fun k => ?_
  have h := (Submodule.mem_orthogonal _ _).1 hx (hatVec ε ν k) (Submodule.subset_span ⟨k, rfl⟩)
  simp only [hatVec, inner_smul_left, Complex.conj_ofReal] at h
  rcases mul_eq_zero.1 h with h' | h'
  · exfalso
    have : (Real.sqrt π)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 Real.pi_pos).ne'
    exact this (by exact_mod_cast h')
  · exact h'

/-- **The Hilbert basis `ê_k` of the principal series of parity `ε`.** -/
def hatBasis (ε : ℤ) (ν : ℝ) : HilbertBasis ℤ ℂ L2R :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hatVec ε ν) (orthogonal_span_hatVec ε ν)

@[simp] lemma hatBasis_apply (ε : ℤ) (ν : ℝ) (k : ℤ) : hatBasis ε ν k = hatVec ε ν k := by
  rw [hatBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- The integrand of the radial coefficient `Φ^ν_{a,c}(2t)`, as a function of `ν`. -/
lemma continuous_mcoefO_param (ε : ℤ) (a c : ℤ) (ξ : ℝ) : Continuous fun ν => mcoefO ε ν a c ξ := by
  set t := ξ / 2
  set l := Real.exp (2 * t)
  have hl : 0 < l := Real.exp_pos _
  have e : (fun ν => mcoefO ε ν a c ξ) = fun ν => ∫ x, (starRingEnd ℂ) (weightVec ε ν a x) * diagPhase ε ν c t x := by
    funext ν; rw [mcoefO_eq_diagPairing, diagPairing_eq_integral]
  rw [e]
  refine continuous_of_dominated (bound := fun x => Real.exp t * ((1 + x ^ 2)⁻¹ + (1 + (l * x) ^ 2)⁻¹))
    (fun ν => ?_) (fun ν => Eventually.of_forall fun x => ?_) ?_ (Eventually.of_forall fun x => ?_)
  · exact ((Complex.continuous_conj.comp (continuous_weightVec ε ν a)).mul
      (continuous_const.mul ((continuous_weightVec ε ν c).comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · simp only [diagPhase, norm_mul, Complex.norm_conj, Complex.norm_exp]
    have h1 := norm_weightVec_sq ε ν a x
    have h2 := norm_weightVec_sq ε ν c (Real.exp (2 * t) * x)
    have hre : (-(t : ℂ) * (I * ν - 1)).re = t := by simp
    rw [hre]
    have hA := norm_nonneg (weightVec ε ν a x)
    have hB := norm_nonneg (weightVec ε ν c (Real.exp (2 * t) * x))
    have hab : ‖weightVec ε ν a x‖ * ‖weightVec ε ν c (Real.exp (2 * t) * x)‖ ≤
        (1 + x ^ 2)⁻¹ + (1 + (l * x) ^ 2)⁻¹ := by
      rw [← h1, ← h2]; nlinarith [sq_nonneg (‖weightVec ε ν a x‖ - ‖weightVec ε ν c (Real.exp (2 * t) * x)‖)]
    calc ‖weightVec ε ν a x‖ * (Real.exp t * ‖weightVec ε ν c (Real.exp (2 * t) * x)‖)
        = Real.exp t * (‖weightVec ε ν a x‖ * ‖weightVec ε ν c (Real.exp (2 * t) * x)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hab (Real.exp_pos t).le
  · refine Integrable.const_mul (integrable_inv_one_add_sq.add ?_) _
    exact (integrable_inv_one_add_sq.comp_mul_left' hl.ne').congr (Eventually.of_forall fun x => by simp)
  · simp only [diagPhase, weightVec, weightExp]
    fun_prop

/-- **The principal coefficient field** `M_{ac}(g, ρ) = ⟨ê_a, π_{-2ρ}(g) ê_c⟩` of parity `ε`. -/
def princCoef (ε : ℤ) (g : SL2R) (ρ : ℝ) (a c : ℤ) : ℂ :=
  ⟪hatVec ε (-(2 * ρ)) a, principalSeries ε (-(2 * ρ)) g (hatVec ε (-(2 * ρ)) c)⟫_ℂ

lemma princCoef_eq_hb (ε : ℤ) (g : SL2R) (ρ : ℝ) (a c : ℤ) :
    princCoef ε g ρ a c = ⟪hatBasis ε (-(2 * ρ)) a, principalSeries ε (-(2 * ρ)) g (hatBasis ε (-(2 * ρ)) c)⟫_ℂ := by
  rw [hatBasis_apply, hatBasis_apply]; rfl

lemma measurable_princCoef (ε : ℤ) (g : SL2R) (a c : ℤ) : Measurable fun ρ => princCoef ε g ρ a c := by
  obtain ⟨α, ξ, θ, rfl⟩ := exists_rot_aR_rot g
  have e : (fun ρ => princCoef ε (rot α * aR ξ * rot θ) ρ a c) = fun ρ =>
      (((Real.sqrt π)⁻¹ : ℝ) : ℂ) * (((Real.sqrt π)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (-(((2 * a + ε : ℤ) : ℂ) * (α : ℂ) * I + ((2 * c + ε : ℤ) : ℂ) * (θ : ℂ) * I)) *
          mcoefO ε (-(2 * ρ)) a c ξ) := by
    funext ρ
    simp only [princCoef, hatVec, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_weightL2_kak]
    ring
  rw [e]
  exact (continuous_const.mul (continuous_const.mul
    ((continuous_mcoefO_param ε a c ξ).comp (continuous_const.mul continuous_id).neg))).measurable

lemma norm_principalSeries_apply (ε : ℤ) (ν : ℝ) (g : SL2R) (x : L2R) : ‖principalSeries ε ν g x‖ = ‖x‖ := by
  rw [principalSeries_apply, (piIso ε ν g).norm_map]

/-- **The principal coefficient field is a measurable unitary field.** -/
theorem isUnitaryField_princCoef (ε : ℤ) (g : SL2R) : IsUnitaryField (princCoef ε g) where
  meas a c := measurable_princCoef ε g a c
  summ ρ v hv a := by
    simp only [princCoef_eq_hb]
    exact (hbMatrix_hasSum _ _ (l2OfSummable hv) a).summable
  summ_out ρ v hv := by
    simp only [princCoef_eq_hb]
    exact (tsum_norm_sq_hbMatrix _ _ (norm_principalSeries_apply ε _ g) hv).1
  isom ρ v hv := by
    simp only [princCoef_eq_hb]
    exact (tsum_norm_sq_hbMatrix _ _ (norm_principalSeries_apply ε _ g) hv).2

/-- **The product law of the principal fields**: `M(g) M(h) = M(gh)` on `ℓ²(ℤ)`. -/
theorem princCoef_mul (ε : ℤ) (g h : SL2R) (ρ : ℝ) (v : ℤ → ℂ) (hv : Summable fun c => ‖v c‖ ^ 2) (a : ℤ) :
    ∑' c, princCoef ε g ρ a c * ∑' d, princCoef ε h ρ c d * v d = ∑' d, princCoef ε (g * h) ρ a d * v d := by
  simp only [princCoef_eq_hb, map_mul, mul_apply_eq_comp]
  exact hbMatrix_comp _ _ _ hv a

lemma princCoef_one (ε : ℤ) (ρ : ℝ) (a c : ℤ) : princCoef ε 1 ρ a c = if a = c then 1 else 0 := by
  rw [princCoef, map_one, one_apply_eq_self]
  exact (orthonormal_iff_ite.1 (orthonormal_hatVec ε _)) a c

/-! ### The principal parts of the two actions -/

/-- The left action of `g` on one parity of the principal part. -/
def princOp (ε : ℤ) (g : SL2R) : PFam →ₗᵢ[ℂ] PFam := fieldOp (isUnitaryField_princCoef ε g)

lemma princOp_mul (ε : ℤ) (g h : SL2R) (C : PFam) : princOp ε (g * h) C = princOp ε g (princOp ε h C) :=
  (fieldOp_comp (isUnitaryField_princCoef ε g) (isUnitaryField_princCoef ε h) (isUnitaryField_princCoef ε (g * h))
    (fun ρ v hv a => princCoef_mul ε g h ρ v hv a) C).symm

lemma princOp_one (ε : ℤ) (C : PFam) : princOp ε 1 C = C :=
  fieldOp_eq_self _ (princCoef_one ε) C

/-- A linear isometry with a two-sided inverse among linear isometries is a linear isometric equivalence. -/
def isoOfInv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (f f' : F →ₗᵢ[ℂ] F)
    (h₁ : ∀ x, f (f' x) = x) (h₂ : ∀ x, f' (f x) = x) : F ≃ₗᵢ[ℂ] F where
  toLinearEquiv := LinearEquiv.ofLinearMap f.toLinearMap f'.toLinearMap (LinearMap.ext h₁) (LinearMap.ext h₂)
  norm_map' := f.norm_map

/-- **The left action on one parity of the principal part**, a linear isometric equivalence. -/
def princEquiv (ε : ℤ) (g : SL2R) : PFam ≃ₗᵢ[ℂ] PFam :=
  isoOfInv (princOp ε g) (princOp ε g⁻¹)
    (fun C => by rw [← princOp_mul, mul_inv_cancel, princOp_one])
    (fun C => by rw [← princOp_mul, inv_mul_cancel, princOp_one])

lemma princEquiv_apply (ε : ℤ) (g : SL2R) (C : PFam) : princEquiv ε g C = princOp ε g C := rfl

/-- The conjugate field `conj M(g)`, the transpose of `M(g⁻¹)`. -/
def princCoefR (ε : ℤ) (g : SL2R) (ρ : ℝ) (b c : ℤ) : ℂ := (starRingEnd ℂ) (princCoef ε g ρ b c)

lemma princCoefR_eq (ε : ℤ) (g : SL2R) (ρ : ℝ) (b c : ℤ) : princCoefR ε g ρ b c = princCoef ε g⁻¹ ρ c b := by
  have h := (piIso ε (-(2 * ρ)) g).inner_map_map (hatVec ε (-(2 * ρ)) c)
    (principalSeries ε (-(2 * ρ)) g⁻¹ (hatVec ε (-(2 * ρ)) b))
  rw [← principalSeries_apply, ← principalSeries_apply, ← mul_apply_eq_comp, ← map_mul,
    mul_inv_cancel, map_one, one_apply_eq_self] at h
  rw [princCoefR, princCoef, princCoef, ← h, inner_conj_symm]

lemma conj_sq_summable {v : ℤ → ℂ} (hv : Summable fun c => ‖v c‖ ^ 2) :
    Summable fun c => ‖(starRingEnd ℂ) (v c)‖ ^ 2 := by simpa using hv

lemma tsum_princCoefR (ε : ℤ) (g : SL2R) (ρ : ℝ) (v : ℤ → ℂ) (b : ℤ) :
    ∑' c, princCoefR ε g ρ b c * v c = (starRingEnd ℂ) (∑' c, princCoef ε g ρ b c * (starRingEnd ℂ) (v c)) := by
  rw [Complex.conj_tsum]
  exact tsum_congr fun c => by simp [princCoefR]

/-- **The conjugate field is a measurable unitary field.** -/
theorem isUnitaryField_princCoefR (ε : ℤ) (g : SL2R) : IsUnitaryField (princCoefR ε g) where
  meas a c := Complex.continuous_conj.measurable.comp (measurable_princCoef ε g a c)
  summ ρ v hv a := by
    have h := (isUnitaryField_princCoef ε g).summ ρ _ (conj_sq_summable hv) a
    refine (Complex.summable_conj.2 h).congr fun c => ?_
    simp [princCoefR]
  summ_out ρ v hv := by
    simp only [tsum_princCoefR, Complex.norm_conj]
    exact (isUnitaryField_princCoef ε g).summ_out ρ _ (conj_sq_summable hv)
  isom ρ v hv := by
    simp only [tsum_princCoefR, Complex.norm_conj]
    rw [(isUnitaryField_princCoef ε g).isom ρ _ (conj_sq_summable hv)]
    simp

lemma princCoefR_mul (ε : ℤ) (g h : SL2R) (ρ : ℝ) (v : ℤ → ℂ) (hv : Summable fun c => ‖v c‖ ^ 2) (a : ℤ) :
    ∑' c, princCoefR ε g ρ a c * ∑' d, princCoefR ε h ρ c d * v d = ∑' d, princCoefR ε (g * h) ρ a d * v d := by
  have key := congrArg (starRingEnd ℂ) (princCoef_mul ε g h ρ _ (conj_sq_summable hv) a)
  rw [Complex.conj_tsum, Complex.conj_tsum] at key
  simp only [map_mul, Complex.conj_tsum, Complex.conj_conj] at key
  simpa [princCoefR] using key

lemma princCoefR_one (ε : ℤ) (ρ : ℝ) (a c : ℤ) : princCoefR ε 1 ρ a c = if a = c then 1 else 0 := by
  rw [princCoefR, princCoef_one]
  split_ifs <;> simp

/-- The exchange of the two indices of a family. -/
def swapPFam : PFam ≃ₗᵢ[ℂ] PFam where
  toFun C := ⟨fun p => C p.swap, memℓp_PFam_of_summable
    ((summable_norm_sq_PFam C).comp_injective Prod.swap_injective)⟩
  invFun C := ⟨fun p => C p.swap, memℓp_PFam_of_summable
    ((summable_norm_sq_PFam C).comp_injective Prod.swap_injective)⟩
  map_add' C D := rfl
  map_smul' z C := rfl
  left_inv C := by ext1; funext p; rfl
  right_inv C := by ext1; funext p; rfl
  norm_map' C := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_PFam, norm_sq_PFam]
    exact (Equiv.prodComm ℤ ℤ).tsum_eq (fun p => ‖C p‖ ^ 2)

lemma swapPFam_apply (C : PFam) (p : ℤ × ℤ) : swapPFam C p = C p.swap := rfl

/-- The action of the conjugate field on the first index. -/
def princOpR (ε : ℤ) (g : SL2R) : PFam →ₗᵢ[ℂ] PFam := fieldOp (isUnitaryField_princCoefR ε g)

lemma princOpR_mul (ε : ℤ) (g h : SL2R) (C : PFam) : princOpR ε (g * h) C = princOpR ε g (princOpR ε h C) :=
  (fieldOp_comp (isUnitaryField_princCoefR ε g) (isUnitaryField_princCoefR ε h)
    (isUnitaryField_princCoefR ε (g * h)) (fun ρ v hv a => princCoefR_mul ε g h ρ v hv a) C).symm

lemma princOpR_one (ε : ℤ) (C : PFam) : princOpR ε 1 C = C :=
  fieldOp_eq_self _ (princCoefR_one ε) C

/-- **The right action on one parity of the principal part**: `C ↦ C M(g⁻¹)`, a linear isometric equivalence. -/
def princREquiv (ε : ℤ) (g : SL2R) : PFam ≃ₗᵢ[ℂ] PFam :=
  swapPFam.trans ((isoOfInv (princOpR ε g) (princOpR ε g⁻¹)
    (fun C => by rw [← princOpR_mul, mul_inv_cancel, princOpR_one])
    (fun C => by rw [← princOpR_mul, inv_mul_cancel, princOpR_one])).trans swapPFam)

lemma princREquiv_apply (ε : ℤ) (g : SL2R) (C : PFam) :
    princREquiv ε g C = swapPFam (princOpR ε g (swapPFam C)) := rfl

lemma princREquiv_mul (ε : ℤ) (g h : SL2R) (C : PFam) :
    princREquiv ε (g * h) C = princREquiv ε g (princREquiv ε h C) := by
  simp only [princREquiv_apply, princOpR_mul]
  congr 2

lemma princREquiv_one (ε : ℤ) (C : PFam) : princREquiv ε 1 C = C := by
  rw [princREquiv_apply, princOpR_one]
  ext1; funext p; rfl

/-- The formula of the right action, almost everywhere: `Σ_c C_{(a,c)}(ρ) M_{cb}(g⁻¹, ρ)`. -/
theorem princREquiv_apply_ae (ε : ℤ) (g : SL2R) (C : PFam) (p : ℤ × ℤ) :
    ((princREquiv ε g C) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun ρ =>
      ∑' c, (C (p.1, c) : ℝ → ℂ) ρ * princCoef ε g⁻¹ ρ c p.2 := by
  rw [princREquiv_apply, swapPFam_apply]
  filter_upwards [fieldOp_apply_ae (isUnitaryField_princCoefR ε g) (swapPFam C) p.swap] with ρ hρ
  rw [princOpR, hρ]
  exact tsum_congr fun c => by rw [swapPFam_apply, princCoefR_eq]; simp [mul_comm]

end Lightlike.Lorentz.SL2ROddPlancherel
