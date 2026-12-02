import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelNormalized
import Lightlike.Lorentz.SL2RPlancherel.DiscreteSchurAll
import Lightlike.Lorentz.SL2RIrreducible.PrincipalComplete

/-!
# Equivariance of the Plancherel transform of `SL(2,ℝ)`: the operator `π(F)` and the regular representation

**Measures.** `L²(SL(2,ℝ))` is `Lp ℂ 2 haarR`, the space of the transforms `tieOutEven`, `tieOutOdd` and of the formula
`plancherel_tie`; the integrals `π(F) = ∫ F(g) π(g) dμ(g)` use the normalised Haar measure `μ = haarN = haarR / (4π²)` of
`plancherel_normalized` (`normK = 1/(4π²)`).  Both are left invariant, so the statements below hold for either; the
constant `1/(4π²)` is the one of `plancherel_normalized`, and no other normalisation enters.

**The regular representation** `(λ(h)F)(g) = F(h⁻¹ g)` on `L²(SL(2,ℝ))` is `regRep h`, a unitary operator with
`regRep (h₁ h₂) = regRep h₁ ∘ regRep h₂` (`regRep_mul`, `regRep_one`).  It is the same formula as
`Lightlike.HarmonicAnalysis.leftTr`, which is stated for compact groups only, hence a separate definition here.

**The operator `π(F)`** of a continuous unitary representation `π` of `SL(2,ℝ)` on a Hilbert space and of `F ∈ L¹(μ)` is
the literal Bochner integral `π(F) v = ∫ F(g) π(g) v dμ(g)` (`repInt`; the `SL(2,ℂ)` analogue is `Lorentz.piOp`).

* `repInt_regular`: `π(λ(h)F) = π(h) π(F)` for every `F ∈ L¹(μ)` and every `h`, by left invariance of `μ`.
* `hasSum_coeff_regular`: in a Hilbert basis `(e_c)` of `K`-types, the matrix entries satisfy the Parseval identity
  `∫ F(h⁻¹g) ⟨e_a, π(g) e_b⟩ dμ = ∑_c ⟨e_a, π(h) e_c⟩ ∫ F(g) ⟨e_c, π(g) e_b⟩ dμ`, for every `F ∈ L¹(μ)`.
* the instances: the even principal series in the orthonormal basis `eHat ν` (`hasSum_coeff_regular_even`), the odd one
  in `oHat ν` (`hasSum_coeff_regular_odd`), and `D_n^±` in `kUnit` (`hasSum_coeff_regular_disc`,
  `hasSum_coeff_regular_discMinus`); the bases are `eHatBasis`, `oHatBasis` (orthonormality from `norm_eHat`,
  `inner_kVecL2_of_ne`, completeness from `weightL2_complete`, with `kVecL2 ν k = weightL2 0 ν k`, `kVecL2_eq_weightL2`)
  and `kBasis`.

These are the `L¹` and Parseval steps of the intertwining of the Plancherel transform with the regular representation.
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-! ### The regular representation on `L²(SL(2,ℝ))` -/

lemma measurePreserving_mul_left_haarR (h : SL2R) :
    MeasurePreserving (fun g : SL2R => h * g) haarR haarR :=
  measurePreserving_mul_left haarR h

/-- The left translation `F ↦ F(h⁻¹ ·)` of `L²(SL(2,ℝ), haarR)` as a linear isometry. -/
def regRepₗᵢ (h : SL2R) : Lp ℂ 2 (haarR : Measure SL2R) →ₗᵢ[ℂ] Lp ℂ 2 (haarR : Measure SL2R) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun g : SL2R => h⁻¹ * g) (measurePreserving_mul_left_haarR h⁻¹)

lemma coeFn_regRepₗᵢ (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) :
    (regRepₗᵢ h F : SL2R → ℂ) =ᵐ[haarR] fun g => F (h⁻¹ * g) :=
  Lp.coeFn_compMeasurePreserving _ _

lemma regRepₗᵢ_mul (h₁ h₂ : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) :
    regRepₗᵢ (h₁ * h₂) F = regRepₗᵢ h₁ (regRepₗᵢ h₂ F) := by
  refine Lp.ext ?_
  have h2 := (measurePreserving_mul_left_haarR h₁⁻¹).quasiMeasurePreserving.ae_eq_comp
    (coeFn_regRepₗᵢ h₂ F)
  filter_upwards [coeFn_regRepₗᵢ (h₁ * h₂) F, coeFn_regRepₗᵢ h₁ (regRepₗᵢ h₂ F), h2] with g hg h1g h2g
  rw [hg, h1g]
  simp only [Function.comp] at h2g
  rw [h2g, mul_inv_rev, mul_assoc]

lemma regRepₗᵢ_one (F : Lp ℂ 2 (haarR : Measure SL2R)) : regRepₗᵢ 1 F = F := by
  refine Lp.ext ?_
  filter_upwards [coeFn_regRepₗᵢ 1 F] with g hg
  rw [hg, inv_one, one_mul]

/-- **The left regular representation** `(λ(h)F)(g) = F(h⁻¹ g)` of `SL(2,ℝ)` on `L²(SL(2,ℝ), haarR)`, a unitary
operator (Haar measure is left invariant). -/
def regRep (h : SL2R) : Lp ℂ 2 (haarR : Measure SL2R) ≃ₗᵢ[ℂ] Lp ℂ 2 (haarR : Measure SL2R) :=
  LinearIsometryEquiv.ofSurjective (regRepₗᵢ h) fun F =>
    ⟨regRepₗᵢ h⁻¹ F, by rw [← regRepₗᵢ_mul, mul_inv_cancel, regRepₗᵢ_one]⟩

lemma regRep_apply (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) : regRep h F = regRepₗᵢ h F := rfl

/-- `λ(h)F = F(h⁻¹ ·)` almost everywhere. -/
theorem coeFn_regRep (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) :
    (regRep h F : SL2R → ℂ) =ᵐ[haarR] fun g => F (h⁻¹ * g) :=
  coeFn_regRepₗᵢ h F

/-- `λ` is a representation: `λ(h₁ h₂) = λ(h₁) λ(h₂)`. -/
theorem regRep_mul (h₁ h₂ : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) :
    regRep (h₁ * h₂) F = regRep h₁ (regRep h₂ F) :=
  regRepₗᵢ_mul h₁ h₂ F

/-- `λ(1) = 1`. -/
theorem regRep_one (F : Lp ℂ 2 (haarR : Measure SL2R)) : regRep 1 F = F := regRepₗᵢ_one F

/-- The class of `f(h⁻¹ ·)` is `λ(h)` of the class of `f`. -/
lemma regRep_toLp (h : SL2R) {f : SL2R → ℂ} (hf : MemLp f 2 haarR) :
    regRep h (hf.toLp f) =
      (hf.comp_measurePreserving (measurePreserving_mul_left_haarR h⁻¹)).toLp (fun g => f (h⁻¹ * g)) := by
  refine Lp.ext ?_
  have h2 := (measurePreserving_mul_left_haarR h⁻¹).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp
  filter_upwards [coeFn_regRep h (hf.toLp f), MemLp.coeFn_toLp
    (hf.comp_measurePreserving (measurePreserving_mul_left_haarR h⁻¹)), h2] with g hg h1g h2g
  rw [hg]
  exact h2g.trans h1g.symm

/-! ### The right regular representation on `L²(SL(2,ℝ))` -/

lemma measurePreserving_mul_right_haarR (h : SL2R) :
    MeasurePreserving (fun g : SL2R => g * h) haarR haarR :=
  measurePreserving_mul_right haarR h

/-- The right translation `F ↦ F(· h)` of `L²(SL(2,ℝ), haarR)` as a linear isometry. -/
def regRepRₗᵢ (h : SL2R) : Lp ℂ 2 (haarR : Measure SL2R) →ₗᵢ[ℂ] Lp ℂ 2 (haarR : Measure SL2R) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun g : SL2R => g * h) (measurePreserving_mul_right_haarR h)

lemma coeFn_regRepRₗᵢ (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) :
    (regRepRₗᵢ h F : SL2R → ℂ) =ᵐ[haarR] fun g => F (g * h) :=
  Lp.coeFn_compMeasurePreserving _ _

lemma regRepRₗᵢ_mul (h₁ h₂ : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) :
    regRepRₗᵢ (h₁ * h₂) F = regRepRₗᵢ h₁ (regRepRₗᵢ h₂ F) := by
  refine Lp.ext ?_
  have h2 := (measurePreserving_mul_right_haarR h₁).quasiMeasurePreserving.ae_eq_comp
    (coeFn_regRepRₗᵢ h₂ F)
  filter_upwards [coeFn_regRepRₗᵢ (h₁ * h₂) F, coeFn_regRepRₗᵢ h₁ (regRepRₗᵢ h₂ F), h2] with g hg h1g h2g
  rw [hg, h1g]
  simp only [Function.comp] at h2g
  rw [h2g, mul_assoc]

lemma regRepRₗᵢ_one (F : Lp ℂ 2 (haarR : Measure SL2R)) : regRepRₗᵢ 1 F = F := by
  refine Lp.ext ?_
  filter_upwards [coeFn_regRepRₗᵢ 1 F] with g hg
  rw [hg, mul_one]

/-- **The right regular representation** `(R_h F)(g) = F(g h)` of `SL(2,ℝ)` on `L²(SL(2,ℝ), haarR)`, a unitary operator
(`SL(2,ℝ)` is unimodular: `haarR` is also right invariant). -/
def regRepR (h : SL2R) : Lp ℂ 2 (haarR : Measure SL2R) ≃ₗᵢ[ℂ] Lp ℂ 2 (haarR : Measure SL2R) :=
  LinearIsometryEquiv.ofSurjective (regRepRₗᵢ h) fun F =>
    ⟨regRepRₗᵢ h⁻¹ F, by rw [← regRepRₗᵢ_mul, mul_inv_cancel, regRepRₗᵢ_one]⟩

/-- `R_h F = F(· h)` almost everywhere. -/
theorem coeFn_regRepR (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) :
    (regRepR h F : SL2R → ℂ) =ᵐ[haarR] fun g => F (g * h) :=
  coeFn_regRepRₗᵢ h F

/-- `R` is a representation: `R(h₁ h₂) = R(h₁) R(h₂)`. -/
theorem regRepR_mul (h₁ h₂ : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) :
    regRepR (h₁ * h₂) F = regRepR h₁ (regRepR h₂ F) :=
  regRepRₗᵢ_mul h₁ h₂ F

/-- `R(1) = 1`. -/
theorem regRepR_one (F : Lp ℂ 2 (haarR : Measure SL2R)) : regRepR 1 F = F := regRepRₗᵢ_one F

/-- The class of `f(· h)` is `R(h)` of the class of `f`. -/
lemma regRepR_toLp (h : SL2R) {f : SL2R → ℂ} (hf : MemLp f 2 haarR) :
    regRepR h (hf.toLp f) =
      (hf.comp_measurePreserving (measurePreserving_mul_right_haarR h)).toLp (fun g => f (g * h)) := by
  refine Lp.ext ?_
  have h2 := (measurePreserving_mul_right_haarR h).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp
  filter_upwards [coeFn_regRepR h (hf.toLp f), MemLp.coeFn_toLp
    (hf.comp_measurePreserving (measurePreserving_mul_right_haarR h)), h2] with g hg h1g h2g
  rw [hg]
  exact h2g.trans h1g.symm

/-! ### The operator `π(F)` -/

instance : (haarN : Measure SL2R).IsMulLeftInvariant := by unfold haarN; infer_instance

instance : (haarN : Measure SL2R).IsMulRightInvariant := by unfold haarN; infer_instance

section RepInt

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **The operator `π(F) v = ∫ F(g) π(g) v dμ(g)`** of a representation `π` of `SL(2,ℝ)` and a function `F`, the literal
Bochner integral for the normalised Haar measure `μ = haarN`. -/
def repInt (σ : ContRepresentation ℂ SL2R V) (f : SL2R → ℂ) (v : V) : V :=
  ∫ g, f g • σ g v ∂haarN

variable (σ : ContRepresentation ℂ SL2R V) (hc : ∀ v, Continuous fun g => σ g v)
  (hu : ∀ g v, ‖σ g v‖ = ‖v‖)

include hc hu in
omit [CompleteSpace V] in
/-- For `F ∈ L¹(μ)` and a continuous unitary `π`, `g ↦ F(g) π(g) v` is Bochner integrable. -/
lemma integrable_repInt {f : SL2R → ℂ} (hf : Integrable f haarN) (v : V) :
    Integrable (fun g => f g • σ g v) haarN := by
  refine (hf.norm.mul_const ‖v‖).mono' (hf.aestronglyMeasurable.smul (hc v).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun g => by rw [norm_smul, hu]

include hc hu in
/-- **`π(L_h F) = π(h) π(F)`** for every `F ∈ L¹(μ)` and every `h ∈ SL(2,ℝ)`, `(L_h F)(g) = F(h⁻¹ g)`, with `π(F)` the
literal integral. -/
theorem repInt_regular {f : SL2R → ℂ} (hf : Integrable f haarN) (h : SL2R) (v : V) :
    repInt σ (fun g => f (h⁻¹ * g)) v = σ h (repInt σ f v) := by
  unfold repInt
  rw [← (σ h).integral_comp_comm (integrable_repInt σ hc hu hf v)]
  rw [← integral_mul_left_eq_self (μ := haarN) (fun g => f (h⁻¹ * g) • σ g v) h]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only
  rw [← mul_assoc, inv_mul_cancel, one_mul, map_mul, map_smul]
  rfl

omit [CompleteSpace V] in
/-- **`π(R_h F) = π(F) π(h)⁻¹`** for every function `F` and every `h ∈ SL(2,ℝ)`, `(R_h F)(g) = F(g h)`, with `π(F)` the
literal integral. -/
theorem repInt_regularR (f : SL2R → ℂ) (h : SL2R) (v : V) :
    repInt σ (fun g => f (g * h)) v = repInt σ f (σ h⁻¹ v) := by
  unfold repInt
  rw [← integral_mul_right_eq_self (μ := haarN) (fun g => f g • σ g (σ h⁻¹ v)) h]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only
  have hv : σ h (σ h⁻¹ v) = v := by
    change (σ h * σ h⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [map_mul]
  change f (g * h) • σ g v = f (g * h) • σ g (σ h (σ h⁻¹ v))
  rw [hv]

include hc hu in
omit [CompleteSpace V] in
/-- `π(F)` is linear in `v`. -/
lemma repInt_add {f : SL2R → ℂ} (hf : Integrable f haarN) (v w : V) :
    repInt σ f (v + w) = repInt σ f v + repInt σ f w := by
  unfold repInt
  rw [← integral_add (integrable_repInt σ hc hu hf v) (integrable_repInt σ hc hu hf w)]
  simp only [map_add, smul_add]

omit [CompleteSpace V] in
lemma repInt_smul (f : SL2R → ℂ) (c : ℂ) (v : V) : repInt σ f (c • v) = c • repInt σ f v := by
  unfold repInt
  rw [← integral_smul]
  simp only [map_smul, smul_comm (f _) c]

include hu in
omit [CompleteSpace V] in
lemma norm_repInt_le {f : SL2R → ℂ} (hf : Integrable f haarN) (v : V) :
    ‖repInt σ f v‖ ≤ (∫ g, ‖f g‖ ∂haarN) * ‖v‖ := by
  unfold repInt
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hf.norm.mul_const _) (Eventually.of_forall fun g => ?_)
  rw [norm_smul, hu]

/-- `π(F)` as a continuous linear operator, for `F ∈ L¹(μ)`. -/
def repIntL {f : SL2R → ℂ} (hf : Integrable f haarN) : V →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := repInt σ f
      map_add' := repInt_add σ hc hu hf
      map_smul' := repInt_smul σ f }
    (∫ g, ‖f g‖ ∂haarN) (norm_repInt_le σ hu hf)

omit [CompleteSpace V] in
lemma repIntL_apply {f : SL2R → ℂ} (hf : Integrable f haarN) (v : V) :
    repIntL σ hc hu hf v = repInt σ f v := rfl

include hc hu in
/-- The matrix entries of `π(F)`: `⟨x, π(F) y⟩ = ∫ F(g) ⟨x, π(g) y⟩ dμ`. -/
lemma inner_repInt {f : SL2R → ℂ} (hf : Integrable f haarN) (x y : V) :
    ⟪x, repInt σ f y⟫_ℂ = ∫ g, f g * ⟪x, σ g y⟫_ℂ ∂haarN := by
  unfold repInt
  rw [← integral_inner (integrable_repInt σ hc hu hf y)]
  simp only [inner_smul_right]

include hc hu in
/-- **Parseval in a basis of `K`-types, left translations**: for `F ∈ L¹(μ)`, every `h` and every Hilbert basis
`(e_c)`, `∫ F(h⁻¹g) ⟨e_a, π(g) e_b⟩ dμ = ∑_c ⟨e_a, π(h) e_c⟩ ∫ F(g) ⟨e_c, π(g) e_b⟩ dμ`: the matrix of `π(L_h F)` is the
product of the matrices of `π(h)` and `π(F)`. -/
theorem hasSum_coeff_regular {ι : Type*} (e : HilbertBasis ι ℂ V) {f : SL2R → ℂ} (hf : Integrable f haarN)
    (h : SL2R) (a b : ι) :
    HasSum (fun c => ⟪e a, σ h (e c)⟫_ℂ * ∫ g, f g * ⟪e c, σ g (e b)⟫_ℂ ∂haarN)
      (∫ g, f (h⁻¹ * g) * ⟪e a, σ g (e b)⟫_ℂ ∂haarN) := by
  have hf' : Integrable (fun g => f (h⁻¹ * g)) haarN := hf.comp_mul_left h⁻¹
  rw [← inner_repInt σ hc hu hf', repInt_regular σ hc hu hf]
  have hs := (e.hasSum_repr (repInt σ f (e b))).mapL ((innerSL ℂ (e a)).comp (σ h))
  convert hs using 1
  · funext c
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul,
      HilbertBasis.repr_apply_apply, inner_repInt σ hc hu hf, smul_eq_mul, mul_comm]
  · rfl

include hc hu in
/-- **Parseval in a basis of `K`-types, right translations**: for `F ∈ L¹(μ)`, every `h` and every Hilbert basis
`(e_d)`, `∫ F(g h) ⟨e_a, π(g) e_b⟩ dμ = ∑_d (∫ F(g) ⟨e_a, π(g) e_d⟩ dμ) ⟨e_d, π(h⁻¹) e_b⟩`: the matrix of `π(R_h F)` is
the product of the matrices of `π(F)` and `π(h)⁻¹`. -/
theorem hasSum_coeff_regularR {ι : Type*} (e : HilbertBasis ι ℂ V) {f : SL2R → ℂ} (hf : Integrable f haarN)
    (h : SL2R) (a b : ι) :
    HasSum (fun d => (∫ g, f g * ⟪e a, σ g (e d)⟫_ℂ ∂haarN) * ⟪e d, σ h⁻¹ (e b)⟫_ℂ)
      (∫ g, f (g * h) * ⟪e a, σ g (e b)⟫_ℂ ∂haarN) := by
  have hf' : Integrable (fun g => f (g * h)) haarN := hf.comp_mul_right h
  rw [← inner_repInt σ hc hu hf', repInt_regularR σ f h]
  have hs := (e.hasSum_repr (σ h⁻¹ (e b))).mapL ((innerSL ℂ (e a)).comp (repIntL σ hc hu hf))
  convert hs using 1
  · funext d
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul,
      HilbertBasis.repr_apply_apply, repIntL_apply, inner_repInt σ hc hu hf, smul_eq_mul, mul_comm]
  · rfl

end RepInt

/-! ### The bases of `K`-types -/

lemma kVecP_eq_weightVec (ν : ℝ) (k : ℤ) (x : ℝ) : kVecP ν k x = weightVec 0 ν k x := by
  have h1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hne : ((1 + x ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have hI : (x : ℂ) + I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  have e1 : (((1 + x ^ 2 : ℝ)) : ℂ) ^ ((I * ν - 1) / 2) =
      Complex.exp (weightExp 0 ν * (Real.log (1 + x ^ 2) : ℝ)) := by
    rw [cpow_def_of_ne_zero hne, ← Complex.ofReal_log h1.le, weightExp]
    congr 1
    push_cast
    ring
  have e2 : (((x : ℂ) - I) / ((x : ℂ) + I)) ^ k = ((x : ℂ) - I) ^ (k + 0) * ((x : ℂ) + I) ^ (-k) := by
    rw [div_zpow, add_zero, zpow_neg, div_eq_mul_inv]
  rw [kVecP, weightVec, e1, e2, mul_assoc]

/-- The even `K`-type vectors are the weight vectors at `ε = 0`. -/
theorem kVecL2_eq_weightL2 (ν : ℝ) (k : ℤ) : kVecL2 ν k = weightL2 0 ν k := by
  refine Lp.ext ?_
  filter_upwards [(memLp_kVecP ν k).coeFn_toLp, (memLp_weightVec 0 ν k).coeFn_toLp] with x h1 h2
  rw [kVecL2, h1, weightL2, h2, kVecP_eq_weightVec]

lemma orthonormal_eHat (ν : ℝ) : Orthonormal ℂ (eHat ν) := by
  refine ⟨norm_eHat ν, fun j k hjk => ?_⟩
  simp only [eHat, inner_smul_left, inner_smul_right, inner_kVecL2_of_ne ν hjk, mul_zero]

lemma orthonormal_oHat (ν : ℝ) : Orthonormal ℂ (oHat ν) := by
  refine ⟨norm_oHat ν, fun j k hjk => ?_⟩
  simp only [oHat, inner_smul_left, inner_smul_right, inner_weightL2_of_ne 1 ν hjk, mul_zero]

lemma sqrt_pi_inv_ne_zero : (((Real.sqrt π)⁻¹ : ℝ) : ℂ) ≠ 0 := by
  have : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  exact_mod_cast (inv_pos.2 this).ne'

lemma orthogonal_span_eq_bot_of_complete {v : ℤ → L2R} (hv : ∀ f : L2R, (∀ k, ⟪v k, f⟫_ℂ = 0) → f = 0) :
    (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  refine hv f fun k => ?_
  exact (Submodule.mem_orthogonal' _ _).1 hf _ (Submodule.subset_span ⟨k, rfl⟩) |> fun h => by
    rw [← inner_conj_symm, h, map_zero]

/-- **The orthonormal basis `ê_k = π^{-1/2} e_k` of the even principal series** as a Hilbert basis of `L²(ℝ)`. -/
def eHatBasis (ν : ℝ) : HilbertBasis ℤ ℂ L2R :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_eHat ν) (orthogonal_span_eq_bot_of_complete fun f hf =>
    weightL2_complete (ε := 0) (ν := ν) fun k => by
      have := hf k
      rw [eHat, inner_smul_left, kVecL2_eq_weightL2] at this
      exact (mul_eq_zero.1 this).resolve_left (by simpa using sqrt_pi_inv_ne_zero))

lemma coe_eHatBasis (ν : ℝ) : ⇑(eHatBasis ν) = eHat ν := HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- **The orthonormal basis `ê_k = π^{-1/2} e_k` of the odd principal series** as a Hilbert basis of `L²(ℝ)`. -/
def oHatBasis (ν : ℝ) : HilbertBasis ℤ ℂ L2R :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_oHat ν) (orthogonal_span_eq_bot_of_complete fun f hf =>
    weightL2_complete (ε := 1) (ν := ν) fun k => by
      have := hf k
      rw [oHat, inner_smul_left] at this
      exact (mul_eq_zero.1 this).resolve_left (by simpa using sqrt_pi_inv_ne_zero))

lemma coe_oHatBasis (ν : ℝ) : ⇑(oHatBasis ν) = oHat ν := HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### The instances: principal and discrete series -/

lemma continuous_flipSL : Continuous flipSL := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> fun_prop

lemma continuous_discreteSeriesMinus (n : ℕ) (f : holoSubmodule n) :
    Continuous fun g => discreteSeriesMinus n g f :=
  (continuous_discreteSeries n f).comp continuous_flipSL

lemma discreteSeriesMinus_norm (n : ℕ) (g : SL2R) (f : holoSubmodule n) : ‖discreteSeriesMinus n g f‖ = ‖f‖ :=
  discreteSeries_norm n (flipHom g) f

/-- **The even principal series**: `∫ F(h⁻¹g) ⟨ê_a, π_ν(g) ê_b⟩ dμ = ∑_c ⟨ê_a, π_ν(h) ê_c⟩ ∫ F(g) ⟨ê_c, π_ν(g) ê_b⟩ dμ`
for every `F ∈ L¹(μ)`, `h`, `ν`, `a`, `b`. -/
theorem hasSum_coeff_regular_even (ν : ℝ) {f : SL2R → ℂ} (hf : Integrable f haarN) (h : SL2R) (a b : ℤ) :
    HasSum (fun c => ⟪eHat ν a, principalSeries 0 ν h (eHat ν c)⟫_ℂ *
        ∫ g, f g * ⟪eHat ν c, principalSeries 0 ν g (eHat ν b)⟫_ℂ ∂haarN)
      (∫ g, f (h⁻¹ * g) * ⟪eHat ν a, principalSeries 0 ν g (eHat ν b)⟫_ℂ ∂haarN) := by
  simpa only [coe_eHatBasis] using hasSum_coeff_regular (principalSeries 0 ν) (continuous_principalSeries 0 ν)
    (principalSeries_norm 0 ν) (eHatBasis ν) hf h a b

/-- **The odd principal series**: the same identity in the basis `oHat ν`. -/
theorem hasSum_coeff_regular_odd (ν : ℝ) {f : SL2R → ℂ} (hf : Integrable f haarN) (h : SL2R) (a b : ℤ) :
    HasSum (fun c => ⟪oHat ν a, principalSeries 1 ν h (oHat ν c)⟫_ℂ *
        ∫ g, f g * ⟪oHat ν c, principalSeries 1 ν g (oHat ν b)⟫_ℂ ∂haarN)
      (∫ g, f (h⁻¹ * g) * ⟪oHat ν a, principalSeries 1 ν g (oHat ν b)⟫_ℂ ∂haarN) := by
  simpa only [coe_oHatBasis] using hasSum_coeff_regular (principalSeries 1 ν) (continuous_principalSeries 1 ν)
    (principalSeries_norm 1 ν) (oHatBasis ν) hf h a b

/-- **The holomorphic discrete series `D_n⁺`**: the same identity in the basis `kUnit`. -/
theorem hasSum_coeff_regular_disc {n : ℕ} (hn : 2 ≤ n) {f : SL2R → ℂ} (hf : Integrable f haarN) (h : SL2R)
    (j l : ℕ) :
    HasSum (fun k => ⟪kUnit hn j, discreteSeries n h (kUnit hn k)⟫_ℂ *
        ∫ g, f g * ⟪kUnit hn k, discreteSeries n g (kUnit hn l)⟫_ℂ ∂haarN)
      (∫ g, f (h⁻¹ * g) * ⟪kUnit hn j, discreteSeries n g (kUnit hn l)⟫_ℂ ∂haarN) := by
  simpa only [kBasis_apply] using hasSum_coeff_regular (discreteSeries n) (continuous_discreteSeries n)
    (discreteSeries_norm n) (kBasis hn) hf h j l

/-- **The antiholomorphic discrete series `D_n⁻`**: the same identity in the basis `kUnit`. -/
theorem hasSum_coeff_regular_discMinus {n : ℕ} (hn : 2 ≤ n) {f : SL2R → ℂ} (hf : Integrable f haarN) (h : SL2R)
    (j l : ℕ) :
    HasSum (fun k => ⟪kUnit hn j, discreteSeriesMinus n h (kUnit hn k)⟫_ℂ *
        ∫ g, f g * ⟪kUnit hn k, discreteSeriesMinus n g (kUnit hn l)⟫_ℂ ∂haarN)
      (∫ g, f (h⁻¹ * g) * ⟪kUnit hn j, discreteSeriesMinus n g (kUnit hn l)⟫_ℂ ∂haarN) := by
  simpa only [kBasis_apply] using hasSum_coeff_regular (discreteSeriesMinus n) (continuous_discreteSeriesMinus n)
    (discreteSeriesMinus_norm n) (kBasis hn) hf h j l

end Lightlike.Lorentz.SL2ROddPlancherel
