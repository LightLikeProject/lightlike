import Lightlike.Poincare.ConeContinuity
import Lightlike.Poincare.PauliLubanskiMasslessSq

/-!
# The generators of the massless helicity representation on `L²` of the light cone

Let `φ : ℝ³ → ℂ` be continuously differentiable with compact support, with `tsupport φ` in the part of `ℝ³` where
`|p| + p₃ > 0` (the complement of the closed negative `z`-half-axis, which contains `p = 0`; `ConeTest`), and
`ψ(Q) = φ(q)` the wave function on the light cone, `q` the spatial momentum. This is exactly the set `P₀₀ > 0` of the
chart in which the standard lift `coneLift` is continuous, so the points of the cone over `tsupport φ` form a compact
set inside `{P₀₀ > 0}` (`ConeTest.isCompact_supp`). For a Lorentz generator `M_{ij}` with its one-parameter subgroup
`γ(t) = lorCurve i j t`, the difference quotients `t⁻¹ (U(γ(t)) ψ − ψ)` converge in `L²(ν)`, for every measure `ν`
finite on compacts and invariant under `SL(2,ℂ)`, to the pointwise generator `M_{ij} ψ` of
`hasDerivAt_helicityAct_curve` (`tendsto_diffQuot_cone`).

The proof is by dominated convergence, as for the massive representation (`ChartTest`): the derivative of
`t ↦ (U(γ(t)) ψ)(Q)` at every `t` is the unimodular helicity factor times the generator at `γ(t)⁻¹ Q`
(`hasDerivAt_curveVal`), which is continuous with compact support, so the mean value theorem bounds the difference
quotients uniformly, and they vanish off a compact set. The helicity factor `helMult` is only measurable, never
differentiated: the generator is evaluated at `γ(t)⁻¹ Q`, where the wave function is smooth.

Supporting results for the Pauli–Lubanski operator of the massless representation on `L²`; no catalogue entry.
-/

open MeasureTheory Matrix Lightlike.Lorentz Filter Topology

namespace Lightlike.Poincare

noncomputable section

/-- A test wave function on the light cone: `φ` continuously differentiable with compact support, whose topological
support lies in `|p| + p₃ > 0` (the complement of the closed negative `z`-half-axis, `p = 0` included). -/
structure ConeTest where
  /-- The function of the spatial momentum. -/
  φ : (Fin 3 → ℝ) → ℂ
  /-- `φ` is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 φ
  /-- `φ` has compact support. -/
  hasCompactSupport : HasCompactSupport φ
  /-- The topological support of `φ` lies in `|p| + p₃ > 0`. -/
  good : ∀ v ∈ tsupport φ, 0 < spNorm v + v 2

/-! ## The spinor of a momentum off the negative `z`-axis -/

/-- The spinor `w(p) = (√α, (p₁ + i p₂)/√α)`, `α = |p| + p₃`, with `w wᴴ = P` for the momentum `P` of the cone. -/
def coneSpinor (v : Fin 3 → ℝ) : Fin 2 → ℂ :=
  ![((Real.sqrt (spNorm v + v 2) : ℝ) : ℂ),
    ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) / ((Real.sqrt (spNorm v + v 2) : ℝ) : ℂ)]

/-- On the cone, `P₀₀ = |p| + p₃` for the spatial momentum `p`. -/
lemma alphaC_eq_spNorm (Q : LightCone) : alphaC Q.1 = spNorm (coordV Q.1) + coordV Q.1 2 := by
  rw [← coord0_eq_sqrt_lightCone]
  simp [alphaC, coord0, coordV, Complex.add_re, Complex.sub_re]
  ring

/-- The norm `|p|` of the spatial momentum is continuous. -/
lemma continuous_spNorm : Continuous spNorm := by
  unfold spNorm
  fun_prop

/-- The projection `w ↦ w wᴴ` of `ℂ²` to the cone is continuous away from `w = 0`. -/
lemma continuousOn_coneProj : ContinuousOn coneProj {w : Fin 2 → ℂ | w ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : ({w : Fin 2 → ℂ | w ≠ 0}).domRestrict coneProj =
      fun v : {w : Fin 2 → ℂ | w ≠ 0} => (⟨proj v.1, proj_mem_lightCone v.2⟩ : LightCone) := by
    funext v
    exact coneProj_of_ne v.2
  rw [this]
  exact (continuous_proj.comp continuous_subtype_val).subtype_mk _

/-- The spinor `w(p)` is nonzero where `|p| + p₃ > 0`. -/
lemma coneSpinor_ne_zero {v : Fin 3 → ℝ} (hv : 0 < spNorm v + v 2) : coneSpinor v ≠ 0 := fun h => by
  have h0 := congrFun h 0
  have hs : 0 < Real.sqrt (spNorm v + v 2) := Real.sqrt_pos.2 hv
  simp only [coneSpinor, Matrix.cons_val_zero, Pi.zero_apply, Complex.ofReal_eq_zero] at h0
  exact hs.ne' h0

/-- The spinor `w(p)` is continuous where `|p| + p₃ > 0`. -/
lemma continuousOn_coneSpinor : ContinuousOn coneSpinor {v : Fin 3 → ℝ | 0 < spNorm v + v 2} := by
  have hs : ContinuousOn (fun v : Fin 3 → ℝ => ((Real.sqrt (spNorm v + v 2) : ℝ) : ℂ))
      {v : Fin 3 → ℝ | 0 < spNorm v + v 2} :=
    (Complex.continuous_ofReal.comp (continuous_spNorm.add (continuous_apply 2)).sqrt).continuousOn
  have hne : ∀ v ∈ {v : Fin 3 → ℝ | 0 < spNorm v + v 2}, ((Real.sqrt (spNorm v + v 2) : ℝ) : ℂ) ≠ 0 :=
    fun v hv => Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hv).ne'
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact hs
  · have hn : Continuous fun v : Fin 3 → ℝ => ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) := by fun_prop
    exact hn.continuousOn.div hs hne

/-- **The cone point of `coneSpinor`**: for `P` of the cone with `P₀₀ > 0`, `P = w wᴴ` for `w = coneSpinor (coordV P)`. -/
lemma coneProj_coneSpinor (Q : LightCone) (hQ : 0 < alphaC Q.1) : coneProj (coneSpinor (coordV Q.1)) = Q := by
  have hsα : spNorm (coordV Q.1) + coordV Q.1 2 = alphaC Q.1 := (alphaC_eq_spNorm Q).symm
  have hne : coneSpinor (coordV Q.1) ≠ 0 := coneSpinor_ne_zero (by rw [hsα]; exact hQ)
  rw [coneProj_of_ne hne]
  apply Subtype.ext
  show proj (coneSpinor (coordV Q.1)) = Q.1
  have h10 : ((coordV Q.1 0 : ℝ) : ℂ) + Complex.I * ((coordV Q.1 1 : ℝ) : ℂ) = Q.1 1 0 := by
    apply Complex.ext <;> simp [coordV]
  have hP := Q.2
  have h00 := (diag_real hP.1 0).1
  have h11 := (diag_real hP.1 1).1
  have h01 := cone_offdiag hP
  have had := cone_alpha_delta hP
  have hapos : 0 < Real.sqrt (alphaC Q.1) := Real.sqrt_pos.2 hQ
  have ha : ((Real.sqrt (alphaC Q.1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hapos.ne'
  have haa : ((Real.sqrt (alphaC Q.1) : ℝ) : ℂ) * ((Real.sqrt (alphaC Q.1) : ℝ) : ℂ) = alphaC Q.1 := by
    exact_mod_cast Real.mul_self_sqrt hQ.le
  have hαne : ((alphaC Q.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hconj : starRingEnd ℂ (Q.1 1 0) = Q.1 0 1 := by
    rw [h01, Complex.conj_conj]
  have hδ : ((deltaC Q.1 : ℝ) : ℂ) * (alphaC Q.1 : ℂ) = Q.1 1 0 * Q.1 0 1 := by
    have hns : Complex.normSq (Q.1 1 0) = Complex.normSq (Q.1 0 1) := by rw [h01, Complex.normSq_conj]
    rw [← hconj, Complex.mul_conj]
    exact_mod_cast (mul_comm (deltaC Q.1) (alphaC Q.1)).trans (had.trans hns.symm)
  simp only [coneSpinor, hsα, h10]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [proj, Matrix.vecMulVec_apply]
    rw [haa]
    exact h00.symm
  · simp [proj, Matrix.vecMulVec_apply]
    rw [hconj]
    field_simp
  · simp [proj, Matrix.vecMulVec_apply]
    field_simp
  · simp [proj, Matrix.vecMulVec_apply]
    rw [hconj, h11, ← deltaC_def]
    field_simp
    linear_combination (-1 : ℂ) * hδ + (-(deltaC Q.1 : ℂ)) * haa

/-! ## The test functions -/

/-- The momentum velocity `−(X P + P Xᴴ)` is continuous in `P` on the cone. -/
lemma continuous_moveVel_cone (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous fun P : LightCone => moveVel P.1 X := by
  unfold moveVel
  have hP : Continuous fun P : LightCone => (P.1 : Matrix (Fin 2) (Fin 2) ℂ) := continuous_subtype_val
  exact ((continuous_const.matrix_mul hP).add (hP.matrix_mul continuous_const)).neg

/-- The helicity coefficient `Im X₀₀ + Im(X₀₁ P₁₀)/P₀₀` is continuous in `P` where `P₀₀ > 0`. -/
lemma continuousAt_helCoef {Q : LightCone} (hQ : 0 < alphaC Q.1) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ContinuousAt (fun P : LightCone => helCoef P.1 X) Q := by
  have h10 : Continuous fun P : LightCone => (P.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 :=
    (continuous_subtype_val : Continuous fun P : LightCone => (P.1 : Matrix (Fin 2) (Fin 2) ℂ)).matrix_elem 1 0
  have h00 : Continuous fun P : LightCone => ((P.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re :=
    Complex.continuous_re.comp
      ((continuous_subtype_val : Continuous fun P : LightCone => (P.1 : Matrix (Fin 2) (Fin 2) ℂ)).matrix_elem 0 0)
  unfold helCoef
  exact continuousAt_const.add
    ((Complex.continuous_im.comp (continuous_const.mul h10)).continuousAt.div h00.continuousAt hQ.ne')

/-- The action of a continuous curve in `SL(2,ℂ)` on a continuous curve in the cone is continuous. -/
lemma continuous_curve_smul {X : Type*} [TopologicalSpace X] {γ : X → SL2C} {f : X → LightCone}
    (hγ : Continuous γ) (hf : Continuous f) : Continuous fun x => γ x • f x := by
  apply continuous_induced_rng.2
  change Continuous fun x => actP (γ x) (f x).1
  unfold actP
  have h1 : Continuous fun x => ((γ x : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) := continuous_subtype_val.comp hγ
  have h2 : Continuous fun x => ((f x).1 : Matrix (Fin 2) (Fin 2) ℂ) := continuous_subtype_val.comp hf
  exact (h1.matrix_mul h2).matrix_mul h1.matrix_conjTranspose

/-- `t ↦ γ(t)⁻¹ Q` is continuous for the one-parameter subgroup `γ` of a Lorentz generator. -/
lemma continuous_lorCurve_smul_inv (Q : LightCone) (i j : Fin 4) :
    Continuous fun t : ℝ => (lorCurve i j t)⁻¹ • Q :=
  continuous_curve_smul (continuous_lorCurve i j).inv continuous_const

namespace ConeTest

variable (F : ConeTest)

/-- The wave function on the light cone. -/
def ψ : LightCone → ℂ := fun Q => F.φ (coordV Q.1)

/-- The function `φ` of a test function is differentiable. -/
lemma differentiable : Differentiable ℝ F.φ := F.contDiff.differentiable (by norm_num)

/-- The wave function of a test function is continuous. -/
lemma continuous_ψ : Continuous F.ψ :=
  F.contDiff.continuous.comp (continuous_coordV.comp continuous_subtype_val)

/-- The points of the cone over the support of `φ`. -/
def supp : Set LightCone := {Q | coordV Q.1 ∈ tsupport F.φ}

/-- The points of the cone over the support of `φ` form a closed set. -/
lemma isClosed_supp : IsClosed F.supp :=
  (isClosed_tsupport _).preimage (continuous_coordV.comp continuous_subtype_val)

/-- The wave function vanishes off the support. -/
lemma ψ_eq_zero {Q : LightCone} (hQ : Q ∉ F.supp) : F.ψ Q = 0 :=
  image_eq_zero_of_notMem_tsupport (f := F.φ) (x := coordV Q.1) hQ

/-- The derivative of `φ` vanishes off the support. -/
lemma fderiv_eq_zero {Q : LightCone} (hQ : Q ∉ F.supp) : fderiv ℝ F.φ (coordV Q.1) = 0 := by
  by_contra h
  exact hQ (support_fderiv_subset ℝ h)

/-- On the support the chart `P₀₀ > 0` of the standard lift holds. -/
lemma alphaC_pos_of_mem {Q : LightCone} (hQ : Q ∈ F.supp) : 0 < alphaC Q.1 := by
  rw [alphaC_eq_spNorm]
  exact F.good _ hQ

/-- **The points of the cone over the support of `φ` form a compact set.** -/
lemma isCompact_supp : IsCompact F.supp := by
  have hK : IsCompact (tsupport F.φ) := F.hasCompactSupport
  have hcont : ContinuousOn (fun v => coneProj (coneSpinor v)) (tsupport F.φ) :=
    continuousOn_coneProj.comp (continuousOn_coneSpinor.mono F.good) (fun v hv => coneSpinor_ne_zero (F.good v hv))
  refine (hK.image_of_continuousOn hcont).of_isClosed_subset F.isClosed_supp ?_
  intro Q hQ
  exact ⟨coordV Q.1, hQ, coneProj_coneSpinor Q (F.alphaC_pos_of_mem hQ)⟩

/-- The wave function has compact support. -/
lemma hasCompactSupport_ψ : HasCompactSupport F.ψ :=
  HasCompactSupport.intro F.isCompact_supp fun _ hP => F.ψ_eq_zero hP

/-- The generator `X` applied to `ψ`, as a function on the cone: the pointwise value of
`hasDerivAt_helicityAct_curve`. -/
def genFun (n : ℤ) (X : Matrix (Fin 2) (Fin 2) ℂ) : LightCone → ℂ :=
  fun Q => genValM n Q F.ψ (fderiv ℝ F.φ (coordV Q.1)) X

/-- The generator of a test function vanishes off the support. -/
lemma genFun_eq_zero (n : ℤ) (X : Matrix (Fin 2) (Fin 2) ℂ) {Q : LightCone} (hQ : Q ∉ F.supp) :
    F.genFun n X Q = 0 := by
  simp [genFun, genValM, F.ψ_eq_zero hQ, F.fderiv_eq_zero hQ]

/-- **The generator of a test function is continuous on the whole cone**: the helicity coefficient is continuous
where `P₀₀ > 0`, which contains the support, and `ψ` vanishes off the support. -/
lemma continuous_genFun (n : ℤ) (X : Matrix (Fin 2) (Fin 2) ℂ) : Continuous (F.genFun n X) := by
  have hB : Continuous fun Q : LightCone => fderiv ℝ F.φ (coordV Q.1) (coordV (moveVel Q.1 X)) :=
    ((F.contDiff.continuous_fderiv (by norm_num)).comp (continuous_coordV.comp continuous_subtype_val)).clm_apply
      (continuous_coordV.comp (continuous_moveVel_cone X))
  have hA : Continuous fun Q : LightCone => Complex.I * ((n : ℂ) * (helCoef Q.1 X : ℂ)) * F.ψ Q := by
    refine continuous_iff_continuousAt.2 fun Q => ?_
    by_cases hQ : Q ∈ F.supp
    · have h := continuousAt_helCoef (F.alphaC_pos_of_mem hQ) X
      exact (continuousAt_const.mul (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp h))).mul F.continuous_ψ.continuousAt
    · have hev : ∀ᶠ P in 𝓝 Q, P ∉ F.supp := F.isClosed_supp.isOpen_compl.mem_nhds hQ
      refine (continuousAt_const (y := (0 : ℂ))).congr (hev.mono fun P hP => ?_)
      simp [F.ψ_eq_zero hP]
  exact hA.add hB

/-- The generator of a test function has compact support. -/
lemma hasCompactSupport_genFun (n : ℤ) (X : Matrix (Fin 2) (Fin 2) ℂ) : HasCompactSupport (F.genFun n X) :=
  HasCompactSupport.intro F.isCompact_supp fun _ hP => F.genFun_eq_zero n X hP

/-- The generator of a test function is bounded. -/
lemma exists_bound (n : ℤ) (X : Matrix (Fin 2) (Fin 2) ℂ) : ∃ C, ∀ Q : LightCone, ‖F.genFun n X Q‖ ≤ C :=
  (F.continuous_genFun n X).bounded_above_of_compact_support (F.hasCompactSupport_genFun n X)

/-! ## The curves -/


/-- The induced action along the curve. -/
def curveVal (n : ℤ) (i j : Fin 4) (t : ℝ) : LightCone → ℂ := helicityAct n (lorCurve i j t) F.ψ

/-- At `t = 0` the curve is the wave function. -/
lemma curveVal_zero (n : ℤ) (i j : Fin 4) : F.curveVal n i j 0 = F.ψ := by
  simp [curveVal, lorCurve_zero, helicityAct_one]

/-- `(U(γ(t)) ψ)(Q) = χ(γ(t), Q) ψ(γ(t)⁻¹ Q)` with the unimodular helicity factor `χ`. -/
lemma curveVal_apply (n : ℤ) (i j : Fin 4) (t : ℝ) (Q : LightCone) :
    F.curveVal n i j t Q = helMult n (lorCurve i j t) Q * F.ψ ((lorCurve i j t)⁻¹ • Q) :=
  helicityAct_eq _ _ _ _

/-- The compact set outside of which `U(γ(t)) ψ` vanishes for `|t| ≤ 1`. -/
def bigSupp (i j : Fin 4) : Set LightCone :=
  (fun q : ℝ × LightCone => lorCurve i j q.1 • q.2) '' (Set.Icc (-1) 1 ×ˢ F.supp)

/-- The set swept out by the support under `γ(t)`, `|t| ≤ 1`, is compact. -/
lemma isCompact_bigSupp (i j : Fin 4) : IsCompact (F.bigSupp i j) :=
  (isCompact_Icc.prod F.isCompact_supp).image
    (continuous_curve_smul ((continuous_lorCurve i j).comp continuous_fst) continuous_snd)

/-- The support lies in the set swept out by it under `γ(t)`, `|t| ≤ 1`. -/
lemma supp_subset_bigSupp (i j : Fin 4) : F.supp ⊆ F.bigSupp i j := fun P hP =>
  ⟨(0, P), ⟨⟨by norm_num, by norm_num⟩, hP⟩, by simp [lorCurve_zero]⟩

/-- Off the swept set, `U(γ(t)) ψ` vanishes for `|t| ≤ 1`. -/
lemma curveVal_eq_zero (n : ℤ) (i j : Fin 4) {t : ℝ} (ht : |t| ≤ 1) {Q : LightCone}
    (hQ : Q ∉ F.bigSupp i j) : F.curveVal n i j t Q = 0 := by
  have hnot : (lorCurve i j t)⁻¹ • Q ∉ F.supp := fun h => hQ
    ⟨(t, (lorCurve i j t)⁻¹ • Q), ⟨⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩, h⟩,
      smul_inv_smul _ _⟩
  rw [curveVal_apply, F.ψ_eq_zero hnot, mul_zero]

/-- **The derivative along the curve at time `0`**: at every point of the cone, with no condition on `P₀₀`. -/
lemma hasDerivAt_curveStep (n : ℤ) (i j : Fin 4) (Q : LightCone) :
    HasDerivAt (fun h : ℝ => helicityAct n (lorCurve i j h) F.ψ Q) (F.genFun n (lorGen i j) Q) 0 := by
  by_cases hQ : Q ∈ F.supp
  · exact hasDerivAt_helicityAct_curve n (isCurveAt_lorCurve i j) Q (F.alphaC_pos_of_mem hQ)
      (fun _ => rfl) (F.differentiable _).hasFDerivAt
  · have h0 : (lorCurve i j 0)⁻¹ • Q = Q := by simp [lorCurve_zero]
    have hmem : F.suppᶜ ∈ 𝓝 ((lorCurve i j 0)⁻¹ • Q) := by
      rw [h0]; exact F.isClosed_supp.isOpen_compl.mem_nhds hQ
    have hev : ∀ᶠ h in 𝓝 (0 : ℝ), (lorCurve i j h)⁻¹ • Q ∉ F.supp :=
      (continuous_lorCurve_smul_inv Q i j).continuousAt.eventually_mem hmem
    rw [F.genFun_eq_zero n _ hQ]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with h hh
    rw [helicityAct_eq, F.ψ_eq_zero hh, mul_zero]

/-- **The derivative along the curve at every time** `s`: `χ(γ(s), Q) (M ψ)(γ(s)⁻¹ Q)`. -/
lemma hasDerivAt_curveVal (n : ℤ) (i j : Fin 4) (Q : LightCone) (s : ℝ) :
    HasDerivAt (fun t => F.curveVal n i j t Q)
      (helMult n (lorCurve i j s) Q * F.genFun n (lorGen i j) ((lorCurve i j s)⁻¹ • Q)) s := by
  set Q' := (lorCurve i j s)⁻¹ • Q
  have e : (fun t => F.curveVal n i j t Q) =
      fun t => helMult n (lorCurve i j s) Q * helicityAct n (lorCurve i j (t - s)) F.ψ Q' := by
    funext t
    have ht : lorCurve i j t = lorCurve i j s * lorCurve i j (t - s) := by
      rw [← lorCurve_add]; congr 1; ring
    simp only [curveVal]
    rw [ht, helicityAct_mul, helicityAct_eq]
  rw [e]
  have h0 := F.hasDerivAt_curveStep n i j Q'
  have h0' : HasDerivAt (fun t => helicityAct n (lorCurve i j t) F.ψ Q') (F.genFun n (lorGen i j) Q') (s - s) := by
    rw [sub_self]; exact h0
  exact (h0'.comp_sub_const s s).const_mul _

/-- **The mean value bound**: `|U(γ(t)) ψ(Q) − ψ(Q)| ≤ C |t|`. -/
lemma norm_curveVal_sub_le (n : ℤ) (i j : Fin 4) {C : ℝ} (hC : ∀ P : LightCone, ‖F.genFun n (lorGen i j) P‖ ≤ C)
    (t : ℝ) (Q : LightCone) : ‖F.curveVal n i j t Q - F.curveVal n i j 0 Q‖ ≤ C * ‖t - 0‖ := by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => F.curveVal n i j t Q)
    (f' := fun s => helMult n (lorCurve i j s) Q * F.genFun n (lorGen i j) ((lorCurve i j s)⁻¹ • Q))
    (fun s _ => (F.hasDerivAt_curveVal n i j Q s).hasDerivWithinAt) (fun s _ => ?_) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  rw [norm_mul, norm_helMult, one_mul]
  exact hC _

/-- **The difference quotients at a point converge to the generator.** -/
lemma tendsto_slope_curveVal (n : ℤ) (i j : Fin 4) (Q : LightCone) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * (F.curveVal n i j t Q - F.ψ Q)) (𝓝[≠] 0)
      (𝓝 (F.genFun n (lorGen i j) Q)) := by
  have hs := hasDerivAt_iff_tendsto_slope.1 (F.hasDerivAt_curveStep n i j Q)
  refine hs.congr' (Filter.Eventually.of_forall fun t => ?_)
  simp only [slope_def_module, sub_zero]
  have h0 : helicityAct n (lorCurve i j 0) F.ψ Q = F.ψ Q := by
    rw [lorCurve_zero, helicityAct_one]
  rw [h0, ← Complex.ofReal_inv, Complex.real_smul]
  rfl

/-! ## Convergence in `L²` -/

variable {ν : Measure LightCone}

/-- The wave function as an element of `L²(ν)`. -/
def toL2 (ν : Measure LightCone) [IsFiniteMeasureOnCompacts ν] : Lp ℂ 2 ν :=
  (F.continuous_ψ.memLp_of_hasCompactSupport F.hasCompactSupport_ψ).toLp _

/-- The generator applied to the wave function, as an element of `L²(ν)`. -/
def genL2 (n : ℤ) (ν : Measure LightCone) [IsFiniteMeasureOnCompacts ν] (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Lp ℂ 2 ν :=
  ((F.continuous_genFun n X).memLp_of_hasCompactSupport (F.hasCompactSupport_genFun n X)).toLp _

/-- The `L²` class of a test function has the wave function as representative. -/
lemma coeFn_toL2 [IsFiniteMeasureOnCompacts ν] : ⇑(F.toL2 ν) =ᵐ[ν] F.ψ :=
  (F.continuous_ψ.memLp_of_hasCompactSupport F.hasCompactSupport_ψ).coeFn_toLp

/-- The `L²` class of the generator of a test function has the generator as representative. -/
lemma coeFn_genL2 (n : ℤ) [IsFiniteMeasureOnCompacts ν] (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ⇑(F.genL2 n ν X) =ᵐ[ν] F.genFun n X :=
  ((F.continuous_genFun n X).memLp_of_hasCompactSupport (F.hasCompactSupport_genFun n X)).coeFn_toLp

/-- **The difference quotients converge in `L²`** to the generator, for every invariant measure finite on compacts. -/
theorem tendsto_diffQuot_cone (n : ℤ) [IsFiniteMeasureOnCompacts ν]
    (hν : ∀ A : SL2C, MeasurePreserving (fun Q : LightCone => A • Q) ν ν) (i j : Fin 4) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (helL2 n hν (lorCurve i j t) (F.toL2 ν) - F.toL2 ν))
      (𝓝[≠] 0) (𝓝 (F.genL2 n ν (lorGen i j))) := by
  obtain ⟨C, hC⟩ := F.exists_bound n (lorGen i j)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC coneBase)
  set K := F.bigSupp i j
  have hK := F.isCompact_bigSupp i j
  -- the explicit difference
  set Ft : ℝ → LightCone → ℂ := fun t Q =>
    (t : ℂ)⁻¹ * (F.curveVal n i j t Q - F.ψ Q) - F.genFun n (lorGen i j) Q
  -- the representatives
  have hrep : ∀ t : ℝ, (⇑((t : ℂ)⁻¹ • (helL2 n hν (lorCurve i j t) (F.toL2 ν) - F.toL2 ν)) -
      ⇑(F.genL2 n ν (lorGen i j))) =ᵐ[ν] Ft t := by
    intro t
    have h1 := coeFn_helL2 n hν (lorCurve i j t) (F.toL2 ν)
    have h2 := F.coeFn_toL2 (ν := ν)
    have h3 := (hν (lorCurve i j t)⁻¹).quasiMeasurePreserving.ae_eq_comp h2
    have h4 := F.coeFn_genL2 n (ν := ν) (lorGen i j)
    filter_upwards [Lp.coeFn_smul (t : ℂ)⁻¹ (helL2 n hν (lorCurve i j t) (F.toL2 ν) - F.toL2 ν),
      Lp.coeFn_sub (helL2 n hν (lorCurve i j t) (F.toL2 ν)) (F.toL2 ν), h1, h2, h3, h4]
      with Q e2 e3 e4 e5 e6 e7
    simp only [Function.comp_apply] at e6
    rw [Pi.sub_apply, e2, Pi.smul_apply, e3, Pi.sub_apply, e4, e5, e6, e7]
    simp only [Ft, curveVal_apply, smul_eq_mul]
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hcongr : ∀ t : ℝ, eLpNorm (⇑((t : ℂ)⁻¹ • (helL2 n hν (lorCurve i j t) (F.toL2 ν) - F.toL2 ν)) -
      ⇑(F.genL2 n ν (lorGen i j))) 2 ν = eLpNorm (Ft t) 2 ν :=
    fun t => eLpNorm_congr_ae (hrep t)
  simp only [hcongr]
  -- measurability of the explicit difference
  have hFt_meas : ∀ t, Measurable (Ft t) := fun t => by
    have hcv : Measurable (F.curveVal n i j t) := by
      have : F.curveVal n i j t = fun Q => helMult n (lorCurve i j t) Q * F.ψ ((lorCurve i j t)⁻¹ • Q) :=
        funext (F.curveVal_apply n i j t)
      rw [this]
      exact (measurable_helMult n _).mul (F.continuous_ψ.measurable.comp (continuous_smul_lightCone _).measurable)
    exact ((hcv.sub F.continuous_ψ.measurable).const_mul _).sub (F.continuous_genFun n _).measurable
  -- the bound
  have hbound : ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 → ∀ Q, ‖Ft t Q‖ ≤ K.indicator (fun _ => 2 * C) Q := by
    intro t ht0 ht1 Q
    by_cases hQ : Q ∈ K
    · rw [Set.indicator_of_mem hQ]
      have hmv := F.norm_curveVal_sub_le n i j hC t Q
      rw [F.curveVal_zero] at hmv
      have h1 : ‖(t : ℂ)⁻¹ * (F.curveVal n i j t Q - F.ψ Q)‖ ≤ C := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        calc |t|⁻¹ * ‖F.curveVal n i j t Q - F.ψ Q‖ ≤ |t|⁻¹ * (C * |t|) := by
              gcongr; simpa [Real.norm_eq_abs] using hmv
          _ = C := by field_simp
      calc ‖Ft t Q‖ ≤ ‖(t : ℂ)⁻¹ * (F.curveVal n i j t Q - F.ψ Q)‖ + ‖F.genFun n (lorGen i j) Q‖ :=
            norm_sub_le _ _
        _ ≤ C + C := add_le_add h1 (hC Q)
        _ = 2 * C := by ring
    · rw [Set.indicator_of_notMem hQ]
      have hQs : Q ∉ F.supp := fun h => hQ (F.supp_subset_bigSupp i j h)
      simp [Ft, F.curveVal_eq_zero n i j ht1 hQ, F.ψ_eq_zero hQs, F.genFun_eq_zero n _ hQs]
  -- dominated convergence for `∫⁻ ‖Ft t‖ₑ²`
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hlim : Tendsto (fun t => ∫⁻ Q, ‖Ft t Q‖ₑ ^ (2 : ℝ) ∂ν) (𝓝[≠] 0) (𝓝 (∫⁻ _, 0 ∂ν)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (K.indicator fun _ => (ENNReal.ofReal (2 * C)) ^ (2 : ℝ)) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun t => ((hFt_meas t).enorm.pow_const _).aemeasurable
    · have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 ∧ |t| ≤ 1 := by
        have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
        have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| ≤ 1 := nhdsWithin_le_nhds (by
          filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
          simpa [Real.dist_eq] using ht)
        filter_upwards [h1, h2] with t a b using ⟨a, b⟩
      filter_upwards [hev] with t ht
      refine Filter.Eventually.of_forall fun Q => ?_
      have hb := hbound t ht.1 ht.2 Q
      by_cases hQ : Q ∈ K
      · rw [Set.indicator_of_mem hQ]
        rw [Set.indicator_of_mem hQ] at hb
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hb
      · rw [Set.indicator_of_notMem hQ] at hb ⊢
        have : Ft t Q = 0 := norm_le_zero_iff.1 hb
        simp [this]
    · rw [lintegral_indicator_const hK_meas]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        hK.measure_lt_top.ne
    · refine Filter.Eventually.of_forall fun Q => ?_
      have h := (F.tendsto_slope_curveVal n i j Q).sub_const (F.genFun n (lorGen i j) Q)
      rw [sub_self] at h
      have h' := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp
        ((continuous_enorm.tendsto _).comp h)
      rw [enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at h'
      exact h'
  rw [lintegral_zero] at hlim
  have hlim2 := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hlim2
  refine hlim2.congr' (Filter.Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hFt_meas t).aestronglyMeasurable]
  norm_num

end ConeTest

end

end Lightlike.Poincare
