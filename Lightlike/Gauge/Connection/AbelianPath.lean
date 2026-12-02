import Lightlike.Gauge.Connection.Abelian
import Lightlike.Gauge.Connection.PathTransport
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Abelian transport along a piecewise `C¹` path

For `𝔄 = ℂ` the transport along a piecewise `C¹` path `γ` is `exp(-Φ)` for any primitive `Φ` of the integrand
`A(γ t)(γ' t)` (right derivatives, `Φ 0 = 0`, `Φ` continuous) (`IsPathTransport.eq_exp_of_primitive`).
-/

open Set MeasureTheory

namespace Lightlike.Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The abelian path transport is the exponential of minus a primitive of the integrand.** -/
theorem IsPathTransport.eq_exp_of_primitive {A : E → E →L[ℝ] ℂ} (hA : Continuous A) {γ : ℝ → E}
    (hγ : PiecewiseC1 γ) {U : ℝ → ℂ} (hU : IsPathTransport A γ U) {Φ : ℝ → ℂ} (hΦ0 : Φ 0 = 0)
    (hΦc : ContinuousOn Φ (Icc 0 1))
    (hΦ : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt Φ (A (γ t) (pathVel γ t)) (Ici t) t) :
    EqOn U (fun t => Complex.exp (-Φ t)) (Icc 0 1) := by
  refine pathTransport_unique hA hγ hU ⟨by simp [hΦ0], ?_, fun t ht => ?_⟩
  · exact (Complex.continuous_exp.comp_continuousOn hΦc.neg)
  · have h := ((hΦ t ht).neg).cexp
    convert h using 1
    simp only [Pi.neg_apply]; ring


/-- **Green's theorem for an abelian connection on a square**: for a `C²` map `Sg : ℝ² → E`, the circulation of `A`
around the image of the boundary of `[0, 1]²` (bottom, right side, top backwards, left side backwards) is the integral
over the square of the curvature on the two coordinate directions. -/
theorem circulation_eq_flux {A : E → E →L[ℝ] ℂ} (hA : ContDiff ℝ 1 A) {Sg : ℝ × ℝ → E} (hS : ContDiff ℝ 2 Sg) :
    (∫ x in (0 : ℝ)..1, A (Sg (x, 0)) (fderiv ℝ Sg (x, 0) (1, 0))) +
        (∫ y in (0 : ℝ)..1, A (Sg (1, y)) (fderiv ℝ Sg (1, y) (0, 1))) -
        (∫ x in (0 : ℝ)..1, A (Sg (x, 1)) (fderiv ℝ Sg (x, 1) (1, 0))) -
        (∫ y in (0 : ℝ)..1, A (Sg (0, y)) (fderiv ℝ Sg (0, y) (0, 1))) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        curvature A (Sg (x, y)) (fderiv ℝ Sg (x, y) (1, 0)) (fderiv ℝ Sg (x, y) (0, 1)) := by
  have hA1 : Differentiable ℝ A := hA.differentiable one_ne_zero
  have hAd : Continuous (fderiv ℝ A) := hA.continuous_fderiv one_ne_zero
  have hS1 : Differentiable ℝ Sg := hS.differentiable (by norm_num)
  have hSd : ContDiff ℝ 1 (fderiv ℝ Sg) := hS.fderiv_right (by norm_num)
  have hSd1 : Differentiable ℝ (fderiv ℝ Sg) := hSd.differentiable one_ne_zero
  have hSdc : Continuous (fderiv ℝ Sg) := hSd.continuous
  set P : ℝ × ℝ → ℂ := fun q => A (Sg q) (fderiv ℝ Sg q (1, 0)) with hP
  set Q : ℝ × ℝ → ℂ := fun q => A (Sg q) (fderiv ℝ Sg q (0, 1)) with hQ
  -- the derivatives of `P` and `Q`
  have dEval : ∀ (q : ℝ × ℝ) (v : ℝ × ℝ), HasFDerivAt (fun q => fderiv ℝ Sg q v)
      ((fderiv ℝ (fderiv ℝ Sg) q).flip v) q := fun q v => by
    simpa using (hSd1 q).hasFDerivAt.clm_apply (hasFDerivAt_const v q)
  have dAS : ∀ q : ℝ × ℝ, HasFDerivAt (fun q => A (Sg q)) ((fderiv ℝ A (Sg q)).comp (fderiv ℝ Sg q)) q :=
    fun q => (hA1 (Sg q)).hasFDerivAt.comp q (hS1 q).hasFDerivAt
  have dQ : ∀ q, HasFDerivAt Q ((A (Sg q)).comp ((fderiv ℝ (fderiv ℝ Sg) q).flip (0, 1)) +
      ((fderiv ℝ A (Sg q)).comp (fderiv ℝ Sg q)).flip (fderiv ℝ Sg q (0, 1))) q := fun q =>
    (dAS q).clm_apply (dEval q (0, 1))
  have dP : ∀ q, HasFDerivAt (fun q => -P q) (-((A (Sg q)).comp ((fderiv ℝ (fderiv ℝ Sg) q).flip (1, 0)) +
      ((fderiv ℝ A (Sg q)).comp (fderiv ℝ Sg q)).flip (fderiv ℝ Sg q (1, 0)))) q := fun q =>
    ((dAS q).clm_apply (dEval q (1, 0))).neg
  -- the integrand is the curvature
  have key : ∀ q : ℝ × ℝ, fderiv ℝ Q q (1, 0) + fderiv ℝ (fun q => -P q) q (0, 1) =
      curvature A (Sg q) (fderiv ℝ Sg q (1, 0)) (fderiv ℝ Sg q (0, 1)) := by
    intro q
    rw [(dQ q).fderiv, (dP q).fderiv]
    have hsym := (hS.contDiffAt (x := q)).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.neg_apply, curvature]
    rw [hsym]
    ring
  have hcurv : Continuous fun q : ℝ × ℝ => curvature A (Sg q) (fderiv ℝ Sg q (1, 0)) (fderiv ℝ Sg q (0, 1)) := by
    unfold curvature
    have c1 : Continuous fun q : ℝ × ℝ => fderiv ℝ Sg q (1, 0) := hSdc.clm_apply continuous_const
    have c2 : Continuous fun q : ℝ × ℝ => fderiv ℝ Sg q (0, 1) := hSdc.clm_apply continuous_const
    have cA : Continuous fun q : ℝ × ℝ => A (Sg q) := hA.continuous.comp hS.continuous
    have cDA : Continuous fun q : ℝ × ℝ => fderiv ℝ A (Sg q) := hAd.comp hS.continuous
    exact (((cDA.clm_apply c1).clm_apply c2).sub ((cDA.clm_apply c2).clm_apply c1)).add
      (((cA.clm_apply c1).mul (cA.clm_apply c2)).sub ((cA.clm_apply c2).mul (cA.clm_apply c1)))
  have hPc : Continuous P := (hA.continuous.comp hS.continuous).clm_apply (hSdc.clm_apply continuous_const)
  have hQc : Continuous Q := (hA.continuous.comp hS.continuous).clm_apply (hSdc.clm_apply continuous_const)
  have hdiv := integral2_divergence_prod_of_hasFDerivAt Q (fun q => -P q) (fun q => fderiv ℝ Q q)
    (fun q => fderiv ℝ (fun q => -P q) q) 0 0 1 1 hQc.continuousOn hPc.neg.continuousOn
    (fun q _ => (dQ q).differentiableAt.hasFDerivAt) (fun q _ => (dP q).differentiableAt.hasFDerivAt)
    (by
      have : (fun q => fderiv ℝ Q q (1, 0) + fderiv ℝ (fun q => -P q) q (0, 1)) =
          fun q => curvature A (Sg q) (fderiv ℝ Sg q (1, 0)) (fderiv ℝ Sg q (0, 1)) := funext key
      rw [this]
      exact hcurv.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  simp only [key] at hdiv
  rw [hdiv]
  simp only [hP, hQ, intervalIntegral.integral_neg]
  ring


/-- On a side of the square where `Sg` is constant, the circulation vanishes (horizontal side `y = y₀`). -/
lemma edge_integral_zero_h {A : E → E →L[ℝ] ℂ} {Sg : ℝ × ℝ → E} (hS : Differentiable ℝ Sg) {y₀ : ℝ} {z₀ : E}
    (hc : ∀ x ∈ Icc (0 : ℝ) 1, Sg (x, y₀) = z₀) :
    ∫ x in (0 : ℝ)..1, A (Sg (x, y₀)) (fderiv ℝ Sg (x, y₀) (1, 0)) = 0 := by
  have hzero : ∀ x ∈ Ioo (0 : ℝ) 1, fderiv ℝ Sg (x, y₀) (1, 0) = 0 := by
    intro x hx
    have h1 : HasDerivAt (fun x => Sg (x, y₀)) (fderiv ℝ Sg (x, y₀) (1, 0)) x := by
      exact (hS (x, y₀)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y₀))
    have h2 : HasDerivAt (fun x => Sg (x, y₀)) 0 x := by
      refine (hasDerivAt_const x z₀).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu using hc u (Ioo_subset_Icc_self hu)
    exact h1.unique h2
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℂ)) ?_, intervalIntegral.integral_zero]
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({1} : Set ℝ) := measure_eq_zero_iff_ae_notMem.1 (measure_singleton 1)
  filter_upwards [h1] with x hx hxI
  rw [uIoc_of_le zero_le_one] at hxI
  have hx1 : x < 1 := lt_of_le_of_ne hxI.2 (by simpa using hx)
  rw [hzero x ⟨hxI.1, hx1⟩, map_zero]

/-- On a side of the square where `Sg` is constant, the circulation vanishes (vertical side `x = x₀`). -/
lemma edge_integral_zero_v {A : E → E →L[ℝ] ℂ} {Sg : ℝ × ℝ → E} (hS : Differentiable ℝ Sg) {x₀ : ℝ} {z₀ : E}
    (hc : ∀ y ∈ Icc (0 : ℝ) 1, Sg (x₀, y) = z₀) :
    ∫ y in (0 : ℝ)..1, A (Sg (x₀, y)) (fderiv ℝ Sg (x₀, y) (0, 1)) = 0 := by
  have hzero : ∀ y ∈ Ioo (0 : ℝ) 1, fderiv ℝ Sg (x₀, y) (0, 1) = 0 := by
    intro y hy
    have h1 : HasDerivAt (fun y => Sg (x₀, y)) (fderiv ℝ Sg (x₀, y) (0, 1)) y := by
      exact (hS (x₀, y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x₀).prodMk (hasDerivAt_id y))
    have h2 : HasDerivAt (fun y => Sg (x₀, y)) 0 y := by
      refine (hasDerivAt_const y z₀).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with u hu using hc u (Ioo_subset_Icc_self hu)
    exact h1.unique h2
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℂ)) ?_, intervalIntegral.integral_zero]
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({1} : Set ℝ) := measure_eq_zero_iff_ae_notMem.1 (measure_singleton 1)
  filter_upwards [h1] with y hy hyI
  rw [uIoc_of_le zero_le_one] at hyI
  have hy1 : y < 1 := lt_of_le_of_ne hyI.2 (by simpa using hy)
  rw [hzero y ⟨hyI.1, hy1⟩, map_zero]

/-- The `U(1)` connection `A = -i a` of a real `1`-form `a`. -/
noncomputable def u1Conn (a : E → E →L[ℝ] ℝ) (x : E) : E →L[ℝ] ℂ := (-Complex.I) • (Complex.ofRealCLM.comp (a x))

/-- The field strength `f = da`, `f(η, ξ) = ∂_η a(ξ) - ∂_ξ a(η)`, of a real `1`-form. -/
noncomputable def fieldStrength (a : E → E →L[ℝ] ℝ) (x η ξ : E) : ℝ := fderiv ℝ a x η ξ - fderiv ℝ a x ξ η

lemma hasFDerivAt_u1Conn {a : E → E →L[ℝ] ℝ} {x : E} (ha : DifferentiableAt ℝ a x) :
    HasFDerivAt (u1Conn a) (((-Complex.I) • (ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM)).comp
      (fderiv ℝ a x)) x := by
  have := (((-Complex.I) • (ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM)).hasFDerivAt).comp x
    ha.hasFDerivAt
  convert this using 1
  funext y; ext v; simp [u1Conn]

/-- **The curvature of `A = -i a` is `-i f`.** -/
lemma curvature_u1Conn {a : E → E →L[ℝ] ℝ} {x : E} (ha : DifferentiableAt ℝ a x) (η ξ : E) :
    curvature (u1Conn a) x η ξ = -Complex.I * (fieldStrength a x η ξ : ℂ) := by
  unfold curvature fieldStrength
  rw [(hasFDerivAt_u1Conn ha).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, u1Conn,
    ContinuousLinearMap.compL_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  push_cast
  ring

/-- **The `U(1)` holonomy around a loop is `exp(i · flux)`.** Let `a` be a real `C¹` `1`-form, `A = -i a`, and
`Sg : ℝ² → E` a `C²` map that is constant on the top and the two sides of `[0, 1]²`; its bottom side is the loop
`γ t = Sg (t, 0)`. Then the transport of `A` around `γ` is `exp(i Φ)` with the flux
`Φ = ∫∫ f(∂₁ Sg, ∂₂ Sg)` of the field strength `f = da` through the square. -/
theorem holonomy_u1_eq_exp_flux {a : E → E →L[ℝ] ℝ} (ha : ContDiff ℝ 1 a) {Sg : ℝ × ℝ → E}
    (hS : ContDiff ℝ 2 Sg) (htop : ∀ x ∈ Icc (0 : ℝ) 1, Sg (x, 1) = Sg (0, 0))
    (hleft : ∀ y ∈ Icc (0 : ℝ) 1, Sg (0, y) = Sg (0, 0)) (hright : ∀ y ∈ Icc (0 : ℝ) 1, Sg (1, y) = Sg (0, 0))
    {U : ℝ → ℂ} (hU : IsPathTransport (u1Conn a) (fun t => Sg (t, 0)) U) :
    U 1 = Complex.exp (Complex.I * ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      fieldStrength a (Sg (x, y)) (fderiv ℝ Sg (x, y) (1, 0)) (fderiv ℝ Sg (x, y) (0, 1)) : ℝ) : ℂ)) := by
  set A := u1Conn a with hAdef
  have ha1 : Differentiable ℝ a := ha.differentiable one_ne_zero
  have hAc1 : ContDiff ℝ 1 A := by
    have : A = fun x => ((-Complex.I) • (ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM)) (a x) := by
      funext x; ext v; simp [hAdef, u1Conn]
    rw [this]; exact (ContinuousLinearMap.contDiff _).comp ha
  have hAc : Continuous A := hAc1.continuous
  have hS1 : Differentiable ℝ Sg := hS.differentiable (by norm_num)
  set γ : ℝ → E := fun t => Sg (t, 0) with hγdef
  have hγd : ∀ t, HasDerivAt γ (fderiv ℝ Sg (t, 0) (1, 0)) t := fun t => by
    exact (hS1 (t, 0)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))
  have hγC : ContDiff ℝ 1 γ := (hS.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num)
  have hγ : PiecewiseC1 γ :=
    ⟨1, fun k => (k : ℝ), fun _ => γ, Nat.strictMono_cast, by simp, by simp, fun k _ => ⟨hγC, fun _ _ => rfl⟩⟩
  have hvel : ∀ t, pathVel γ t = fderiv ℝ Sg (t, 0) (1, 0) := fun t =>
    (hγd t).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)
  -- the abelian transport along the bottom
  set f : ℝ → ℂ := fun s => A (Sg (s, 0)) (fderiv ℝ Sg (s, 0) (1, 0)) with hf
  have hfc : Continuous f := (hAc.comp (hS.continuous.comp (continuous_id.prodMk continuous_const))).clm_apply
    ((hS.continuous_fderiv (by norm_num)).comp (continuous_id.prodMk continuous_const) |>.clm_apply
      continuous_const)
  have hexp := hU.eq_exp_of_primitive hAc hγ (Φ := fun t => ∫ s in (0 : ℝ)..t, f s) (by simp)
    (intervalIntegral.continuous_primitive (fun a b => hfc.intervalIntegrable a b) 0).continuousOn
    (fun t _ => by
      have := (hfc.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt (s := Ici t)
      simpa [hvel, hf] using this) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  rw [hexp]
  -- Green, with the three constant sides
  have hG := circulation_eq_flux hAc1 hS
  rw [edge_integral_zero_v hS1 hright, edge_integral_zero_h hS1 htop, edge_integral_zero_v hS1 hleft] at hG
  simp only [add_zero, sub_zero] at hG
  have hG' : (∫ s in (0 : ℝ)..1, f s) = _ := hG
  show Complex.exp (-(∫ s in (0 : ℝ)..1, f s)) = _
  rw [hG']
  congr 1
  simp only [hAdef, curvature_u1Conn (ha1 _), intervalIntegral.integral_const_mul]
  simp_rw [intervalIntegral.integral_ofReal]
  ring


/-! ### Check: the uniform field -/

/-- The uniform field is linear in the base point. -/
lemma hasFDerivAt_uniformField (b : ℝ) (y : ℝ × ℝ) :
    HasFDerivAt (uniformField b) ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (((b / 2 : ℝ) • Complex.I) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (-(((b / 2 : ℝ) • Complex.I) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))))) y := by
  set L := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (((b / 2 : ℝ) • Complex.I) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (-(((b / 2 : ℝ) • Complex.I) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))))
  have e : uniformField b = ⇑L := by
    funext z; refine ContinuousLinearMap.ext fun v => ?_
    simp only [L, uniformField_apply, det2, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.real_smul,
      smul_eq_mul]
    push_cast; ring
  rw [e]; exact L.hasFDerivAt

/-- The curvature of the uniform field on the directions `a, b'` is `i b det(a, b')`. -/
lemma curvature_uniformField (b : ℝ) (y a b' : ℝ × ℝ) :
    curvature (uniformField b) y a b' = Complex.I * (b * det2 a b' : ℝ) := by
  unfold curvature
  rw [(hasFDerivAt_uniformField b y).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, uniformField_apply, det2, Complex.real_smul,
    smul_eq_mul]
  push_cast
  ring

/-- **Check against the uniform field**: for the parallelogram `Sg (s, t) = x + s a + t b'`, the flux of Green's
theorem is `i b det(a, b')`, the circulation `squareHolonomy_uniformField` computes on the four legs. The two
computations agree. -/
theorem uniformField_circulation_eq_flux (b : ℝ) (x a b' : ℝ × ℝ) :
    lineIntegral (uniformField b) x a 1 + lineIntegral (uniformField b) (x + a) b' 1 +
        lineIntegral (uniformField b) (x + a + b') (-a) 1 + lineIntegral (uniformField b) (x + b') (-b') 1 =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, curvature (uniformField b) (x + s • a + t • b')
        (fderiv ℝ (fun q : ℝ × ℝ => x + q.1 • a + q.2 • b') (s, t) (1, 0))
        (fderiv ℝ (fun q : ℝ × ℝ => x + q.1 • a + q.2 • b') (s, t) (0, 1)) := by
  have hd : ∀ q : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => x + q.1 • a + q.2 • b')
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b') q := fun q => by
    have := ((hasFDerivAt_const x q).add ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const a)).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.smul_const b')
    convert this using 1
    all_goals first | rfl | simp
  have e1 : ∀ q : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => x + q.1 • a + q.2 • b') q (1, 0) = a := fun q => by
    rw [(hd q).fderiv]; simp
  have e2 : ∀ q : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => x + q.1 • a + q.2 • b') q (0, 1) = b' := fun q => by
    rw [(hd q).fderiv]; simp
  simp only [e1, e2, curvature_uniformField, intervalIntegral.integral_const, sub_zero, one_smul]
  exact squareHolonomy_uniformField b x a b'

/-- **Non-vacuity**: the unit square in a field of strength `1` has flux `1`, so `exp(i · flux) = e^i ≠ 1`. -/
example : Complex.I * ((1 : ℝ) * det2 (1, 0) (0, 1) : ℝ) = Complex.I := by simp [det2]

end Lightlike.Gauge
