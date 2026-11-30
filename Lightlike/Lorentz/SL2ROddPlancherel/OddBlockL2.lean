import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddBlockClaims
import Lightlike.Lorentz.SL2RPlancherel.SphericalL2
import Lightlike.Lorentz.SL2RPlancherel.PrincipalCoeff
import Lightlike.Lorentz.SL2RPlancherel.LadderComplete

/-!
# The block maps of an odd block into `L²(0, ∞)`

For a good profile map `P` and a spectral weight `W` with the norm claim `ClaimGen P W` the source map
`G ↦ π √(sinh ξ) P G(ξ)` and the target map `G ↦ √(ρ coth(πρ) W(ρ)) / 2 · ĥ[G](ρ)` are linear maps from the test
functions into `L²(0, ∞)` (`blockE`, `blockF`) with equal norms (`norm_blockF`).  If the range of `blockE` is dense,
the target map extends to a linear isometry of `L²(0, ∞)` (`blockL2`).
-/

open MeasureTheory Set Filter
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The source map of a block: `G ↦ π √(sinh ξ) P G ξ`. -/
def blockSrc (P : (ℝ → ℂ) → ℝ → ℂ) (G : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ((Real.pi * Real.sqrt (Real.sinh ξ) : ℝ) : ℂ) * P G ξ

/-- The target map of a block: `G ↦ √(ρ coth(πρ) W(ρ)) / 2 · ĥ[G](ρ)`. -/
def blockTgt (W : ℝ → ℝ) (G : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ((Real.sqrt (rhoCothR ρ * W ρ) / 2 : ℝ) : ℂ) * oddHat (abelTransform G) ρ

lemma rhoCothR_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ rhoCothR ρ := by
  unfold rhoCothR
  have h1 : 0 < Real.sinh (Real.pi * ρ) := Real.sinh_pos_iff.2 (by positivity)
  have h2 : 0 < Real.cosh (Real.pi * ρ) := Real.cosh_pos _
  positivity

lemma continuousOn_rhoCothR : ContinuousOn rhoCothR (Ioi 0) := by
  unfold rhoCothR
  refine continuousOn_id.mul (ContinuousOn.div ?_ ?_ fun ρ hρ => ?_)
  · exact (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn
  · exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn
  · exact (Real.sinh_pos_iff.2 (by have : (0 : ℝ) < ρ := hρ; positivity)).ne'

lemma continuous_oddHat_abel {G : ℝ → ℂ} (h : IsGen G) :
    Continuous fun ρ : ℝ => oddHat (abelTransform G) ρ := by
  have hg1 : ContDiff ℝ ∞ (abelTransform G) := contDiff_abelTransform G h.1 h.2
  have hgc := hasCompactSupport_abelTransform G h.2
  have hf := (differentiable_ftC hg1.continuous hgc).continuous
  exact (hf.comp (Complex.continuous_ofReal.sub continuous_const)).add
    (hf.comp (Complex.continuous_ofReal.add continuous_const))

theorem memLp_blockSrc {P : (ℝ → ℂ) → ℝ → ℂ} {a r : ℝ} {p : ℕ} (hP : GoodProf P a r p) {G : ℝ → ℂ}
    (hG : IsGen G) : MemLp (blockSrc P G) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hsm : ContinuousOn (blockSrc P G) (Ioi 0) := by
    have h1 : ContinuousOn (fun ξ : ℝ => ((Real.pi * Real.sqrt (Real.sinh ξ) : ℝ) : ℂ)) (Ioi 0) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul
        (Real.continuous_sqrt.comp Real.continuous_sinh))).continuousOn
    exact h1.mul (closed_contDiffOn (hP.closed G hG)).continuousOn
  have hmeas : AEStronglyMeasurable (blockSrc P G) (volume.restrict (Ioi (0 : ℝ))) :=
    hsm.aestronglyMeasurable measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hi : IntegrableOn (fun ξ : ℝ => Real.pi ^ 2 * (‖P G ξ‖ ^ 2 * Real.sinh ξ)) (Ioi 0) :=
    (integrableOn_closed (hP.closed G hG)).const_mul (Real.pi ^ 2)
  refine IntegrableOn.congr_fun hi (fun ξ hξ => ?_) measurableSet_Ioi
  have hs : 0 ≤ Real.sinh ξ := (Real.sinh_pos_iff.2 hξ).le
  simp only [blockSrc]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hs]
  ring

theorem memLp_blockTgt {P : (ℝ → ℂ) → ℝ → ℂ} {W : ℝ → ℝ} (hWc : Continuous W)
    (hW0 : ∀ ρ : ℝ, 0 < ρ → 0 ≤ W ρ) (hclaim : ClaimGen P W) {G : ℝ → ℂ} (hG : IsGen G) :
    MemLp (blockTgt W G) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hsm : ContinuousOn (blockTgt W G) (Ioi 0) := by
    have h1 : ContinuousOn (fun ρ : ℝ => Real.sqrt (rhoCothR ρ * W ρ) / 2) (Ioi 0) :=
      (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_rhoCothR.mul hWc.continuousOn)).div_const 2
    exact (Complex.continuous_ofReal.comp_continuousOn h1).mul (continuous_oddHat_abel hG).continuousOn
  have hmeas : AEStronglyMeasurable (blockTgt W G) (volume.restrict (Ioi (0 : ℝ))) :=
    hsm.aestronglyMeasurable measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hi : IntegrableOn (fun ρ : ℝ => (1 / 4 : ℝ) *
      (rhoCothR ρ * W ρ * ‖oddHat (abelTransform G) ρ‖ ^ 2)) (Ioi 0) := ((hclaim G hG).1).const_mul (1 / 4)
  refine IntegrableOn.congr_fun hi (fun ρ hρ => ?_) measurableSet_Ioi
  have hn : 0 ≤ rhoCothR ρ * W ρ := mul_nonneg (rhoCothR_nonneg hρ) (hW0 ρ hρ)
  simp only [blockTgt]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hn]
  ring

theorem integral_norm_sq_blockSrc (P : (ℝ → ℂ) → ℝ → ℂ) (G : ℝ → ℂ) :
    ∫ ξ in Ioi (0 : ℝ), ‖blockSrc P G ξ‖ ^ 2 =
      Real.pi ^ 2 * ∫ ξ in Ioi (0 : ℝ), ‖P G ξ‖ ^ 2 * Real.sinh ξ := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
  have hs : 0 ≤ Real.sinh ξ := (Real.sinh_pos_iff.2 hξ).le
  simp only [blockSrc]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hs]
  ring

theorem integral_norm_sq_blockTgt {W : ℝ → ℝ} (hW0 : ∀ ρ : ℝ, 0 < ρ → 0 ≤ W ρ) (G : ℝ → ℂ) :
    ∫ ρ in Ioi (0 : ℝ), ‖blockTgt W G ρ‖ ^ 2 = (1 / 4 : ℝ) *
      ∫ ρ in Ioi (0 : ℝ), rhoCothR ρ * W ρ * ‖oddHat (abelTransform G) ρ‖ ^ 2 := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have hn : 0 ≤ rhoCothR ρ * W ρ := mul_nonneg (rhoCothR_nonneg hρ) (hW0 ρ hρ)
  simp only [blockTgt]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hn]
  ring

/-- **The block Plancherel identity on generators**: `‖blockTgt G‖² = ‖blockSrc G‖²`. -/
theorem integral_norm_sq_blockTgt_eq {P : (ℝ → ℂ) → ℝ → ℂ} {W : ℝ → ℝ}
    (hW0 : ∀ ρ : ℝ, 0 < ρ → 0 ≤ W ρ) (hclaim : ClaimGen P W) {G : ℝ → ℂ} (hG : IsGen G) :
    ∫ ρ in Ioi (0 : ℝ), ‖blockTgt W G ρ‖ ^ 2 = ∫ ξ in Ioi (0 : ℝ), ‖blockSrc P G ξ‖ ^ 2 := by
  rw [integral_norm_sq_blockTgt hW0, integral_norm_sq_blockSrc, (hclaim G hG).2]

/-- The source map as a linear map from the test functions to `L²(0, ∞)`. -/
def blockE {P : (ℝ → ℂ) → ℝ → ℂ} {a r : ℝ} {p : ℕ} (hP : GoodProf P a r p) :
    smoothCS →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) where
  toFun G := (memLp_blockSrc hP (G := (G : ℝ → ℂ)) ⟨G.2.1, G.2.2⟩).toLp (blockSrc P G)
  map_add' F G := by
    have hF : IsGen (F : ℝ → ℂ) := ⟨F.2.1, F.2.2⟩
    have hG : IsGen (G : ℝ → ℂ) := ⟨G.2.1, G.2.2⟩
    rw [← MemLp.toLp_add (memLp_blockSrc hP hF) (memLp_blockSrc hP hG)]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have := hP.lin F G 1 hF hG ξ hξ
    simp only [one_smul, one_mul] at this
    simp only [blockSrc, Pi.add_apply]
    rw [show ((F + G : smoothCS) : ℝ → ℂ) = (F : ℝ → ℂ) + G from rfl, this]
    ring
  map_smul' c F := by
    have hF : IsGen (F : ℝ → ℂ) := ⟨F.2.1, F.2.2⟩
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul c (memLp_blockSrc hP hF)]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    simp only [blockSrc, Pi.smul_apply, smul_eq_mul]
    rw [show ((c • F : smoothCS) : ℝ → ℂ) = c • (F : ℝ → ℂ) from rfl, hP.smul c hF hξ]
    ring

/-- The target map as a linear map from the test functions to `L²(0, ∞)`. -/
def blockF {P : (ℝ → ℂ) → ℝ → ℂ} {W : ℝ → ℝ} (hWc : Continuous W) (hW0 : ∀ ρ : ℝ, 0 < ρ → 0 ≤ W ρ)
    (hclaim : ClaimGen P W) : smoothCS →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) where
  toFun G := (memLp_blockTgt hWc hW0 hclaim (G := (G : ℝ → ℂ)) ⟨G.2.1, G.2.2⟩).toLp (blockTgt W G)
  map_add' F G := by
    have hF : IsGen (F : ℝ → ℂ) := ⟨F.2.1, F.2.2⟩
    have hG : IsGen (G : ℝ → ℂ) := ⟨G.2.1, G.2.2⟩
    rw [← MemLp.toLp_add (memLp_blockTgt hWc hW0 hclaim hF) (memLp_blockTgt hWc hW0 hclaim hG)]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun ρ => ?_)
    simp only [blockTgt, Pi.add_apply]
    rw [show ((F + G : smoothCS) : ℝ → ℂ) = (F : ℝ → ℂ) + G from rfl, oddHat_abel_add hF hG ρ]
    ring
  map_smul' c F := by
    have hF : IsGen (F : ℝ → ℂ) := ⟨F.2.1, F.2.2⟩
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul c (memLp_blockTgt hWc hW0 hclaim hF)]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun ρ => ?_)
    simp only [blockTgt, Pi.smul_apply, smul_eq_mul]
    rw [show ((c • F : smoothCS) : ℝ → ℂ) = c • (F : ℝ → ℂ) from rfl, oddHat_abel_smul]
    ring

/-- The isometry property on test functions. -/
theorem norm_blockF {P : (ℝ → ℂ) → ℝ → ℂ} {W : ℝ → ℝ} {a r : ℝ} {p : ℕ} (hP : GoodProf P a r p)
    (hWc : Continuous W) (hW0 : ∀ ρ : ℝ, 0 < ρ → 0 ≤ W ρ) (hclaim : ClaimGen P W) (G : smoothCS) :
    ‖blockF hWc hW0 hclaim G‖ = ‖blockE hP G‖ := by
  have hG : IsGen (G : ℝ → ℂ) := ⟨G.2.1, G.2.2⟩
  have h1 : blockF hWc hW0 hclaim G = (memLp_blockTgt hWc hW0 hclaim hG).toLp (blockTgt W G) := rfl
  have h2 : blockE hP G = (memLp_blockSrc hP hG).toLp (blockSrc P G) := rfl
  rw [h1, h2, norm_toLp_two, norm_toLp_two, integral_norm_sq_blockTgt_eq hW0 hclaim hG]

/-- **The Plancherel isometry of a block with dense source range**: the extension of
`π √(sinh ξ) P G ↦ √(ρ coth(πρ) W) / 2 · ĥ[G]` to a linear isometry of `L²(0, ∞)`. -/
def blockL2 {P : (ℝ → ℂ) → ℝ → ℂ} {W : ℝ → ℝ} {a r : ℝ} {p : ℕ} (hP : GoodProf P a r p)
    (hWc : Continuous W) (hW0 : ∀ ρ : ℝ, 0 < ρ → 0 ≤ W ρ) (hclaim : ClaimGen P W)
    (hdense : DenseRange (blockE hP)) :
    Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  LinearMap.extendOfIsometry (blockF hWc hW0 hclaim) hdense (norm_blockF hP hWc hW0 hclaim)

theorem blockL2_apply {P : (ℝ → ℂ) → ℝ → ℂ} {W : ℝ → ℝ} {a r : ℝ} {p : ℕ} (hP : GoodProf P a r p)
    (hWc : Continuous W) (hW0 : ∀ ρ : ℝ, 0 < ρ → 0 ≤ W ρ) (hclaim : ClaimGen P W)
    (hdense : DenseRange (blockE hP)) (G : smoothCS) :
    blockL2 hP hWc hW0 hclaim hdense (blockE hP G) = blockF hWc hW0 hclaim G :=
  LinearMap.extendOfIsometry_eq (blockF hWc hW0 hclaim) hdense (norm_blockF hP hWc hW0 hclaim) G

/-- **The Plancherel identity of a block in `L²`**. -/
theorem norm_blockL2 {P : (ℝ → ℂ) → ℝ → ℂ} {W : ℝ → ℝ} {a r : ℝ} {p : ℕ} (hP : GoodProf P a r p)
    (hWc : Continuous W) (hW0 : ∀ ρ : ℝ, 0 < ρ → 0 ≤ W ρ) (hclaim : ClaimGen P W)
    (hdense : DenseRange (blockE hP)) (f : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ‖blockL2 hP hWc hW0 hclaim hdense f‖ = ‖f‖ :=
  (blockL2 hP hWc hW0 hclaim hdense).norm_map f

/-- **Density of the source images** from the surjectivity of the profile map onto the test functions of
`(0, ∞)`: a vector orthogonal to the range is orthogonal to every test function, hence zero. -/
theorem denseRange_blockE {P : (ℝ → ℂ) → ℝ → ℂ} {a r : ℝ} {p : ℕ} (hP : GoodProf P a r p)
    (hsurj : ∀ H : ℝ → ℂ, ContDiff ℝ ∞ H → HasCompactSupport H → tsupport H ⊆ Ioi 0 →
      ∃ G : ℝ → ℂ, IsGen G ∧ ∀ ξ : ℝ, 0 < ξ → P G ξ = H ξ) :
    DenseRange (blockE hP) := by
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ)) with hμ
  have hinv : ContDiffOn ℝ ∞ (fun ξ => (((Real.pi * Real.sqrt (Real.sinh ξ))⁻¹ : ℝ) : ℂ)) (Ioi 0) := by
    have hsq : ContDiffOn ℝ ∞ (fun ξ => Real.sqrt (Real.sinh ξ)) (Ioi 0) :=
      Real.contDiff_sinh.contDiffOn.sqrt fun x hx => (Real.sinh_pos_iff.2 hx).ne'
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiffOn_const.mul hsq).inv fun x hx => ?_)
    exact mul_ne_zero Real.pi_ne_zero (Real.sqrt_pos.2 (Real.sinh_pos_iff.2 hx)).ne'
  have hclos : (LinearMap.range (blockE hP)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro f hf
    have horth : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi 0 →
        ∫ x, g x • (f : ℝ → ℂ) x = 0 := by
      intro g hg hgc hgsub
      set K : ℝ → ℂ := fun x => ((g x : ℝ) : ℂ) with hK
      have hKs : ContDiff ℝ ∞ K := Complex.ofRealCLM.contDiff.comp hg
      have hKsupp : tsupport K = tsupport g := by simp [hK, tsupport, Function.support]
      set H : ℝ → ℂ := fun x => K x * (((Real.pi * Real.sqrt (Real.sinh x))⁻¹ : ℝ) : ℂ) with hH
      have hHs : ContDiff ℝ ∞ H :=
        contDiff_mul_of_tsupport_subset isOpen_Ioi hKs (hKsupp ▸ hgsub) hinv
      have hHsupp : tsupport H ⊆ tsupport g := by
        rw [← hKsupp]; exact closure_mono (Function.support_mul_subset_left _ _)
      have hHc : HasCompactSupport H := hgc.mono' ((subset_tsupport _).trans hHsupp)
      obtain ⟨G, hGgen, hG⟩ := hsurj H hHs hHc (hHsupp.trans hgsub)
      have h0 : inner ℂ (blockE hP ⟨G, hGgen.1, hGgen.2⟩) f = 0 :=
        (Submodule.mem_orthogonal _ _).1 hf _ (LinearMap.mem_range_self _ _)
      rw [MeasureTheory.L2.inner_def] at h0
      have hcoe : (blockE hP ⟨G, hGgen.1, hGgen.2⟩ : ℝ → ℂ) =ᵐ[μ] blockSrc P G :=
        MemLp.coeFn_toLp (memLp_blockSrc hP hGgen)
      have hsrc : ∀ᵐ x ∂μ, (blockE hP ⟨G, hGgen.1, hGgen.2⟩ : ℝ → ℂ) x = K x := by
        filter_upwards [hcoe, ae_restrict_mem measurableSet_Ioi] with x hx hxpos
        have hs : 0 < Real.sqrt (Real.sinh x) := Real.sqrt_pos.2 (Real.sinh_pos_iff.2 hxpos)
        rw [hx, blockSrc, hG x hxpos, hH]
        have hne : ((Real.pi * Real.sqrt (Real.sinh x) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (mul_pos Real.pi_pos hs).ne'
        have hs' : ((Real.sqrt (Real.sinh x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
        have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        push_cast
        field_simp
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx => by
        have : x ∉ tsupport g := fun h => hx (hgsub h)
        simp [image_eq_zero_of_notMem_tsupport this]]
      rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [hsrc] with x hx
      rw [hx, hK, Complex.real_smul]
      simp [mul_comm]
    have hfloc : LocallyIntegrableOn (f : ℝ → ℂ) (Ioi 0) :=
      locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp f).locallyIntegrable (by norm_num))
    have key := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) hfloc horth
    refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 key
  have := Submodule.dense_iff_topologicalClosure_eq_top.2 hclos
  rwa [LinearMap.coe_range] at this

/-- The weights of the odd blocks are continuous and nonnegative on `ρ > 0`. -/
lemma Wn_continuous (n : ℕ) : Continuous (Wn n) :=
  continuous_finsetProd _ fun _ _ => (continuous_const.add (continuous_id.pow 2))

lemma continuous_oppWeight (s l : ℕ) : Continuous fun ρ : ℝ => Wn s ρ * Wn l ρ :=
  (Wn_continuous s).mul (Wn_continuous l)

lemma continuous_sameWeight (j k : ℕ) : Continuous fun ρ : ℝ => ρ ^ 2 * Wn j ρ * Wn k ρ :=
  ((continuous_id.pow 2).mul (Wn_continuous j)).mul (Wn_continuous k)

/-- **The same-sign odd blocks: the Plancherel isometry** (conditional on the density of the ladder images, which
is the surjectivity of the ladder chains onto the test functions of `(0, ∞)`). -/
def sameBlockL2 (j k : ℕ) (hdense : DenseRange (blockE (good_sameProf k j))) :
    Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  blockL2 (good_sameProf k j) (continuous_sameWeight j k)
    (fun ρ _ => by have := Wn_pos j ρ; have := Wn_pos k ρ; positivity) (sameClaim_all j k) hdense

/-- The source map with values in the closure of its range. -/
def blockEcl {P : (ℝ → ℂ) → ℝ → ℂ} {a r : ℝ} {p : ℕ} (hP : GoodProf P a r p) :
    smoothCS →ₗ[ℂ] ↥(LinearMap.range (blockE hP)).topologicalClosure :=
  (blockE hP).codRestrict _ fun G => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ G)

theorem denseRange_blockEcl {P : (ℝ → ℂ) → ℝ → ℂ} {a r : ℝ} {p : ℕ} (hP : GoodProf P a r p) :
    DenseRange (blockEcl hP) := by
  intro x
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
  have himg : Subtype.val '' range (blockEcl hP) = range (blockE hP) := by
    ext y
    constructor
    · rintro ⟨_, ⟨G, rfl⟩, rfl⟩; exact ⟨G, rfl⟩
    · rintro ⟨G, rfl⟩; exact ⟨_, ⟨G, rfl⟩, rfl⟩
  have hx : (x : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) ∈ closure (range (blockE hP)) := by
    have h : (x : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) ∈
        (((LinearMap.range (blockE hP)).topologicalClosure : Submodule ℂ _) : Set _) := x.2
    rwa [Submodule.topologicalClosure_coe] at h
  convert hx using 2

/-- **The Plancherel isometry of a block on the closure of the source images** (the images need not be dense, as
for the opposite-sign blocks, whose orthogonal complement is the discrete part). -/
def blockL2Cl {P : (ℝ → ℂ) → ℝ → ℂ} {W : ℝ → ℝ} {a r : ℝ} {p : ℕ} (hP : GoodProf P a r p)
    (hWc : Continuous W) (hW0 : ∀ ρ : ℝ, 0 < ρ → 0 ≤ W ρ) (hclaim : ClaimGen P W) :
    ↥(LinearMap.range (blockE hP)).topologicalClosure →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  LinearMap.extendOfIsometry (blockF hWc hW0 hclaim) (denseRange_blockEcl hP) fun G => by
    rw [norm_blockF hP hWc hW0 hclaim G]
    rfl

theorem blockL2Cl_apply {P : (ℝ → ℂ) → ℝ → ℂ} {W : ℝ → ℝ} {a r : ℝ} {p : ℕ} (hP : GoodProf P a r p)
    (hWc : Continuous W) (hW0 : ∀ ρ : ℝ, 0 < ρ → 0 ≤ W ρ) (hclaim : ClaimGen P W) (G : smoothCS) :
    blockL2Cl hP hWc hW0 hclaim (blockEcl hP G) = blockF hWc hW0 hclaim G :=
  LinearMap.extendOfIsometry_eq (blockF hWc hW0 hclaim) (denseRange_blockEcl hP) _ G

/-- **The Plancherel isometry of the opposite-sign odd block `(1/2 + s, -(1/2 + l))`** on the closure of its source
images. -/
def oppBlockIso (s l : ℕ) :
    ↥(LinearMap.range (blockE (good_oppProf l s))).topologicalClosure →ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  blockL2Cl (good_oppProf l s) (continuous_oppWeight s l)
    (fun ρ _ => by have := Wn_pos s ρ; have := Wn_pos l ρ; positivity) (oppClaim_all s l)

end Lightlike.Lorentz.SL2ROddPlancherel
