import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.PrincipalBlockFull

/-!
# The smooth functions of the matrix entries are dense in `L²(SL(2,ℝ))`

A continuous compactly supported `g` on `SL(2,ℝ)` extends (Tietze) to a continuous function on the matrices, which a bump function
makes compactly supported and the convolution with a bump function makes smooth, uniformly close to the extension; so `g` is a
uniform limit, with supports in a fixed compact set, of smooth functions `F` of the matrix entries (`exists_smooth_approx`).  With
the density of the continuous compactly supported functions in `L²` this gives the density of the class
`IsSmoothClass f` (`f = F ∘ entries`, `F` smooth, `f` of compact support) in `L²(SL(2,ℝ))` (`exists_smoothClass_approx`).
-/

open MeasureTheory Set Metric Topology
open scoped ContDiff ENNReal

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

open Lightlike.Lorentz.SL2R

/-- The matrix entries of an element of `SL(2,ℝ)`. -/
def entriesOf (g : SL2R) : Fin 2 → Fin 2 → ℝ := fun i j => g i j

lemma isClosedEmbedding_entriesOf : Topology.IsClosedEmbedding entriesOf :=
  Matrix.SpecialLinearGroup.isClosedEmbedding_val

lemma continuous_entriesOf : Continuous entriesOf := isClosedEmbedding_entriesOf.continuous

/-- The class of functions on `SL(2,ℝ)` that are smooth functions of the matrix entries and have compact support. -/
def IsSmoothClass (f : SL2R → ℂ) : Prop :=
  ∃ F : (Fin 2 → Fin 2 → ℝ) → ℂ, ContDiff ℝ ∞ F ∧ (∀ g : SL2R, f g = F (entriesOf g)) ∧ HasCompactSupport f

/-- **Smooth approximation of a continuous compactly supported function by smooth compactly supported functions of the
matrix entries**, uniformly on `SL(2,ℝ)`. -/
theorem exists_smooth_approx (g : SL2R → ℂ) (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ 𝒦 : Set SL2R, IsCompact 𝒦 ∧ (∀ x : SL2R, x ∉ 𝒦 → g x = 0) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ F : (Fin 2 → Fin 2 → ℝ) → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
        (∀ x : SL2R, ‖F (entriesOf x) - g x‖ ≤ ε) ∧ ∀ x : SL2R, x ∉ 𝒦 → F (entriesOf x) = 0 := by
  -- the Tietze extension
  obtain ⟨G0, hG0⟩ := ContinuousMap.exists_extension isClosedEmbedding_entriesOf (⟨g, hg⟩ : C(SL2R, ℂ))
  have hG0' : ∀ x, G0 (entriesOf x) = g x := fun x => congrFun (congrArg DFunLike.coe hG0) x
  -- a ball containing the image of the support
  obtain ⟨R, hR⟩ := (hc.isCompact.image continuous_entriesOf).isBounded.subset_closedBall (0 : Fin 2 → Fin 2 → ℝ)
  set χ : ContDiffBump (0 : Fin 2 → Fin 2 → ℝ) :=
    ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩ with hχ
  set G : (Fin 2 → Fin 2 → ℝ) → ℂ := fun y => ((χ y : ℝ) : ℂ) * G0 y with hG
  have hGc : Continuous G :=
    (Complex.continuous_ofReal.comp χ.continuous).mul G0.continuous
  have hGsupp : tsupport G ⊆ closedBall (0 : Fin 2 → Fin 2 → ℝ) (max R 0 + 2) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    have h0 : y ∈ Function.support (χ : (Fin 2 → Fin 2 → ℝ) → ℝ) := by
      intro h0; apply hy; simp [hG, h0]
    have h1 : y ∈ tsupport (χ : (Fin 2 → Fin 2 → ℝ) → ℝ) := subset_tsupport _ h0
    rw [χ.tsupport_eq] at h1
    simpa [hχ] using h1
  have hGcs : HasCompactSupport G :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hGsupp
  have hGx : ∀ x : SL2R, G (entriesOf x) = g x := by
    intro x
    by_cases hx : x ∈ tsupport g
    · have hmem : entriesOf x ∈ closedBall (0 : Fin 2 → Fin 2 → ℝ) R := hR ⟨x, hx, rfl⟩
      have : χ (entriesOf x) = 1 := by
        refine χ.one_of_mem_closedBall ?_
        simp only [hχ, mem_closedBall_zero_iff] at hmem ⊢
        linarith [le_max_left R 0]
      simp only [hG, this, Complex.ofReal_one, one_mul, hG0']
    · have h0 : g x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hG, hG0', h0]
  have hGu : UniformContinuous G := hGcs.uniformContinuous_of_continuous hGc
  refine ⟨entriesOf ⁻¹' closedBall (0 : Fin 2 → Fin 2 → ℝ) (max R 0 + 3),
    isClosedEmbedding_entriesOf.isCompact_preimage (isCompact_closedBall _ _), fun x hx => ?_,
    fun ε hε => ?_⟩
  · by_contra hne
    apply hx
    have hmem : entriesOf x ∈ closedBall (0 : Fin 2 → Fin 2 → ℝ) R := hR ⟨x, subset_tsupport _ hne, rfl⟩
    simp only [Set.mem_preimage, mem_closedBall_zero_iff] at hmem ⊢
    linarith [le_max_left R 0]
  obtain ⟨H, hH, hHd⟩ := hGu.exists_contDiff_dist_le hε
  set χ2 : ContDiffBump (0 : Fin 2 → Fin 2 → ℝ) :=
    ⟨max R 0 + 2, max R 0 + 3, by positivity, by linarith⟩ with hχ2
  refine ⟨fun y => ((χ2 y : ℝ) : ℂ) * H y, ?_, ?_, fun x => ?_, fun x hx => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp χ2.contDiff).mul hH
  · refine (isCompact_closedBall (0 : Fin 2 → Fin 2 → ℝ) (max R 0 + 3)).of_isClosed_subset
      (isClosed_tsupport _) ?_
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    have h0 : y ∈ Function.support (χ2 : (Fin 2 → Fin 2 → ℝ) → ℝ) := by
      intro h0; apply hy; simp [h0]
    have h1 : y ∈ tsupport (χ2 : (Fin 2 → Fin 2 → ℝ) → ℝ) := subset_tsupport _ h0
    rw [χ2.tsupport_eq] at h1
    simpa [hχ2] using h1
  · rw [← hGx x]
    set y := entriesOf x with hy
    by_cases hyb : y ∈ closedBall (0 : Fin 2 → Fin 2 → ℝ) (max R 0 + 2)
    · have : χ2 y = 1 := χ2.one_of_mem_closedBall (by simpa [hχ2] using hyb)
      simp only [this, Complex.ofReal_one, one_mul]
      have := (hHd y).le
      rwa [dist_eq_norm] at this
    · have hGy : G y = 0 := by
        by_contra hne
        exact hyb (hGsupp (subset_tsupport _ hne))
      rw [hGy, sub_zero]
      have h1 : ‖H y‖ < ε := by
        have h3 := hHd y
        rwa [hGy, dist_zero_right] at h3
      have h2 : ‖((χ2 y : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg χ2.nonneg]; exact χ2.le_one
      calc ‖((χ2 y : ℝ) : ℂ) * H y‖ = ‖((χ2 y : ℝ) : ℂ)‖ * ‖H y‖ := norm_mul _ _
        _ ≤ 1 * ‖H y‖ := by gcongr
        _ ≤ ε := by linarith
  · have hd : χ2.rOut ≤ dist (entriesOf x) (0 : Fin 2 → Fin 2 → ℝ) := by
      simp only [Set.mem_preimage, mem_closedBall, not_le] at hx
      simpa [hχ2] using hx.le
    simp [χ2.zero_of_le_dist hd]

/-- **The smooth class is dense in `L²(SL(2,ℝ))`.** -/
theorem exists_smoothClass_approx (F : Lp ℂ 2 (haarR : Measure SL2R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : SL2R → ℂ) (hf : MemLp f 2 haarR), IsSmoothClass f ∧ ‖F - hf.toLp f‖ ≤ ε := by
  have hF := Lp.memLp F
  obtain ⟨g, hgc, hgnorm, hgcont, hgmem⟩ :=
    hF.exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by norm_num) (ε := ENNReal.ofReal (ε / 2))
      (by simp; positivity)
  obtain ⟨𝒦, hK, hg𝒦, happ⟩ := exists_smooth_approx g hgcont hgc
  set c : ℝ := (haarR 𝒦).toReal ^ ((1 : ℝ) / 2) with hcdef
  have hc0 : 0 ≤ c := by positivity
  set δ : ℝ := (ε / 2) / (c + 1) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨Fs, hFs, hFsc, hFsd, hFs0⟩ := happ δ hδpos
  set f : SL2R → ℂ := fun x => Fs (entriesOf x) with hf
  have hfcont : Continuous f := hFs.continuous.comp continuous_entriesOf
  have hfsupp : HasCompactSupport f := by
    have : f = Fs ∘ entriesOf := rfl
    rw [this]
    exact hFsc.comp_isClosedEmbedding isClosedEmbedding_entriesOf
  have hfmem : MemLp f 2 haarR := hfcont.memLp_of_hasCompactSupport hfsupp
  refine ⟨f, hfmem, ⟨Fs, hFs, fun x => rfl, hfsupp⟩, ?_⟩
  -- the distance between `g` and `f`
  have hK0 : MeasurableSet 𝒦 := hK.isClosed.measurableSet
  have hbd : ∀ x, ‖(g - f) x‖ ≤ 𝒦.indicator (fun _ => δ) x := by
    intro x
    by_cases hx : x ∈ 𝒦
    · rw [Set.indicator_of_mem hx, Pi.sub_apply, norm_sub_rev]; exact hFsd x
    · rw [Set.indicator_of_notMem hx, Pi.sub_apply]
      simp [hg𝒦 x hx, hf, hFs0 x hx]
  have hgf : eLpNorm (g - f) 2 haarR ≤ ENNReal.ofReal (ε / 2) := by
    calc eLpNorm (g - f) 2 haarR ≤ eLpNorm (𝒦.indicator fun _ => δ) 2 haarR := by
          exact eLpNorm_mono_ae_real (hgcont.sub hfcont).aestronglyMeasurable (Filter.Eventually.of_forall hbd)
      _ = ‖δ‖ₑ * haarR 𝒦 ^ ((1 : ℝ) / (2 : ℝ≥0∞).toReal) :=
          eLpNorm_indicator_const hK0.nullMeasurableSet (by norm_num) (by norm_num)
      _ ≤ ENNReal.ofReal (ε / 2) := by
          have hfin : haarR 𝒦 ≠ ⊤ := hK.measure_lt_top.ne
          have e1 : ‖δ‖ₑ = ENNReal.ofReal δ := Real.enorm_eq_ofReal hδpos.le
          have e2 : haarR 𝒦 ^ ((1 : ℝ) / (2 : ℝ≥0∞).toReal) = ENNReal.ofReal c := by
            rw [hcdef, ENNReal.toReal_ofNat, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
              (by norm_num), ENNReal.ofReal_toReal hfin]
          rw [e1, e2, ← ENNReal.ofReal_mul hδpos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
  -- the triangle inequality
  have hFg : ‖F - hgmem.toLp g‖ ≤ ε / 2 := by
    have : F - hgmem.toLp g = (hF.sub hgmem).toLp ((F : SL2R → ℂ) - g) := by
      rw [MemLp.toLp_sub hF hgmem, Lp.toLp_coeFn F hF]
    rw [this, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hgnorm
  have hgf' : ‖hgmem.toLp g - hfmem.toLp f‖ ≤ ε / 2 := by
    rw [← MemLp.toLp_sub hgmem hfmem, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hgf
  calc ‖F - hfmem.toLp f‖ = ‖(F - hgmem.toLp g) + (hgmem.toLp g - hfmem.toLp f)‖ := by
        congr 1; abel
    _ ≤ ‖F - hgmem.toLp g‖ + ‖hgmem.toLp g - hfmem.toLp f‖ := norm_add_le _ _
    _ ≤ ε := by linarith

end Lightlike.Lorentz.SL2RPlancherel
