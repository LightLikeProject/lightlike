import Lightlike.Poincare.ConeGeneratorL2

/-!
# The test wave functions are dense in `L²` of the light cone

The test functions `ConeTest` (`φ : ℝ³ → ℂ` of class `C¹` with compact support, whose topological support lies in
`|p| + p₃ > 0`) give wave functions `ψ(Q) = φ(q)` on the light cone, with `L²(ν)`-classes `ConeTest.toL2`. For every
measure `ν` on the light cone that is finite on compacts and invariant under `SL(2,ℂ)`, these classes are dense in
`L²(ν)` (`ConeTest.dense_toL2`, `ConeTest.span_toL2_dense`).

The proof has three steps. First, a continuous compactly supported function `g` on the cone is approximated by
`χ_c g`, where the cutoff `χ_c` vanishes on `P₀₀ ≤ c`: the difference is supported in `P₀₀ ≤ 2c` and bounded, and
the compact part of the half-line `P₀₀ = 0` is `ν`-null (`measure_alphaC_eq_zero`), so its `ν`-measure tends to
`0` with `c`. Second, `h = χ_c g` is transported to `ℝ³` by the continuous section `coneProj ∘ coneSpinor` of the
chart `coordV` over `|p| + p₃ > 0`, extended by zero; it is continuous with compact support `S` inside the open set
`|p| + p₃ > 0`. Third, `h` is mollified with a normed smooth bump function of small radius: the result is smooth, its
support stays in a fixed compact neighbourhood of `S` inside `|p| + p₃ > 0`, and it converges uniformly to the
transported `h`; the points of the cone over that neighbourhood form a compact set of finite measure, so uniform
convergence gives convergence in `L²(ν)`.

Supporting results for the Pauli–Lubanski operator of the massless representation on `L²`; no catalogue entry.
-/

open MeasureTheory Matrix Lightlike.Lorentz Filter Topology
open scoped ENNReal NNReal Convolution

namespace Lightlike.Poincare

noncomputable section

/-- The light cone is second countable (the matrices `Fin k → Fin k → ℂ` are). -/
local instance (k : ℕ) : SecondCountableTopology (Matrix (Fin k) (Fin k) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℂ))

/-! ## The chart `coordV` over the momenta with `|p| + p₃ > 0` -/

/-- The momenta off the closed negative `z`-half-axis: `|p| + p₃ > 0`. -/
abbrev coneOff : Set (Fin 3 → ℝ) := {v | 0 < spNorm v + v 2}

/-- The set of momenta with `|p| + p₃ > 0` is open. -/
lemma isOpen_coneOff : IsOpen coneOff :=
  isOpen_lt continuous_const (continuous_spNorm.add (continuous_apply 2))

/-- The spatial momentum of a point of the cone has `|p| + p₃ > 0` exactly when `P₀₀ > 0`. -/
lemma coordV_mem_coneOff_iff (Q : LightCone) : coordV Q.1 ∈ coneOff ↔ 0 < alphaC Q.1 := by
  rw [alphaC_eq_spNorm]
  exact Iff.rfl

/-- The spatial momentum of the cone point `w wᴴ` with `w = coneSpinor v` is `v`, for `|v| + v₃ > 0`: the section
`coneProj ∘ coneSpinor` is a right inverse of the chart `coordV`. -/
lemma coordV_coneProj_coneSpinor {v : Fin 3 → ℝ} (hv : 0 < spNorm v + v 2) :
    coordV (coneProj (coneSpinor v)).1 = v := by
  rw [coneProj_of_ne (coneSpinor_ne_zero hv)]
  have hs : 0 < Real.sqrt (spNorm v + v 2) := Real.sqrt_pos.2 hv
  have hss : Real.sqrt (spNorm v + v 2) * Real.sqrt (spNorm v + v 2) = spNorm v + v 2 :=
    Real.mul_self_sqrt hv.le
  have hsp : spNorm v ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    unfold spNorm
    rw [Real.sq_sqrt (by positivity)]
  have hsc : ((Real.sqrt (spNorm v + v 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have h10 : proj (coneSpinor v) 1 0 = (v 0 : ℂ) + Complex.I * (v 1 : ℂ) := by
    simp [proj, coneSpinor, Matrix.vecMulVec_apply]
    field_simp
  have h00 : proj (coneSpinor v) 0 0 = ((spNorm v + v 2 : ℝ) : ℂ) := by
    have e : proj (coneSpinor v) 0 0 =
        ((Real.sqrt (spNorm v + v 2) * Real.sqrt (spNorm v + v 2) : ℝ) : ℂ) := by
      simp [proj, coneSpinor, Matrix.vecMulVec_apply]
    rw [e, hss]
  have hz : ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) * starRingEnd ℂ ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) =
      (((v 0) ^ 2 + (v 1) ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [sq]
    · simp [sq]
      ring
  have h11 : proj (coneSpinor v) 1 1 = ((spNorm v - v 2 : ℝ) : ℂ) := by
    have hq : (((v 0) ^ 2 + (v 1) ^ 2 : ℝ)) / (spNorm v + v 2) = spNorm v - v 2 := by
      rw [div_eq_iff hv.ne']
      nlinarith [hsp]
    have e : proj (coneSpinor v) 1 1 =
        ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) * starRingEnd ℂ ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) /
          (((Real.sqrt (spNorm v + v 2) : ℝ) : ℂ) * ((Real.sqrt (spNorm v + v 2) : ℝ) : ℂ)) := by
      simp [proj, coneSpinor, Matrix.vecMulVec_apply]
      field_simp
    rw [e, hz, ← Complex.ofReal_mul, hss, ← Complex.ofReal_div, hq]
  funext i
  fin_cases i
  · simp [coordV, h10]
  · simp [coordV, h10]
  · simp [coordV, h00, h11]

/-- The extension by zero to `ℝ³` of a function on the cone, transported by the section `coneProj ∘ coneSpinor` over
`|p| + p₃ > 0`. -/
def coneExtend (h : LightCone → ℂ) (v : Fin 3 → ℝ) : ℂ :=
  if 0 < spNorm v + v 2 then h (coneProj (coneSpinor v)) else 0

/-- Over `|p| + p₃ > 0` the extension is the function composed with the section. -/
lemma coneExtend_eq (h : LightCone → ℂ) {v : Fin 3 → ℝ} (hv : v ∈ coneOff) :
    coneExtend h v = h (coneProj (coneSpinor v)) := by
  simp [coneExtend, show 0 < spNorm v + v 2 from hv]

/-- The extension vanishes off `|p| + p₃ > 0`. -/
lemma coneExtend_eq_zero (h : LightCone → ℂ) {v : Fin 3 → ℝ} (hv : v ∉ coneOff) : coneExtend h v = 0 := by
  simp [coneExtend, show ¬ (0 < spNorm v + v 2) from hv]

/-- The extension of a function on the cone, evaluated at the spatial momentum of a cone point, is the function
there, if the function vanishes where `P₀₀ ≤ 0`. -/
lemma coneExtend_coordV {h : LightCone → ℂ} (hh : ∀ Q, h Q ≠ 0 → 0 < alphaC Q.1) (Q : LightCone) :
    coneExtend h (coordV Q.1) = h Q := by
  by_cases hQ : 0 < alphaC Q.1
  · rw [coneExtend_eq h ((coordV_mem_coneOff_iff Q).2 hQ), coneProj_coneSpinor Q hQ]
  · have hmem : coordV Q.1 ∉ coneOff := fun hm => hQ ((coordV_mem_coneOff_iff Q).1 hm)
    rw [coneExtend_eq_zero h hmem]
    by_contra hne
    exact hQ (hh Q fun h0 => hne h0.symm)

/-- The extension of a continuous function on the cone is continuous on `|p| + p₃ > 0`. -/
lemma continuousOn_coneExtend {h : LightCone → ℂ} (hc : Continuous h) : ContinuousOn (coneExtend h) coneOff := by
  have : ContinuousOn (fun v => h (coneProj (coneSpinor v))) coneOff :=
    hc.comp_continuousOn
      (continuousOn_coneProj.comp continuousOn_coneSpinor (fun v hv => coneSpinor_ne_zero hv))
  exact this.congr (fun v hv => coneExtend_eq h hv)

/-- The extension of a continuous function on the cone is continuous, if it is supported in a compact set `S` of
`|p| + p₃ > 0`. -/
lemma continuous_coneExtend {h : LightCone → ℂ} (hc : Continuous h) {S : Set (Fin 3 → ℝ)} (hS : IsClosed S)
    (hSU : S ⊆ coneOff) (hsupp : ∀ v, coneExtend h v ≠ 0 → v ∈ S) : Continuous (coneExtend h) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v ∈ coneOff
  · exact (continuousOn_coneExtend hc).continuousAt (isOpen_coneOff.mem_nhds hv)
  · have hvS : v ∉ S := fun hm => hv (hSU hm)
    have hev : coneExtend h =ᶠ[𝓝 v] fun _ => (0 : ℂ) := by
      filter_upwards [hS.isOpen_compl.mem_nhds hvS] with w hw
      by_contra hne
      exact hw (hsupp w hne)
    exact continuousAt_const.congr hev.symm

/-- The points of the cone whose spatial momentum lies in a compact subset `T` of `|p| + p₃ > 0` form a compact
set. -/
lemma isCompact_preimage_coordV {T : Set (Fin 3 → ℝ)} (hT : IsCompact T) (hTU : T ⊆ coneOff) :
    IsCompact {Q : LightCone | coordV Q.1 ∈ T} := by
  have hcont : ContinuousOn (fun v => coneProj (coneSpinor v)) T :=
    continuousOn_coneProj.comp (continuousOn_coneSpinor.mono hTU) (fun v hv => coneSpinor_ne_zero (hTU hv))
  refine (hT.image_of_continuousOn hcont).of_isClosed_subset
    (hT.isClosed.preimage (continuous_coordV.comp continuous_subtype_val)) ?_
  intro Q hQ
  exact ⟨coordV Q.1, hQ, coneProj_coneSpinor Q ((coordV_mem_coneOff_iff Q).1 (hTU hQ))⟩

/-! ## Smooth approximation by mollification -/

/-- **Smooth approximation with controlled support**: a continuous compactly supported `φ₀ : ℝ³ → ℂ` supported in
`S` is uniformly within `η` of a `C¹` compactly supported function whose topological support lies in the closed
`r₀`-neighbourhood of `S`. -/
lemma exists_smooth_close {φ₀ : (Fin 3 → ℝ) → ℂ} (hc : Continuous φ₀) (hcs : HasCompactSupport φ₀)
    {S : Set (Fin 3 → ℝ)} (hsupp : Function.support φ₀ ⊆ S) {r₀ : ℝ} (hr₀ : 0 < r₀) {η : ℝ} (hη : 0 < η) :
    ∃ φ : (Fin 3 → ℝ) → ℂ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Metric.cthickening r₀ S ∧
      ∀ v, ‖φ v - φ₀ v‖ ≤ η := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1 (hcs.uniformContinuous_of_continuous hc) η hη
  have hrpos : 0 < min r₀ δ := lt_min hr₀ hδ
  let b : ContDiffBump (0 : Fin 3 → ℝ) := ⟨min r₀ δ / 2, min r₀ δ, half_pos hrpos, half_lt_self hrpos⟩
  have hb : b.rOut = min r₀ δ := rfl
  refine ⟨(b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ₀), ?_, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ₀) :=
      b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed hc.locallyIntegrable
    exact h1.of_le (by exact_mod_cast le_top)
  · exact HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ) b.hasCompactSupport_normed hcs
  · refine closure_minimal ?_ Metric.isClosed_cthickening
    intro x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Set.mem_add.1 (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx)
    rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at ha
    refine Metric.cthickening_mono (min_le_left r₀ δ) S ?_
    refine Metric.mem_cthickening_of_dist_le (a + y) y _ S (hsupp hy) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact (hb ▸ ha).le
  · intro v
    rw [← dist_eq_norm]
    refine b.dist_normed_convolution_le (μ := volume) hc.aestronglyMeasurable (fun x hx => ?_)
    rw [Metric.mem_ball] at hx
    exact (hδ' (hx.trans_le (hb ▸ min_le_right r₀ δ))).le

/-! ## The cutoff off the half-line `P₀₀ = 0` -/

/-- The cutoff in `P₀₀`: `0` where `P₀₀ ≤ c` and `1` where `P₀₀ ≥ 2c`. -/
def coneCut (c : ℝ) (Q : LightCone) : ℝ := min 1 (max 0 (alphaC Q.1 / c - 1))

/-- The cutoff is continuous. -/
lemma continuous_coneCut (c : ℝ) : Continuous (coneCut c) := by
  unfold coneCut
  exact continuous_const.min (continuous_const.max ((continuous_alphaC_cone.div_const c).sub continuous_const))

/-- The cutoff is nonnegative. -/
lemma coneCut_nonneg (c : ℝ) (Q : LightCone) : 0 ≤ coneCut c Q :=
  le_min zero_le_one (le_max_left _ _)

/-- The cutoff is at most `1`. -/
lemma coneCut_le_one (c : ℝ) (Q : LightCone) : coneCut c Q ≤ 1 := min_le_left _ _

/-- Where the cutoff is nonzero, `P₀₀ > c`. -/
lemma lt_alphaC_of_coneCut_ne_zero {c : ℝ} (hc : 0 < c) {Q : LightCone} (h : coneCut c Q ≠ 0) :
    c < alphaC Q.1 := by
  by_contra hle'
  have hle : alphaC Q.1 ≤ c := not_lt.1 hle'
  apply h
  have h1 : alphaC Q.1 / c ≤ 1 := by
    rw [div_le_iff₀ hc]
    linarith
  have h2 : alphaC Q.1 / c - 1 ≤ 0 := by linarith
  unfold coneCut
  rw [max_eq_left h2]
  exact min_eq_right zero_le_one

/-- Where the cutoff is not `1`, `P₀₀ < 2c`. -/
lemma alphaC_lt_of_coneCut_ne_one {c : ℝ} (hc : 0 < c) {Q : LightCone} (h : coneCut c Q ≠ 1) :
    alphaC Q.1 < 2 * c := by
  by_contra hle'
  have hle : 2 * c ≤ alphaC Q.1 := not_lt.1 hle'
  apply h
  have h1 : 2 ≤ alphaC Q.1 / c := by
    rw [le_div_iff₀ hc]
    linarith
  have h2 : 1 ≤ alphaC Q.1 / c - 1 := by linarith
  unfold coneCut
  rw [max_eq_right (by linarith)]
  exact min_eq_left h2

/-- The cutoff `χ_c g` of a function `g` on the cone. -/
def coneCutoff (c : ℝ) (g : LightCone → ℂ) : LightCone → ℂ := fun Q => (coneCut c Q : ℂ) * g Q

/-- The cutoff of a continuous function is continuous. -/
lemma continuous_coneCutoff (c : ℝ) {g : LightCone → ℂ} (hg : Continuous g) : Continuous (coneCutoff c g) :=
  (Complex.continuous_ofReal.comp (continuous_coneCut c)).mul hg

/-- The cutoff of a compactly supported function has compact support. -/
lemma hasCompactSupport_coneCutoff (c : ℝ) {g : LightCone → ℂ} (hg : HasCompactSupport g) :
    HasCompactSupport (coneCutoff c g) :=
  HasCompactSupport.intro hg fun Q hQ => by
    simp [coneCutoff, image_eq_zero_of_notMem_tsupport hQ]

/-- The cutoff of a function vanishes where `P₀₀ ≤ c`. -/
lemma coneCutoff_ne_zero {c : ℝ} (hc : 0 < c) {g : LightCone → ℂ} {Q : LightCone} (h : coneCutoff c g Q ≠ 0) :
    c < alphaC Q.1 :=
  lt_alphaC_of_coneCut_ne_zero hc fun h0 => h (by simp [coneCutoff, h0])

/-- The difference of a function and its cutoff is `(1 - χ_c) g`. -/
lemma sub_coneCutoff_apply (c : ℝ) (g : LightCone → ℂ) (Q : LightCone) :
    (g - coneCutoff c g) Q = ((1 - coneCut c Q : ℝ) : ℂ) * g Q := by
  simp only [Pi.sub_apply, coneCutoff]
  push_cast
  ring

/-- The difference of a function and its cutoff is pointwise at most the function. -/
lemma norm_sub_coneCutoff_le {c : ℝ} (g : LightCone → ℂ) (Q : LightCone) : ‖(g - coneCutoff c g) Q‖ ≤ ‖g Q‖ := by
  rw [sub_coneCutoff_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h0 := coneCut_nonneg c Q
  have h1 := coneCut_le_one c Q
  rw [abs_of_nonneg (by linarith)]
  nlinarith [norm_nonneg (g Q)]

/-- The difference of a function and its cutoff is supported where `g ≠ 0` and `P₀₀ < 2c`. -/
lemma support_sub_coneCutoff {c : ℝ} (hc : 0 < c) (g : LightCone → ℂ) :
    Function.support (g - coneCutoff c g) ⊆ tsupport g ∩ {Q | alphaC Q.1 < 2 * c} := by
  intro Q hQ
  rw [Function.mem_support, sub_coneCutoff_apply] at hQ
  have hg0 : g Q ≠ 0 := fun h0 => hQ (by rw [h0, mul_zero])
  have hχ : coneCut c Q ≠ 1 := fun h1 => hQ (by rw [h1]; simp)
  exact ⟨subset_tsupport g hg0, alphaC_lt_of_coneCut_ne_one hc hχ⟩

/-! ## Estimates in `L²` -/

/-- A function supported in a set of finite measure and bounded by `B` has `L²`-norm at most `ν(W)^{1/2} B`. -/
lemma eLpNorm_le_of_bound {ν : Measure LightCone} {u : LightCone → ℂ} (hu : AEStronglyMeasurable u ν)
    {W : Set LightCone} (hW : ν W ≠ ∞) (hsupp : Function.support u ⊆ W) {B : ℝ} (hB : ∀ Q, ‖u Q‖ ≤ B) :
    eLpNorm u 2 ν ≤ ν W ^ ((2 : ℝ)⁻¹) * ENNReal.ofReal B := by
  rw [← eLpNorm_restrict_eq_of_support_subset hu hsupp]
  have : IsFiniteMeasure (ν.restrict W) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hW⟩
  have := eLpNorm_le_of_ae_bound (μ := ν.restrict W) (p := 2) hu.restrict (ae_of_all _ hB)
  simpa [Measure.restrict_apply_univ] using this

/-- If the finite quantity `m` is given, a small enough `η > 0` makes `m^{1/2} η` smaller than any `δ > 0`. -/
lemma exists_pos_mul_lt {m δ : ℝ≥0∞} (hm : m ≠ ∞) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ m ^ ((2 : ℝ)⁻¹) * ENNReal.ofReal η < δ := by
  obtain ⟨n, hn, h⟩ :=
    ENNReal.exists_nnreal_pos_mul_lt (ENNReal.rpow_ne_top_of_nonneg (y := (2 : ℝ)⁻¹) (by norm_num) hm) hδ.ne'
  refine ⟨n, by exact_mod_cast hn, ?_⟩
  rw [ENNReal.ofReal_coe_nnreal, mul_comm]
  exact h

/-- The distance of two elements of `L²` given by functions is the `L²`-norm of the difference. -/
lemma dist_toLp_lt {ν : Measure LightCone} {u v : LightCone → ℂ} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) {ε : ℝ}
    (h : eLpNorm (u - v) 2 ν < ENNReal.ofReal ε) : dist (hu.toLp u) (hv.toLp v) < ε := by
  rw [Lp.dist_def]
  have he : eLpNorm (⇑(hu.toLp u) - ⇑(hv.toLp v)) 2 ν = eLpNorm (u - v) 2 ν :=
    eLpNorm_congr_ae (hu.coeFn_toLp.sub hv.coeFn_toLp)
  rw [he]
  exact ENNReal.toReal_lt_of_lt_ofReal h

/-- **The cutoff approximates in `L²`**: for a continuous compactly supported `g` and every `δ > 0` there is `c > 0`
with `‖g - χ_c g‖_{L²(ν)} < δ`, for every invariant measure `ν` finite on compacts. -/
lemma exists_cutoff {ν : Measure LightCone} [IsFiniteMeasureOnCompacts ν] [SFinite ν]
    (hν : ∀ A : SL2C, MeasurePreserving (fun Q : LightCone => A • Q) ν ν)
    {g : LightCone → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ eLpNorm (g - coneCutoff c g) 2 ν < δ := by
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hgc
  let s : ℕ → Set LightCone := fun N => tsupport g ∩ {Q | alphaC Q.1 ≤ 2 * (1 / ((N : ℝ) + 1))}
  have hsm : ∀ N, MeasurableSet (s N) := fun N =>
    ((isClosed_tsupport g).inter (isClosed_le continuous_alphaC_cone continuous_const)).measurableSet
  have hanti : Antitone s := by
    intro N M hNM Q hQ
    have h2 : alphaC Q.1 ≤ 2 * (1 / ((M : ℝ) + 1)) := hQ.2
    have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
    have h3 : alphaC Q.1 ≤ 2 * (1 / ((N : ℝ) + 1)) := by
      refine le_trans h2 ?_
      gcongr
    exact ⟨hQ.1, h3⟩
  have hfin : ∀ N, ν (s N) ≠ ∞ := fun N =>
    ne_top_of_le_ne_top hgc.isCompact.measure_lt_top.ne (measure_mono Set.inter_subset_left)
  have hlim := tendsto_measure_iInter_atTop (μ := ν) (fun N => (hsm N).nullMeasurableSet) hanti ⟨0, hfin 0⟩
  have hnull : ν (⋂ N, s N) = 0 := by
    refine measure_mono_null ?_ (measure_alphaC_eq_zero hν)
    intro Q hQ
    have hle : ∀ N : ℕ, alphaC Q.1 ≤ 2 * (1 / ((N : ℝ) + 1)) := fun N => (Set.mem_iInter.1 hQ N).2
    have ht : Tendsto (fun N : ℕ => 2 * (1 / ((N : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2
    have h0 : alphaC Q.1 ≤ 2 * 0 := ge_of_tendsto' ht hle
    exact le_antisymm (by linarith) (cone_alpha_nonneg Q.2)
  rw [hnull] at hlim
  have h2 : Tendsto (fun N => ν (s N) ^ ((2 : ℝ)⁻¹) * ENNReal.ofReal B) atTop
      (𝓝 ((0 : ℝ≥0∞) ^ ((2 : ℝ)⁻¹) * ENNReal.ofReal B)) :=
    ENNReal.Tendsto.mul_const ((ENNReal.continuous_rpow_const.tendsto 0).comp hlim)
      (Or.inr ENNReal.ofReal_ne_top)
  rw [ENNReal.zero_rpow_of_pos (by norm_num), zero_mul] at h2
  obtain ⟨N, hN⟩ := (h2.eventually (gt_mem_nhds hδ)).exists
  have hc : 0 < 1 / ((N : ℝ) + 1) := by positivity
  refine ⟨1 / ((N : ℝ) + 1), hc, lt_of_le_of_lt ?_ hN⟩
  refine eLpNorm_le_of_bound ((hg.sub (continuous_coneCutoff _ hg)).aestronglyMeasurable) (hfin N) ?_
    (fun Q => (norm_sub_coneCutoff_le g Q).trans (hB Q))
  intro Q hQ
  have h2 : alphaC Q.1 < 2 * (1 / ((N : ℝ) + 1)) := (support_sub_coneCutoff hc g hQ).2
  have h3 : alphaC Q.1 ≤ 2 * (1 / ((N : ℝ) + 1)) := h2.le
  exact ⟨(support_sub_coneCutoff hc g hQ).1, h3⟩

/-- **A test wave function approximates a cut-off continuous function in `L²`**: if `h` is continuous with compact
support and vanishes where `P₀₀ ≤ c > 0`, then for every `δ > 0` there is a test function `F` with
`‖ψ_F - h‖_{L²(ν)} < δ`, for every measure `ν` finite on compacts. -/
lemma exists_cone_test_close {ν : Measure LightCone} [IsFiniteMeasureOnCompacts ν] {h : LightCone → ℂ}
    (hc : Continuous h) (hcs : HasCompactSupport h) {c : ℝ} (hc0 : 0 < c)
    (hh : ∀ Q, h Q ≠ 0 → c < alphaC Q.1) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ F : ConeTest, eLpNorm (F.ψ - h) 2 ν < δ := by
  have hK : IsCompact (tsupport h) := hcs
  have hKc : ∀ Q ∈ tsupport h, c ≤ alphaC Q.1 := fun Q hQ =>
    closure_minimal (s := Function.support h) (t := {Q : LightCone | c ≤ alphaC Q.1})
      (fun Q hQ => (hh Q hQ).le) (isClosed_le continuous_const continuous_alphaC_cone) hQ
  have hh' : ∀ Q, h Q ≠ 0 → 0 < alphaC Q.1 := fun Q hQ => hc0.trans (hh Q hQ)
  set S : Set (Fin 3 → ℝ) := (fun Q : LightCone => coordV Q.1) '' tsupport h with hSdef
  have hS : IsCompact S := hK.image (continuous_coordV.comp continuous_subtype_val)
  have hSU : S ⊆ coneOff := by
    rintro _ ⟨Q, hQ, rfl⟩
    exact (coordV_mem_coneOff_iff Q).2 (lt_of_lt_of_le hc0 (hKc Q hQ))
  have hext : ∀ Q : LightCone, coneExtend h (coordV Q.1) = h Q := coneExtend_coordV hh'
  have hsupp : ∀ v, coneExtend h v ≠ 0 → v ∈ S := by
    intro v hv
    have hvU : v ∈ coneOff := by
      by_contra hn
      exact hv (coneExtend_eq_zero h hn)
    rw [coneExtend_eq h hvU] at hv
    refine ⟨coneProj (coneSpinor v), subset_tsupport h hv, ?_⟩
    exact coordV_coneProj_coneSpinor hvU
  have hφ₀c : Continuous (coneExtend h) := continuous_coneExtend hc hS.isClosed hSU hsupp
  have hφ₀s : HasCompactSupport (coneExtend h) :=
    HasCompactSupport.intro hS fun v hv => by
      by_contra hne
      exact hv (hsupp v hne)
  obtain ⟨r₀, hr₀, hT⟩ := hS.exists_cthickening_subset_open isOpen_coneOff hSU
  have hTc : IsCompact (Metric.cthickening r₀ S) := hS.cthickening
  have hW : IsCompact {Q : LightCone | coordV Q.1 ∈ Metric.cthickening r₀ S} :=
    isCompact_preimage_coordV hTc hT
  obtain ⟨η, hη, hηδ⟩ := exists_pos_mul_lt (hW.measure_lt_top (μ := ν)).ne hδ
  obtain ⟨φ, hφd, hφs, hφt, hφη⟩ := exists_smooth_close hφ₀c hφ₀s (fun v hv => hsupp v hv) hr₀ hη
  refine ⟨⟨φ, hφd, hφs, fun v hv => hT (hφt hv)⟩, ?_⟩
  refine lt_of_le_of_lt (eLpNorm_le_of_bound (W := {Q : LightCone | coordV Q.1 ∈ Metric.cthickening r₀ S})
    ((ConeTest.continuous_ψ ⟨φ, hφd, hφs, fun v hv => hT (hφt hv)⟩).sub hc).aestronglyMeasurable
    (hW.measure_lt_top (μ := ν)).ne ?_ (B := η) ?_) hηδ
  · intro Q hQ
    by_contra hQW
    apply hQ
    have h1 : φ (coordV Q.1) = 0 := image_eq_zero_of_notMem_tsupport fun hm => hQW (hφt hm)
    have h2 : h Q = 0 := by
      rw [← hext Q]
      by_contra hne
      exact hQW (Metric.self_subset_cthickening S (hsupp _ hne))
    simp [ConeTest.ψ, h1, h2]
  · intro Q
    have h3 := hφη (coordV Q.1)
    rw [hext Q] at h3
    simpa [ConeTest.ψ] using h3

/-! ## Density -/

namespace ConeTest

variable {ν : Measure LightCone}

/-- **The test wave functions approximate every element of `L²(ν)`**: for every measure `ν` on the light cone that is
finite on compacts and invariant under `SL(2,ℂ)`, and every `f ∈ L²(ν)`, `ε > 0`, there is a test function with
`‖f - [ψ]‖_{L²(ν)} < ε`. -/
theorem dense_toL2 [IsFiniteMeasureOnCompacts ν]
    (hν : ∀ A : SL2C, MeasurePreserving (fun Q : LightCone => A • Q) ν ν) (f : Lp ℂ 2 ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ConeTest, dist f (F.toL2 ν) < ε := by
  have : SFinite ν := inferInstance
  have hε3 : 0 < ε / 3 := by positivity
  have hδ : 0 < ENNReal.ofReal (ε / 3) := ENNReal.ofReal_pos.2 hε3
  obtain ⟨g, hgc, hgs, hgm, hfg⟩ := exists_continuous_close_cone f hε3
  obtain ⟨c, hc, hcut⟩ := exists_cutoff hν hgc hgs hδ
  have hhc : Continuous (coneCutoff c g) := continuous_coneCutoff c hgc
  have hhs : HasCompactSupport (coneCutoff c g) := hasCompactSupport_coneCutoff c hgs
  have hhm : MemLp (coneCutoff c g) 2 ν := hhc.memLp_of_hasCompactSupport hhs
  obtain ⟨F, hF⟩ := exists_cone_test_close (ν := ν) hhc hhs hc (fun Q hQ => coneCutoff_ne_zero hc hQ) hδ
  refine ⟨F, ?_⟩
  have h1 : dist (hgm.toLp g) (hhm.toLp (coneCutoff c g)) < ε / 3 := dist_toLp_lt hgm hhm hcut
  have h2 : dist (F.toL2 ν) (hhm.toLp (coneCutoff c g)) < ε / 3 :=
    dist_toLp_lt (F.continuous_ψ.memLp_of_hasCompactSupport F.hasCompactSupport_ψ) hhm hF
  calc dist f (F.toL2 ν)
      ≤ dist f (hgm.toLp g) + dist (hgm.toLp g) (hhm.toLp (coneCutoff c g)) +
          dist (hhm.toLp (coneCutoff c g)) (F.toL2 ν) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [dist_comm (hhm.toLp (coneCutoff c g)) (F.toL2 ν)]
        linarith
    _ = ε := by ring

/-- The `L²`-classes of the test wave functions are dense in `L²(ν)`. -/
theorem dense_range_toL2 [IsFiniteMeasureOnCompacts ν]
    (hν : ∀ A : SL2C, MeasurePreserving (fun Q : LightCone => A • Q) ν ν) :
    Dense (Set.range fun F : ConeTest => F.toL2 ν) := by
  rw [Metric.dense_iff]
  intro f r hr
  obtain ⟨F, hF⟩ := dense_toL2 hν f hr
  exact ⟨F.toL2 ν, Metric.mem_ball'.2 hF, F, rfl⟩

/-- **The span of the `L²`-classes of the test wave functions is dense**: its topological closure is all of
`L²(ν)`. -/
theorem span_toL2_dense [IsFiniteMeasureOnCompacts ν]
    (hν : ∀ A : SL2C, MeasurePreserving (fun Q : LightCone => A • Q) ν ν) :
    (Submodule.span ℂ (Set.range fun F : ConeTest => F.toL2 ν)).topologicalClosure = ⊤ := by
  exact Submodule.dense_iff_topologicalClosure_eq_top.1 ((dense_range_toL2 hν).mono Submodule.subset_span)

end ConeTest

end

end Lightlike.Poincare
