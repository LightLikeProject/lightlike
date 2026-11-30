import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldParametrixBounds

/-!
# The delta property of the manifold parametrix

For the manifold parametrix `H(t, x, y) = Σ_i φ_i(y) H_i(t, κ_i y, κ_i x)` and a continuous `f` on the compact
Riemannian manifold `M`, `∫_M H(t, x, y) f(x) dvol(x) → f(y)` as `t → 0⁺`, uniformly in `y`
(`Lightlike.ParametrixAtlas.tendsto_integral_left`). In the chart of the `i`-th term the integral is
`φ_i(y) ∫ H_i(t, κ_i y, w) G_i(w) dw` (`Lightlike.ParametrixAtlas.integral_term_mul_left`) with
`G_i = χ_i · √det g_i · f ∘ κ_i⁻¹`, `χ_i` a cutoff that is `1` where `H_i(t, κ_i y, ·)` lives. The chart delta property
(`Lightlike.ParametrixAtlas.delta`) gives the limit `φ_i(y) f(y)`, and `Σ_i φ_i = 1`.
-/

open Set Filter Metric MeasureTheory Manifold
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]

/-- **The `i`-th term of the first-slot integral in its chart**: for `y` in the support of `φ_i` and `G` equal to
`√det g_i · f ∘ κ_i⁻¹` on the closed chart ball of radius `r_i − ρ_i`,
`∫_M term_i(t, x, y) f(x) dvol(x) = φ_i(y) ∫ H_i(t, κ_i y, w) G(w) dw`. -/
theorem integral_term_mul_left (i : A.ι) {t : ℝ} (ht : 0 < t) {y : M} (hy : y ∈ tsupport (A.φ i))
    {f : M → ℝ} (hf : Continuous f) {G : (Fin n → ℝ) → ℝ}
    (hG : ∀ w ∈ closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.r i - A.ρ i),
      G w = (NondegMetric.ofRiemannian hR).volDensity (A.z i) w *
        f ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm w)) :
    ∫ x, A.term i t x y * f x ∂(NondegMetric.ofRiemannian hR).volumeMeasure =
      A.φ i y * ∫ w, A.H i t (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) y) w * G w := by
  set g := NondegMetric.ofRiemannian hR with hgdef
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  set c := κ (A.z i) with hc
  have h := A.isChartParametrix i
  have hρr := A.ρ_lt_r i
  have hyρ' : ‖κ y - c‖ < A.ρ i := by
    have := (A.subordinate i hy).2
    rw [mem_preimage, mem_ball, dist_eq_norm] at this; exact this
  set B := closedBall c (A.r i - A.ρ i) with hB
  have hBsub : B ⊆ κ.target := fun p hp => A.mem_target_of_lt i (by
    rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_pos i])
  set C := κ.symm '' B with hC
  have hCc : IsCompact C := (isCompact_closedBall c _).image_of_continuousOn
    ((continuousOn_extChartAt_symm (A.z i)).mono hBsub)
  have hCs : C ⊆ κ.source := by rintro _ ⟨p, hp, rfl⟩; exact κ.map_target (hBsub hp)
  have hκC : κ '' C = B := κ.image_symm_image_of_subset_target hBsub
  -- the support of `H_i(t, κ y, ·)` is in `B`
  have hHsupp : ∀ w, w ∉ B → A.H i t (κ y) w = 0 := by
    intro w hw
    rw [h.H_eq]
    have hθ0 : A.θ i (w - κ y) = 0 := image_eq_zero_of_notMem_tsupport fun hs => by
      have h1 := A.θ_support i hs
      rw [mem_closedBall, dist_zero_right] at h1
      apply hw
      rw [mem_closedBall, dist_eq_norm]
      have := norm_sub_le_norm_sub_add_norm_sub w (κ y) c
      linarith
    rw [hθ0, zero_mul]
  have hcont : Continuous fun x => A.term i t x y * f x :=
    ((A.contMDiff_term_left i ht y).continuous).mul hf
  have hoff : ∀ x, x ∉ C → A.term i t x y * f x = 0 := by
    intro x hxC
    by_cases hx : x ∈ κ.source
    · have hterm : A.term i t x y = A.φ i y * A.H i t (κ y) (κ x) := by
        simp only [term]; exact ite_eq_left_of_eq_true _ _ (eq_true hx)
      rw [hterm, hHsupp (κ x) fun hB' => hxC ⟨κ x, hB', κ.left_inv hx⟩]; ring
    · simp only [term]; rw [ite_eq_right_of_eq_false _ _ (eq_false hx), zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    g.setIntegral_volumeMeasure_chart (A.z i) hCc.isClosed.measurableSet hCs _ hcont.aestronglyMeasurable, hκC,
    ← integral_const_mul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) (f := fun w => A.φ i y * (A.H i t (κ y) w * G w))
      (fun w hw => by rw [hHsupp w hw, zero_mul, mul_zero])]
  refine setIntegral_congr_fun measurableSet_closedBall fun w hw => ?_
  have hws := κ.map_target (hBsub hw)
  have hterm : A.term i t (κ.symm w) y = A.φ i y * A.H i t (κ y) w := by
    simp only [term]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hws), κ.right_inv (hBsub hw)]
  rw [hterm, hG w hw]
  ring

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- `2ρ_i ≤ r_i`. -/
theorem two_ρ_le_r (i : A.ι) : 2 * A.ρ i ≤ A.r i := by
  have h := A.isChartParametrix i
  have h0 : (0 : Fin n → ℝ) ∈ tsupport (A.θ i) := subset_tsupport _ (by
    rw [Function.mem_support, h.θ_one 0 (by simpa using half_pos h.r_pos)]; exact one_ne_zero)
  have := A.θ_support i h0
  rw [mem_closedBall, dist_self] at this
  linarith

/-- **The density in the chart**, cut off near the chart ball: a bounded uniformly continuous `G_i` equal to
`√det g_i · f ∘ κ_i⁻¹` on the closed chart ball of radius `r_i − ρ_i`. -/
theorem exists_chartDensity (i : A.ι) {f : M → ℝ} (hf : Continuous f) :
    ∃ G : (Fin n → ℝ) → ℝ, (∃ B, ∀ w, |G w| ≤ B) ∧ UniformContinuous G ∧
      ∀ w ∈ closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.r i - A.ρ i),
        G w = (NondegMetric.ofRiemannian hR).volDensity (A.z i) w *
          f ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm w) := by
  set g := NondegMetric.ofRiemannian hR with hgdef
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  set c := κ (A.z i) with hc
  have hρ := A.ρ_pos i
  have hρr := A.ρ_lt_r i
  obtain ⟨χ, hχ, hχs, W, hWo, hKW, hχ1, hχr⟩ := exists_cutoff_of_isOpen (isOpen_ball (x := c) (ε := A.r i - A.ρ i / 2))
    (isCompact_closedBall c (A.r i - A.ρ i)) (closedBall_subset_ball (by linarith))
  have hball : ball c (A.r i - A.ρ i / 2) ⊆ κ.target := fun p hp => A.mem_target_of_lt i (by
    rw [mem_ball, dist_eq_norm] at hp; linarith)
  set G : (Fin n → ℝ) → ℝ := fun w => χ w * (g.volDensity (A.z i) w * f (κ.symm w)) with hG
  have hGc : Continuous G := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w ∈ tsupport χ
    · have hwt := hball (hχs hw)
      have h1 : ContinuousAt (g.volDensity (A.z i)) w :=
        (g.continuousOn_volDensity (A.z i)).continuousAt ((isOpen_extChartAt_target (A.z i)).mem_nhds hwt)
      have h2 : ContinuousAt (fun w => f (κ.symm w)) w :=
        hf.continuousAt.comp (continuousAt_extChartAt_symm'' hwt)
      exact hχ.continuous.continuousAt.mul (h1.mul h2)
    · have h0 : ∀ᶠ w' in 𝓝 w, χ w' = 0 := notMem_tsupport_iff_eventuallyEq.mp hw
      exact (continuousAt_const (y := (0 : ℝ))).congr (h0.mono fun w' hw' => by simp only [hG, hw', zero_mul])
  have hχc : HasCompactSupport χ := (isCompact_closedBall c (A.r i - A.ρ i / 2)).of_isClosed_subset
    (isClosed_tsupport χ) (hχs.trans ball_subset_closedBall)
  have hGcs : HasCompactSupport G := hχc.mul_right
  obtain ⟨B, hB⟩ := hGc.bounded_above_of_compact_support hGcs
  refine ⟨G, ⟨B, fun w => by simpa [Real.norm_eq_abs] using hB w⟩, hGcs.uniformContinuous_of_continuous hGc,
    fun w hw => ?_⟩
  simp only [hG, hχ1 w (hKW hw), one_mul]

/-- A positive lower bound for finitely many positive numbers. -/
theorem exists_pos_le_finite {ι : Type*} [Fintype ι] (T : ι → ℝ) (hT : ∀ i, 0 < T i) :
    ∃ t₀ > 0, ∀ i, t₀ ≤ T i := by
  have hS : 0 ≤ ∑ i, 1 / T i := Finset.sum_nonneg fun i _ => (one_div_pos.2 (hT i)).le
  refine ⟨1 / (1 + ∑ i, 1 / T i), by positivity, fun i => ?_⟩
  have h1 : 1 / T i ≤ ∑ j, 1 / T j :=
    Finset.single_le_sum (f := fun j => 1 / T j) (fun j _ => (one_div_pos.2 (hT j)).le) (Finset.mem_univ i)
  rw [div_le_iff₀ (by positivity)]
  have hTi := hT i
  have : 1 ≤ T i * (1 + ∑ j, 1 / T j) := by
    have h2 : T i * (1 / T i) = 1 := by field_simp
    nlinarith
  linarith

/-- **The delta property of the manifold parametrix in the first slot**: for continuous `f`,
`∫_M H(t, x, y) f(x) dvol(x) → f(y)` as `t → 0⁺`, uniformly in `y`. -/
theorem tendsto_integral_left [CompactSpace M] {f : M → ℝ} (hf : Continuous f) :
    ∀ ε > 0, ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀, ∀ y : M,
      |(∫ x, A.kernel t x y * f x ∂(NondegMetric.ofRiemannian hR).volumeMeasure) - f y| ≤ ε := by
  intro ε hε
  set g := NondegMetric.ofRiemannian hR with hgdef
  have := g.isFiniteMeasure_volumeMeasure
  have hG := fun i => A.exists_chartDensity i hf
  choose G hGB hGu hGeq using hG
  have hT := fun i => A.delta i (G i) (hGB i).choose (hGB i).choose_spec (hGu i) ε hε
  choose T hT0 hT using hT
  obtain ⟨t₀, ht₀, ht₀T⟩ := exists_pos_le_finite T hT0
  refine ⟨min t₀ 1, lt_min ht₀ one_pos, fun t ht y => ?_⟩
  have ht0 : 0 < t := ht.1
  have htI : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, (ht.2.trans_le (min_le_right _ _)).le⟩
  have hint : ∀ i, Integrable (fun x => A.term i t x y * f x) g.volumeMeasure := fun i =>
    integrableOn_univ.1 ((((A.contMDiff_term_left i ht0 y).continuous).mul hf).continuousOn.integrableOn_compact
      isCompact_univ)
  -- the value of each term
  set I : A.ι → ℝ := fun i =>
    ∫ w, A.H i t (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) y) w * G i w with hI
  have hterm : ∀ i, ∫ x, A.term i t x y * f x ∂g.volumeMeasure = A.φ i y * I i := by
    intro i
    by_cases hy : y ∈ tsupport (A.φ i)
    · exact A.integral_term_mul_left i ht0 hy hf (hGeq i)
    · have : A.φ i y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp only [A.term_eq_zero_of_notMem i hy, zero_mul, integral_zero, this]
  have hclose : ∀ i, A.φ i y ≠ 0 → |I i - f y| ≤ ε := by
    intro i hφ
    have hy : y ∈ tsupport (A.φ i) := subset_tsupport _ hφ
    set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
    have hyρ : ‖κ y - κ (A.z i)‖ < A.ρ i := by
      have := (A.subordinate i hy).2
      rw [mem_preimage, mem_ball, dist_eq_norm] at this; exact this
    have hb := hT i t ⟨ht0, ht.2.trans_le ((min_le_left _ _).trans (ht₀T i))⟩ (κ y) hyρ
    have hyt : κ y ∈ κ.target := κ.map_source (A.subordinate i hy).1
    have hval : G i (κ y) / √((g.coordMetric (A.z i)) (κ y)).det = f y := by
      have h2ρ := A.two_ρ_le_r i
      rw [hGeq i (κ y) (by rw [mem_closedBall, dist_eq_norm]; linarith), κ.left_inv (A.subordinate i hy).1]
      have hdet := NondegMetric.ofRiemannian_coordMetric_posDef hR (A.z i) hyt
      have hpos : 0 < √((g.coordMetric (A.z i)) (κ y)).det := Real.sqrt_pos.2 hdet.det_pos
      unfold NondegMetric.volDensity
      rw [NondegMetric.ofRiemannian_abs_det hR (A.z i) hyt]
      field_simp
      ring
    rw [hval] at hb
    exact hb
  have hsum1 : ∑ i, A.φ i y = 1 := by
    have := A.φ.sum_eq_one (mem_univ y)
    rwa [finsum_eq_sum_of_fintype] at this
  rw [show (fun x => A.kernel t x y * f x) = fun x => ∑ i, A.term i t x y * f x from
      funext fun x => by simp only [kernel, Finset.sum_mul],
    integral_finsetSum _ fun i _ => hint i]
  simp only [hterm]
  rw [show f y = ∑ i, A.φ i y * f y by rw [← Finset.sum_mul, hsum1, one_mul], ← Finset.sum_sub_distrib]
  calc |∑ i, (A.φ i y * I i - A.φ i y * f y)| ≤ ∑ i, |A.φ i y * I i - A.φ i y * f y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, A.φ i y * ε := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (A.φ.nonneg i y)]
        by_cases hφ : A.φ i y = 0
        · rw [hφ]; simp
        · exact mul_le_mul_of_nonneg_left (hclose i hφ) (A.φ.nonneg i y)
    _ = ε := by rw [← Finset.sum_mul, hsum1, one_mul]

end ParametrixAtlas

end Lightlike
