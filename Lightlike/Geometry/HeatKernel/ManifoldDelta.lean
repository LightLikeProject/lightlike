import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldParametrixBounds
import Lightlike.Geometry.HeatKernel.GaussDerivBounds
import Lightlike.Geometry.HeatKernel.FrozenGaussian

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

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- **Gaussian decay at positive distance**: `t^{-n/2} e^{-b/t} ≤ (n + 1)! b^{-(n+1)} t` for `t ∈ (0, 1]`, `b > 0`. -/
theorem rpow_neg_mul_exp_le {b t : ℝ} (hb : 0 < b) (ht : t ∈ Ioc (0 : ℝ) 1) :
    t ^ (-(n : ℝ) / 2) * Real.exp (-b / t) ≤ (Nat.factorial (n + 1) * (1 / b) ^ (n + 1)) * t := by
  have ht0 : 0 < t := ht.1
  have hinv : 1 ≤ t⁻¹ := one_le_inv₀ ht0 |>.2 ht.2
  have h1 : t ^ (-(n : ℝ) / 2) ≤ t⁻¹ ^ n := by
    rw [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le]
    calc t⁻¹ ^ ((n : ℝ) / 2) ≤ t⁻¹ ^ ((n : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hinv (by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      _ = t⁻¹ ^ n := Real.rpow_natCast _ _
  have h2 := inv_pow_mul_exp_neg_le (δ := 4 * b) (s := 4 * b) (by positivity) le_rfl ht0 (n + 1)
  rw [show -(4 * b) / (4 * t) = -b / t by field_simp, show 4 / (4 * b) = 1 / b by field_simp] at h2
  have he := Real.exp_pos (-b / t)
  calc t ^ (-(n : ℝ) / 2) * Real.exp (-b / t) ≤ t⁻¹ ^ n * Real.exp (-b / t) := by gcongr
    _ = t * (t⁻¹ ^ (n + 1) * Real.exp (-b / t)) := by
        rw [pow_succ]; field_simp
    _ ≤ t * (Nat.factorial (n + 1) * (1 / b) ^ (n + 1)) := by gcongr
    _ = _ := by ring

/-- **The density in the base slot**: a continuous `F_i` vanishing outside the chart ball of radius `ρ_i`, equal to
`√det g_i · (φ_i f) ∘ κ_i⁻¹` on the chart image of the support of `φ_i` and `0` off it. -/
theorem exists_baseDensity [CompactSpace M] (i : A.ι) {f : M → ℝ} (hf : Continuous f) :
    ∃ F : (Fin n → ℝ) → ℝ, Continuous F ∧
      (∀ p, A.ρ i ≤ ‖p - extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)‖ → F p = 0) ∧
      (∀ p ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).target,
        F p = (NondegMetric.ofRiemannian hR).volDensity (A.z i) p *
          (A.φ i ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm p) * f ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm p))) ∧
      (∀ p, p ∉ extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) '' tsupport (A.φ i) → F p = 0) := by
  classical
  set g := NondegMetric.ofRiemannian hR with hgdef
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  set c := κ (A.z i) with hc
  set K := κ '' tsupport (A.φ i) with hK
  have hKc : IsCompact K := (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)).image_of_continuousOn
    ((continuousOn_extChartAt (A.z i)).mono fun y hy => (A.subordinate i hy).1)
  set F : (Fin n → ℝ) → ℝ := fun p => if p ∈ κ.target then
    g.volDensity (A.z i) p * (A.φ i (κ.symm p) * f (κ.symm p)) else 0 with hF
  have hoff : ∀ p, p ∉ K → F p = 0 := by
    intro p hp
    simp only [hF]
    split_ifs with hpt
    · have : A.φ i (κ.symm p) = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
        hp ⟨κ.symm p, hs, κ.right_inv hpt⟩
      rw [this]; ring
    · rfl
  have hKball : ∀ p ∈ K, ‖p - c‖ < A.ρ i := by
    rintro _ ⟨y, hy, rfl⟩
    have := (A.subordinate i hy).2
    rw [mem_preimage, mem_ball, dist_eq_norm] at this; exact this
  refine ⟨F, ?_, fun p hp => hoff p fun hpK => by linarith [hKball p hpK], fun p hp => by simp [hF, hp],
    hoff⟩
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hpt : p ∈ κ.target
  · have hev : F =ᶠ[𝓝 p] fun p => g.volDensity (A.z i) p * (A.φ i (κ.symm p) * f (κ.symm p)) :=
      Filter.eventually_of_mem ((isOpen_extChartAt_target (A.z i)).mem_nhds hpt) fun q hq => by
        simp only [hF]; exact ite_eq_left_of_eq_true _ _ (eq_true hq)
    refine ContinuousAt.congr ?_ hev.symm
    have h1 : ContinuousAt (g.volDensity (A.z i)) p :=
      (g.continuousOn_volDensity (A.z i)).continuousAt ((isOpen_extChartAt_target (A.z i)).mem_nhds hpt)
    have h2 := continuousAt_extChartAt_symm'' (I := 𝓘(ℝ, Fin n → ℝ)) hpt
    exact h1.mul ((((A.φ i).contMDiff.continuous).continuousAt.comp h2).mul (hf.continuousAt.comp h2))
  · have hpK : p ∉ K := fun hpK => hpt (by
      obtain ⟨y, hy, rfl⟩ := hpK; exact κ.map_source (A.subordinate i hy).1)
    have hev : F =ᶠ[𝓝 p] fun _ => 0 :=
      Filter.eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hpK) fun q hq => hoff q hq
    exact continuousAt_const.congr hev.symm

/-- **The `i`-th term of the base-slot integral in its chart**: for `x` in the chart source,
`∫_M term_i(t, x, y) f(y) dvol(y) = ∫ H_i(t, p, κ_i x) F(p) dp` with the base density `F` of `exists_baseDensity`. -/
theorem integral_term_mul_right [CompactSpace M] (i : A.ι) {t : ℝ} (ht : 0 < t) {x : M}
    (hx : x ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).source) {f : M → ℝ} (hf : Continuous f)
    {F : (Fin n → ℝ) → ℝ}
    (hFt : ∀ p ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).target,
      F p = (NondegMetric.ofRiemannian hR).volDensity (A.z i) p *
        (A.φ i ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm p) * f ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm p)))
    (hF0 : ∀ p, p ∉ extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) '' tsupport (A.φ i) → F p = 0) :
    ∫ y, A.term i t x y * f y ∂(NondegMetric.ofRiemannian hR).volumeMeasure =
      ∫ p, A.H i t p (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) x) * F p := by
  set g := NondegMetric.ofRiemannian hR with hgdef
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  set K := tsupport (A.φ i) with hKdef
  have hKs : K ⊆ κ.source := fun y hy => (A.subordinate i hy).1
  have hKc : IsCompact (κ '' K) := (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)).image_of_continuousOn
    ((continuousOn_extChartAt (A.z i)).mono hKs)
  have hoff : ∀ y, y ∉ K → A.term i t x y * f y = 0 := fun y hy => by
    rw [A.term_eq_zero_of_notMem i hy, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    g.setIntegral_volumeMeasure_chart (A.z i) (isClosed_tsupport _).measurableSet hKs
      (fun y => A.term i t x y * f y) ((A.continuous_term_right i ht x).mul hf).aestronglyMeasurable,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := κ '' K) (f := fun p => A.H i t p (κ x) * F p)
      (fun p hp => by rw [hF0 p hp, mul_zero])]
  refine setIntegral_congr_fun hKc.isClosed.measurableSet fun p hp => ?_
  have hpt : p ∈ κ.target := by obtain ⟨y, hy, rfl⟩ := hp; exact κ.map_source (hKs hy)
  have hterm : A.term i t x (κ.symm p) = A.φ i (κ.symm p) * A.H i t p (κ x) := by
    simp only [term]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hx), κ.right_inv hpt]
  rw [hterm, hFt p hpt]
  ring

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- **Far from the support of the base density the chart integral is `O(t)`**: for `w` outside the chart ball of
radius `ρ_i`, `|∫ H_i(t, p, w) F(p) dp| ≤ L t`, `t ∈ (0, 1]`. -/
theorem exists_far_bound [CompactSpace M] (i : A.ι) {F : (Fin n → ℝ) → ℝ} (hFc : Continuous F)
    (hF0 : ∀ p, p ∉ extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) '' tsupport (A.φ i) → F p = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ w : Fin n → ℝ,
      A.ρ i ≤ ‖w - extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)‖ → |∫ p, A.H i t p w * F p| ≤ L * t := by
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  set c := κ (A.z i) with hc
  set K := κ '' tsupport (A.φ i) with hK
  have hKc : IsCompact K := (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)).image_of_continuousOn
    ((continuousOn_extChartAt (A.z i)).mono fun y hy => (A.subordinate i hy).1)
  have hKball : ∀ p ∈ K, ‖p - c‖ < A.ρ i := by
    rintro _ ⟨y, hy, rfl⟩
    have := (A.subordinate i hy).2
    rw [mem_preimage, mem_ball, dist_eq_norm] at this; exact this
  -- the distance of the support from the sphere
  obtain ⟨δ, hδ, hKδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, ‖p - c‖ ≤ A.ρ i - δ := by
    by_cases hne : K.Nonempty
    · obtain ⟨p₀, hp₀, hmax⟩ := hKc.exists_isMaxOn hne (f := fun p => ‖p - c‖)
        ((continuous_id.sub continuous_const).norm.continuousOn)
      refine ⟨A.ρ i - ‖p₀ - c‖, by linarith [hKball p₀ hp₀], fun p hp => ?_⟩
      have h := hmax hp
      simp only [Set.mem_ofPred_eq] at h
      linarith
    · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ hne⟩
  have hFcs : HasCompactSupport F := HasCompactSupport.intro hKc fun p hp => hF0 p hp
  obtain ⟨BF, hBF⟩ := hFc.bounded_above_of_compact_support hFcs
  obtain ⟨C, a, ha, hC⟩ := (A.isChartParametrix i).gauss_le
  set V := ((volume : Measure (Fin n → ℝ)) K).toReal with hV
  set L := |C| * |BF| * V * (Nat.factorial (n + 1) * (1 / (a * δ ^ 2)) ^ (n + 1)) with hL
  refine ⟨L, by positivity, fun t ht w hw => ?_⟩
  have ht0 : 0 < t := ht.1
  have hpt : ∀ p, |A.H i t p w * F p| ≤
      K.indicator (fun _ => |C| * |BF| * (t ^ (-(n : ℝ) / 2) * Real.exp (-(a * δ ^ 2) / t))) p := by
    intro p
    by_cases hp : p ∈ K
    · rw [indicator_of_mem hp, abs_mul]
      have hpc : ‖p - c‖ < A.r i := lt_trans (hKball p hp) (A.ρ_lt_r i)
      have h1 := hC t ht p hpc w
      have hwp : δ ≤ ‖w - p‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub w p c
        have := hKδ p hp
        linarith
      have hsum : δ ^ 2 ≤ ∑ j, (w j - p j) ^ 2 := by
        have := norm_sq_le_sum_sq (w - p)
        simp only [Pi.sub_apply] at this
        nlinarith [pow_le_pow_left₀ hδ.le hwp 2]
      have hexp : Real.exp (-a * (∑ j, (w j - p j) ^ 2) / t) ≤ Real.exp (-(a * δ ^ 2) / t) := by
        apply Real.exp_le_exp.2
        rw [div_le_div_iff_of_pos_right ht0]
        nlinarith
      have hH : |A.H i t p w| ≤ |C| * (t ^ (-(n : ℝ) / 2) * Real.exp (-(a * δ ^ 2) / t)) := by
        refine h1.trans ?_
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg ht0.le _)) hexp
          (Real.exp_pos _).le (by positivity)
      have hFb : |F p| ≤ |BF| := by
        have := hBF p; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
      calc |A.H i t p w| * |F p| ≤ |C| * (t ^ (-(n : ℝ) / 2) * Real.exp (-(a * δ ^ 2) / t)) * |BF| :=
            mul_le_mul hH hFb (abs_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [indicator_of_notMem hp, hF0 p hp, mul_zero, abs_zero]
  have hint : Integrable (K.indicator fun _ => |C| * |BF| * (t ^ (-(n : ℝ) / 2) * Real.exp (-(a * δ ^ 2) / t))) :=
    (integrable_indicator_iff hKc.isClosed.measurableSet).2 (integrableOn_const hKc.measure_lt_top.ne)
  calc |∫ p, A.H i t p w * F p| ≤ ∫ p, |A.H i t p w * F p| := abs_integral_le_integral_abs
    _ ≤ ∫ p, K.indicator (fun _ => |C| * |BF| * (t ^ (-(n : ℝ) / 2) * Real.exp (-(a * δ ^ 2) / t))) p :=
        integral_mono_of_nonneg (Eventually.of_forall fun p => abs_nonneg _) hint (Eventually.of_forall hpt)
    _ = |C| * |BF| * (t ^ (-(n : ℝ) / 2) * Real.exp (-(a * δ ^ 2) / t)) * V := by
        rw [integral_indicator_const _ hKc.isClosed.measurableSet, smul_eq_mul, mul_comm]
        rfl
    _ ≤ |C| * |BF| * ((Nat.factorial (n + 1) * (1 / (a * δ ^ 2)) ^ (n + 1)) * t) * V := by
        have hr := rpow_neg_mul_exp_le (n := n) (b := a * δ ^ 2) (by positivity) ht
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) ENNReal.toReal_nonneg
    _ = L * t := by rw [hL]; ring

/-- **The delta property of the manifold parametrix in the second slot**: for continuous `f`,
`∫_M H(t, x, y) f(y) dvol(y) → f(x)` as `t → 0⁺`, uniformly in `x`. -/
theorem tendsto_integral [CompactSpace M] {f : M → ℝ} (hf : Continuous f) :
    ∀ ε > 0, ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀, ∀ x : M,
      |(∫ y, A.kernel t x y * f y ∂(NondegMetric.ofRiemannian hR).volumeMeasure) - f x| ≤ ε := by
  intro ε hε
  set g := NondegMetric.ofRiemannian hR with hgdef
  have := g.isFiniteMeasure_volumeMeasure
  set m := Fintype.card A.ι with hm
  set ε' := ε / (m + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hF := fun i => A.exists_baseDensity i hf
  choose F hFc hFv hFt hF0 using hF
  have hT1 := fun i => A.base_delta i (F i) (hFc i) (hFv i) ε' hε'0
  choose T1 hT10 hT1 using hT1
  have hL := fun i => A.exists_far_bound i (hFc i) (hF0 i)
  choose L hL0 hL using hL
  obtain ⟨t₀, ht₀, ht₀T⟩ := exists_pos_le_finite (fun i => min (T1 i) (min (ε' / (L i + 1)) 1))
    fun i => lt_min (hT10 i) (lt_min (by have := hL0 i; positivity) one_pos)
  refine ⟨t₀, ht₀, fun t ht x => ?_⟩
  have ht0 : 0 < t := ht.1
  have hle : ∀ i, t ≤ min (T1 i) (min (ε' / (L i + 1)) 1) := fun i => (ht.2.trans_le (ht₀T i)).le
  have hint : ∀ i, Integrable (fun y => A.term i t x y * f y) g.volumeMeasure := fun i =>
    integrableOn_univ.1 (((A.continuous_term_right i ht0 x).mul hf).continuousOn.integrableOn_compact
      isCompact_univ)
  have hclose : ∀ i, |(∫ y, A.term i t x y * f y ∂g.volumeMeasure) - A.φ i x * f x| ≤ ε' := by
    intro i
    set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
    by_cases hx : x ∈ κ.source
    swap
    · have h0 : ∀ y, A.term i t x y = 0 := fun y => by
        simp only [term]; exact ite_eq_right_of_eq_false _ _ (eq_false hx)
      have hφ : A.φ i x = 0 := image_eq_zero_of_notMem_tsupport fun hs => hx (A.subordinate i hs).1
      simp only [h0, zero_mul, integral_zero, hφ, sub_zero, abs_zero]; exact hε'0.le
    rw [A.integral_term_mul_right i ht0 hx hf (hFt i) (hF0 i)]
    by_cases hxρ : ‖κ x - κ (A.z i)‖ < A.ρ i
    · have hb := hT1 i t ⟨ht0, lt_of_lt_of_le ht.2 ((ht₀T i).trans (min_le_left _ _))⟩ (κ x) hxρ
      have hxt : κ x ∈ κ.target := κ.map_source hx
      have hval : F i (κ x) / √(g.coordMetric (A.z i) (κ x)).det = A.φ i x * f x := by
        rw [hFt i (κ x) hxt, κ.left_inv hx]
        have hdet := NondegMetric.ofRiemannian_coordMetric_posDef hR (A.z i) hxt
        have hpos : 0 < √(g.coordMetric (A.z i) (κ x)).det := Real.sqrt_pos.2 hdet.det_pos
        unfold NondegMetric.volDensity
        rw [NondegMetric.ofRiemannian_abs_det hR (A.z i) hxt]
        field_simp
        ring
      rw [hval] at hb
      exact hb
    · push Not at hxρ
      have hφ : A.φ i x = 0 := image_eq_zero_of_notMem_tsupport fun hs => by
        have := (A.subordinate i hs).2
        rw [mem_preimage, mem_ball, dist_eq_norm] at this; linarith
      rw [hφ, zero_mul, sub_zero]
      have htI : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, (hle i).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
      refine (hL i t htI (κ x) hxρ).trans ?_
      have h1 : t ≤ ε' / (L i + 1) := (hle i).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hL1 : 0 < L i + 1 := by linarith [hL0 i]
      calc L i * t ≤ (L i + 1) * (ε' / (L i + 1)) := by
            have := hL0 i
            nlinarith
        _ = ε' := by field_simp
  have hsum1 : ∑ i, A.φ i x = 1 := by
    have := A.φ.sum_eq_one (mem_univ x)
    rwa [finsum_eq_sum_of_fintype] at this
  rw [show (fun y => A.kernel t x y * f y) = fun y => ∑ i, A.term i t x y * f y from
      funext fun y => by simp only [kernel, Finset.sum_mul],
    integral_finsetSum _ fun i _ => hint i,
    show f x = ∑ i, A.φ i x * f x by rw [← Finset.sum_mul, hsum1, one_mul], ← Finset.sum_sub_distrib]
  calc |∑ i, ((∫ y, A.term i t x y * f y ∂g.volumeMeasure) - A.φ i x * f x)|
      ≤ ∑ i, |(∫ y, A.term i t x y * f y ∂g.volumeMeasure) - A.φ i x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : A.ι, ε' := Finset.sum_le_sum fun i _ => hclose i
    _ = m * ε' := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ε := by
        rw [hε', mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end ParametrixAtlas

end Lightlike
