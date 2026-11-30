import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldHeatError
import Lightlike.Spacetime.EHManifold.IntrinsicAction
import Lightlike.Spacetime.VolumeMeasureFinite

/-!
# Bounds of the manifold parametrix

The manifold parametrix `H(t, x, y) = Σ_i φ_i(y) H_i(t, κ_i y, κ_i x)` (`Lightlike.ParametrixAtlas.kernel`) satisfies
`|H(t, x, y)| ≤ C t^{-n/2}` for `t ∈ (0, 1]` (`Lightlike.ParametrixAtlas.abs_kernel_le`), from the Gaussian bound of
each chart parametrix (`Lightlike.IsChartParametrix.gauss_le`) and `0 ≤ φ_i ≤ 1`.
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

omit [T2Space M] in
/-- **The sup bound of the manifold parametrix**: `|H(t, x, y)| ≤ C t^{-n/2}` for `t ∈ (0, 1]`. -/
theorem abs_kernel_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
    |A.kernel t x y| ≤ C * t ^ (-(n : ℝ) / 2) := by
  have hb := fun i => (A.isChartParametrix i).gauss_le
  choose Ci ai hai hCi using hb
  refine ⟨∑ i, |Ci i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun t ht x y => ?_⟩
  have ht0 : 0 < t := ht.1
  have hpow : 0 < t ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
  have hterm : ∀ i, |A.term i t x y| ≤ |Ci i| * t ^ (-(n : ℝ) / 2) := by
    intro i
    set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
    by_cases hy : y ∈ tsupport (A.φ i)
    · simp only [term]
      split_ifs with hx
      · have hyρ : ‖κ y - κ (A.z i)‖ < A.r i := by
          have := (A.subordinate i hy).2
          rw [mem_preimage, mem_ball, dist_eq_norm] at this
          exact lt_trans this (A.ρ_lt_r i)
        have h1 := hCi i t ht (κ y) hyρ (κ x)
        have he : Real.exp (-ai i * (∑ j, ((κ x) j - (κ y) j) ^ 2) / t) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ ∑ j, ((κ x) j - (κ y) j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
          have := hai i
          exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) ht0.le
        rw [abs_mul, abs_of_nonneg (A.φ.nonneg i y)]
        calc A.φ i y * |A.H i t (κ y) (κ x)| ≤ 1 * (|Ci i| * t ^ (-(n : ℝ) / 2) * 1) := by
              refine mul_le_mul (A.φ.le_one i y) (h1.trans ?_) (abs_nonneg _) zero_le_one
              calc Ci i * t ^ (-(n : ℝ) / 2) * Real.exp (-ai i * (∑ j, ((κ x) j - (κ y) j) ^ 2) / t)
                  ≤ |Ci i| * t ^ (-(n : ℝ) / 2) * Real.exp (-ai i * (∑ j, ((κ x) j - (κ y) j) ^ 2) / t) := by
                    gcongr; exact le_abs_self _
                _ ≤ |Ci i| * t ^ (-(n : ℝ) / 2) * 1 := by gcongr
          _ = |Ci i| * t ^ (-(n : ℝ) / 2) := by ring
      · rw [abs_zero]; positivity
    · have : A.φ i y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp only [term, this, zero_mul, ite_self, abs_zero]; positivity
  calc |A.kernel t x y| = |∑ i, A.term i t x y| := rfl
    _ ≤ ∑ i, |A.term i t x y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |Ci i| * t ^ (-(n : ℝ) / 2) := Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i, |Ci i|) * t ^ (-(n : ℝ) / 2) := by rw [Finset.sum_mul]

omit [T2Space M] in
/-- The chart parametrix is integrable in its second variable. -/
theorem integrable_H_snd (i : A.ι) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {p : Fin n → ℝ}
    (hp : ‖p - extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)‖ < A.r i) : Integrable (A.H i t p) := by
  have h := A.isChartParametrix i
  obtain ⟨C, a, ha, hC⟩ := h.gauss_le
  have hb : 0 < a / t := div_pos ha ht.1
  refine ((integrable_exp_neg_mul_sum_sq_sub n hb p).const_mul (|C| * t ^ (-(n : ℝ) / 2))).mono'
    (h.H_cont t p hp).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]
  refine (hC t ht p hp w).trans ?_
  have he : -a * (∑ j, (w j - p j) ^ 2) / t = -(a / t) * ∑ j, (w j - p j) ^ 2 := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
    (Real.rpow_nonneg ht.1.le _)) (Real.exp_pos _).le

variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]

/-- **The `L¹` bound of the manifold parametrix in the first variable**:
`∫_M |H(t, x, y)| dvol(x) ≤ C` for `t ∈ (0, 1]`. -/
theorem integral_abs_kernel_left_le [CompactSpace M] : ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y : M,
    ∫ x, |A.kernel t x y| ∂(NondegMetric.ofRiemannian hR).volumeMeasure ≤ C := by
  set g := NondegMetric.ofRiemannian hR with hg
  have := g.isFiniteMeasure_volumeMeasure
  have hL := fun i => (A.isChartParametrix i).integral_abs_le
  choose CL hCL using hL
  -- the density bound on the compact chart balls
  have hD : ∀ i, ∃ D : ℝ, ∀ w ∈ closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.r i - A.ρ i),
      |g.volDensity (A.z i) w| ≤ D := by
    intro i
    have hsub : closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.r i - A.ρ i) ⊆
        (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).target := fun p hp => A.mem_target_of_lt i (by
      rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_pos i])
    obtain ⟨D, hD⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
      ((g.continuousOn_volDensity (A.z i)).mono hsub)
    exact ⟨D, fun w hw => by simpa [Real.norm_eq_abs] using hD w hw⟩
  choose D hDb using hD
  refine ⟨∑ i, |D i| * |CL i|, fun t ht y => ?_⟩
  have ht0 : 0 < t := ht.1
  have hcont : ∀ i, Continuous fun x => A.term i t x y := fun i =>
    (A.contMDiff_term_left i ht0 y).continuous
  have hint : ∀ i, Integrable (fun x => |A.term i t x y|) g.volumeMeasure := fun i =>
    integrableOn_univ.1 ((hcont i).abs.continuousOn.integrableOn_compact isCompact_univ)
  have hterm : ∀ i, ∫ x, |A.term i t x y| ∂g.volumeMeasure ≤ |D i| * |CL i| := by
    intro i
    set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
    set c := κ (A.z i) with hc
    by_cases hy : y ∈ tsupport (A.φ i)
    swap
    · simp only [A.term_eq_zero_of_notMem i hy, abs_zero, integral_zero]; positivity
    have hyρ : ‖κ y - c‖ < A.r i := by
      have := (A.subordinate i hy).2
      rw [mem_preimage, mem_ball, dist_eq_norm] at this
      exact lt_trans this (A.ρ_lt_r i)
    have hρr := A.ρ_lt_r i
    set B := closedBall c (A.r i - A.ρ i) with hB
    have hBsub : B ⊆ κ.target := fun p hp => A.mem_target_of_lt i (by
      rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_pos i])
    set C := κ.symm '' B with hC
    have hCc : IsCompact C := (isCompact_closedBall c _).image_of_continuousOn
      ((continuousOn_extChartAt_symm (A.z i)).mono hBsub)
    have hCs : C ⊆ κ.source := by rintro _ ⟨p, hp, rfl⟩; exact κ.map_target (hBsub hp)
    have hκC : κ '' C = B := κ.image_symm_image_of_subset_target hBsub
    -- the term vanishes off `C`
    have hoff : ∀ x, x ∉ C → |A.term i t x y| = 0 := by
      intro x hxC
      rw [abs_eq_zero]
      by_cases hx : x ∈ κ.source
      · have hθ0 : A.θ i (κ x - κ y) = 0 := image_eq_zero_of_notMem_tsupport fun hs => by
          have h1 := A.θ_support i hs
          rw [mem_closedBall, dist_zero_right] at h1
          have h2 : ‖κ y - c‖ < A.ρ i := by
            have := (A.subordinate i hy).2
            rw [mem_preimage, mem_ball, dist_eq_norm] at this; exact this
          have h3 : ‖κ x - c‖ ≤ A.r i - A.ρ i := by
            have := norm_sub_le_norm_sub_add_norm_sub (κ x) (κ y) c
            linarith
          exact hxC ⟨κ x, by rw [mem_closedBall, dist_eq_norm]; exact h3, κ.left_inv hx⟩
        have hterm : A.term i t x y = A.φ i y * A.H i t (κ y) (κ x) := by
          simp only [term]; exact ite_eq_left_of_eq_true _ _ (eq_true hx)
        rw [hterm, (A.isChartParametrix i).H_eq, hθ0]; ring
      · simp only [term]; exact ite_eq_right_of_eq_false _ _ (eq_false hx)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
      g.setIntegral_volumeMeasure_chart (A.z i) hCc.isClosed.measurableSet hCs _
        ((hcont i).abs.aestronglyMeasurable), hκC]
    have hHi := A.integrable_H_snd i ht hyρ
    have hpt : ∀ w ∈ B, g.volDensity (A.z i) w * |A.term i t (κ.symm w) y| ≤ |D i| * |A.H i t (κ y) w| := by
      intro w hw
      have hws := κ.map_target (hBsub hw)
      have hterm : A.term i t (κ.symm w) y = A.φ i y * A.H i t (κ y) w := by
        simp only [term]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hws), κ.right_inv (hBsub hw)]
      rw [hterm, abs_mul, abs_of_nonneg (A.φ.nonneg i y)]
      have h1 : g.volDensity (A.z i) w ≤ |D i| := (le_abs_self _).trans ((hDb i w hw).trans (le_abs_self _))
      have h2 : 0 ≤ g.volDensity (A.z i) w := Real.sqrt_nonneg _
      calc g.volDensity (A.z i) w * (A.φ i y * |A.H i t (κ y) w|)
          ≤ |D i| * (1 * |A.H i t (κ y) w|) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right (A.φ.le_one i y) (abs_nonneg _))
              (mul_nonneg (A.φ.nonneg i y) (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by ring
    calc ∫ w in B, g.volDensity (A.z i) w * |A.term i t (κ.symm w) y|
        ≤ ∫ w in B, |D i| * |A.H i t (κ y) w| :=
          integral_mono_of_nonneg (Eventually.of_forall fun w =>
            mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
            ((hHi.abs.const_mul _).integrableOn)
            ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall hpt))
      _ ≤ ∫ w, |D i| * |A.H i t (κ y) w| :=
          setIntegral_le_integral (hHi.abs.const_mul _) (Eventually.of_forall fun w => by positivity)
      _ = |D i| * ∫ w, |A.H i t (κ y) w| := integral_const_mul _ _
      _ ≤ |D i| * |CL i| := by
          gcongr; exact (hCL i t ht (κ y) hyρ).trans (le_abs_self _)
  calc ∫ x, |A.kernel t x y| ∂g.volumeMeasure ≤ ∫ x, ∑ i, |A.term i t x y| ∂g.volumeMeasure :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (integrable_finsetSum _ fun i _ => hint i)
          (Eventually.of_forall fun x => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i, ∫ x, |A.term i t x y| ∂g.volumeMeasure := integral_finsetSum _ fun i _ => hint i
    _ ≤ ∑ i, |D i| * |CL i| := Finset.sum_le_sum fun i _ => hterm i

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- `t^{-n/2} (π/(a/t))^{n/2} = (π/a)^{n/2}`. -/
theorem rpow_mul_pi_div {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    t ^ (-(n : ℝ) / 2) * (Real.pi / (a / t)) ^ ((n : ℝ) / 2) = (Real.pi / a) ^ ((n : ℝ) / 2) := by
  rw [show Real.pi / (a / t) = Real.pi / a * t by field_simp, Real.mul_rpow (by positivity) ht.le,
    show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg ht.le]
  field_simp

omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- Each term is continuous in the second manifold variable. -/
theorem continuous_term_right (i : A.ι) {t : ℝ} (ht : 0 < t) (x : M) : Continuous fun y => A.term i t x y :=
  continuous_iff_continuousAt.2 fun y =>
    (ContMDiffAt.comp (g := fun P : ℝ × M × M => A.term i P.1 P.2.1 P.2.2) (f := fun y' : M => (t, x, y')) y
      (A.contMDiffAt_term i ht x y)
      (contMDiffAt_const.prodMk (contMDiffAt_const.prodMk contMDiffAt_id))).continuousAt

/-- **The `L¹` bound of the manifold parametrix in the second variable**:
`∫_M |H(t, x, y)| dvol(y) ≤ C` for `t ∈ (0, 1]`. -/
theorem integral_abs_kernel_right_le [CompactSpace M] : ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : M,
    ∫ y, |A.kernel t x y| ∂(NondegMetric.ofRiemannian hR).volumeMeasure ≤ C := by
  set g := NondegMetric.ofRiemannian hR with hg
  have := g.isFiniteMeasure_volumeMeasure
  have hG := fun i => (A.isChartParametrix i).gauss_le
  choose CG aG haG hCG using hG
  -- the density bound on the chart images of the supports of the partition
  have hK : ∀ i, IsCompact (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) '' tsupport (A.φ i)) := fun i =>
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)).image_of_continuousOn
      ((continuousOn_extChartAt (A.z i)).mono fun y hy => (A.subordinate i hy).1)
  have hKt : ∀ i, extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) '' tsupport (A.φ i) ⊆
      (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).target := fun i => by
    rintro _ ⟨y, hy, rfl⟩; exact (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).map_source (A.subordinate i hy).1
  have hD : ∀ i, ∃ D : ℝ, ∀ p ∈ extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) '' tsupport (A.φ i),
      |g.volDensity (A.z i) p| ≤ D := by
    intro i
    obtain ⟨D, hD⟩ := (hK i).exists_bound_of_continuousOn ((g.continuousOn_volDensity (A.z i)).mono (hKt i))
    exact ⟨D, fun p hp => by simpa [Real.norm_eq_abs] using hD p hp⟩
  choose D hDb using hD
  refine ⟨∑ i, |D i| * (|CG i| * (Real.pi / aG i) ^ ((n : ℝ) / 2)), fun t ht x => ?_⟩
  have ht0 : 0 < t := ht.1
  have hint : ∀ i, Integrable (fun y => |A.term i t x y|) g.volumeMeasure := fun i =>
    integrableOn_univ.1 ((A.continuous_term_right i ht0 x).abs.continuousOn.integrableOn_compact isCompact_univ)
  have hterm : ∀ i, ∫ y, |A.term i t x y| ∂g.volumeMeasure ≤ |D i| * (|CG i| * (Real.pi / aG i) ^ ((n : ℝ) / 2)) := by
    intro i
    set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
    set c := κ (A.z i) with hc
    by_cases hx : x ∈ κ.source
    swap
    · have h0 : ∀ y, A.term i t x y = 0 := fun y => by
        simp only [term]; exact ite_eq_right_of_eq_false _ _ (eq_false hx)
      have := haG i
      simp only [h0, abs_zero, integral_zero]; positivity
    set K := tsupport (A.φ i) with hKdef
    have hKs : K ⊆ κ.source := fun y hy => (A.subordinate i hy).1
    have hoff : ∀ y, y ∉ K → |A.term i t x y| = 0 := fun y hy => by
      rw [A.term_eq_zero_of_notMem i hy, abs_zero]
    have hb : 0 < aG i / t := div_pos (haG i) ht0
    have hgi := (integrable_exp_neg_mul_sum_sq_sub n hb (κ x)).const_mul (|CG i| * t ^ (-(n : ℝ) / 2))
    have hpt : ∀ p ∈ κ '' K, g.volDensity (A.z i) p * |A.term i t x (κ.symm p)| ≤
        |D i| * (|CG i| * t ^ (-(n : ℝ) / 2) * Real.exp (-(aG i / t) * ∑ j, (p j - (κ x) j) ^ 2)) := by
      rintro _ ⟨y, hy, rfl⟩
      have hys := hKs hy
      rw [κ.left_inv hys]
      have hyρ : ‖κ y - c‖ < A.r i := by
        have := (A.subordinate i hy).2
        rw [mem_preimage, mem_ball, dist_eq_norm] at this
        exact lt_trans this (A.ρ_lt_r i)
      have hterm : A.term i t x y = A.φ i y * A.H i t (κ y) (κ x) := by
        simp only [term]; exact ite_eq_left_of_eq_true _ _ (eq_true hx)
      rw [hterm, abs_mul, abs_of_nonneg (A.φ.nonneg i y)]
      have h1 : g.volDensity (A.z i) (κ y) ≤ |D i| :=
        (le_abs_self _).trans ((hDb i _ ⟨y, hy, rfl⟩).trans (le_abs_self _))
      have h2 := hCG i t ht (κ y) hyρ (κ x)
      have he : -aG i * (∑ j, ((κ x) j - (κ y) j) ^ 2) / t = -(aG i / t) * ∑ j, ((κ y) j - (κ x) j) ^ 2 := by
        rw [show ∑ j, ((κ x) j - (κ y) j) ^ 2 = ∑ j, ((κ y) j - (κ x) j) ^ 2 from
          Finset.sum_congr rfl fun j _ => by ring]; ring
      rw [he] at h2
      have h3 : |A.H i t (κ y) (κ x)| ≤
          |CG i| * t ^ (-(n : ℝ) / 2) * Real.exp (-(aG i / t) * ∑ j, ((κ y) j - (κ x) j) ^ 2) :=
        h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg ht0.le _)) (Real.exp_pos _).le)
      calc g.volDensity (A.z i) (κ y) * (A.φ i y * |A.H i t (κ y) (κ x)|)
          ≤ |D i| * (1 * (|CG i| * t ^ (-(n : ℝ) / 2) *
              Real.exp (-(aG i / t) * ∑ j, ((κ y) j - (κ x) j) ^ 2))) :=
            mul_le_mul h1 (mul_le_mul (A.φ.le_one i y) h3 (abs_nonneg _) zero_le_one)
              (mul_nonneg (A.φ.nonneg i y) (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by ring
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
      g.setIntegral_volumeMeasure_chart (A.z i) (isClosed_tsupport _).measurableSet hKs _
        ((A.continuous_term_right i ht0 x).abs.aestronglyMeasurable)]
    have hmK : MeasurableSet (κ '' K) := (hK i).isClosed.measurableSet
    have hgi2 : Integrable (fun p : Fin n → ℝ => |D i| * (|CG i| * t ^ (-(n : ℝ) / 2) *
        Real.exp (-(aG i / t) * ∑ j, (p j - (κ x) j) ^ 2))) := hgi.const_mul _
    have hnn : ∀ p : Fin n → ℝ, 0 ≤ |D i| * (|CG i| * t ^ (-(n : ℝ) / 2) *
        Real.exp (-(aG i / t) * ∑ j, (p j - (κ x) j) ^ 2)) := fun p =>
      mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht0.le _))
        (Real.exp_pos _).le)
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun p =>
      mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hgi2.integrableOn
      ((ae_restrict_iff' hmK).2 (Eventually.of_forall hpt))) ?_
    refine le_trans (setIntegral_le_integral hgi2 (ae_of_all _ hnn)) (le_of_eq ?_)
    rw [integral_const_mul, integral_const_mul, integral_exp_neg_mul_sum_sq_sub n hb,
      ← rpow_mul_pi_div (haG i) ht0]
    ring
  calc ∫ y, |A.kernel t x y| ∂g.volumeMeasure ≤ ∫ y, ∑ i, |A.term i t x y| ∂g.volumeMeasure :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
          (integrable_finsetSum _ fun i _ => hint i)
          (Eventually.of_forall fun y => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i, ∫ y, |A.term i t x y| ∂g.volumeMeasure := integral_finsetSum _ fun i _ => hint i
    _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i

end ParametrixAtlas

end Lightlike
