import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldParametrix
import Lightlike.Geometry.HeatKernel.HeatCoeffOneDiag
import Lightlike.Spacetime.LaplaceBeltrami.Weak

/-!
# The heat error of the manifold parametrix

For the manifold parametrix `H(t, x, y) = Σ_i φ_i(y) H_i(t, κ_i y, κ_i x)` (`Lightlike.ParametrixAtlas.kernel`) the
heat error `∂ₜH + Δ_x H` is `O(t^{N − n/2})` uniformly on `(0, 1] × M × M`
(`Lightlike.ParametrixAtlas.heatError_le`). The manifold Laplacian is local (`NondegMetric.laplaceBeltrami_congr`) and
additive on smooth functions (`NondegMetric.laplaceBeltrami_sum`). On the `i`-th term it is `φ_i(y)` times the chart
Laplacian of `H_i` (`ParametrixAtlas.laplaceBeltrami_term`), computed in the chart at the `i`-th centre
(`NondegMetric.laplaceBeltrami_eq_coord`). The chart estimate `IsChartParametrix.heatError_le` then bounds each term.
-/

open Set Filter Metric MeasureTheory Manifold
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]

omit [T2Space M] in
/-- The Laplacian in a chart is the coordinate Laplacian of the coordinate metric. -/
theorem NondegMetric.laplaceCoord_eq_coordLaplacian (g : NondegMetric 𝓘(ℝ, Fin n → ℝ) M) (x₀ : M) (f : M → ℝ)
    (y : Fin n → ℝ) :
    g.laplaceCoord x₀ f y = coordLaplacian (g.coordMetric x₀) (f ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm) y := rfl

omit [T2Space M] in
/-- **The Laplace–Beltrami operator is local.** -/
theorem NondegMetric.laplaceBeltrami_congr (g : NondegMetric 𝓘(ℝ, Fin n → ℝ) M) {f f' : M → ℝ} {x : M}
    (h : f =ᶠ[𝓝 x] f') : g.laplaceBeltrami f x = g.laplaceBeltrami f' x := by
  unfold NondegMetric.laplaceBeltrami
  rw [g.laplaceCoord_eq_coordLaplacian, g.laplaceCoord_eq_coordLaplacian]
  refine coordLaplacian_congr_of_eventuallyEq ?_
  have ht : Tendsto (extChartAt 𝓘(ℝ, Fin n → ℝ) x).symm (𝓝 (extChartAt 𝓘(ℝ, Fin n → ℝ) x x)) (𝓝 x) := by
    have := continuousAt_extChartAt_symm (I := 𝓘(ℝ, Fin n → ℝ)) x
    rwa [ContinuousAt, extChartAt_to_inv] at this
  exact ht.eventually h

omit [T2Space M] in
/-- **The Laplace–Beltrami operator is additive** on smooth functions. -/
theorem NondegMetric.laplaceBeltrami_sum (g : NondegMetric 𝓘(ℝ, Fin n → ℝ) M) {ι : Type*} (S : Finset ι)
    {f : ι → M → ℝ} (hf : ∀ i, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (f i)) (x : M) :
    g.laplaceBeltrami (fun x' => ∑ i ∈ S, f i x') x = ∑ i ∈ S, g.laplaceBeltrami (f i) x := by
  unfold NondegMetric.laplaceBeltrami
  simp only [g.laplaceCoord_eq_coordLaplacian]
  have h := (g.isCoordMetric_coordMetric x).coordLaplacian_sum_smul S (fun _ => 1)
    (F := fun i => f i ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) x).symm) (fun i => by
      have := (contMDiff_iff.1 (hf i)).2 x (0 : ℝ)
      simpa [extChartAt_model_space_eq_id] using this)
    (mem_extChartAt_target x)
  simpa [Function.comp_def] using h

omit [T2Space M] in
/-- The Laplace–Beltrami operator of the zero function vanishes. -/
theorem NondegMetric.laplaceBeltrami_zero (g : NondegMetric 𝓘(ℝ, Fin n → ℝ) M) (x : M) :
    g.laplaceBeltrami (fun _ => (0 : ℝ)) x = 0 := by
  unfold NondegMetric.laplaceBeltrami
  rw [g.laplaceCoord_eq_coordLaplacian]
  have h0 : ((fun _ => (0 : ℝ)) ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) x).symm) = fun _ => 0 := rfl
  have hfl : ∀ i, coordFlux (g.coordMetric x) (fun _ : Fin n → ℝ => (0 : ℝ)) i = fun _ => 0 := by
    intro i; funext z; simp [coordFlux, pd_const]
  rw [h0]
  simp [coordLaplacian, hfl, pd_const]

variable {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ)
    (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)} {N : ℕ}

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)

/-- Each term is smooth in the first manifold variable. -/
theorem contMDiff_term_left (i : A.ι) {t : ℝ} (ht : 0 < t) (y : M) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (fun x => A.term i t x y) := fun x =>
  (A.contMDiffAt_term i ht x y).comp x (contMDiffAt_const.prodMk (contMDiffAt_id.prodMk contMDiffAt_const))

omit [T2Space M] in
/-- The term vanishes identically when `y` is off the support of `φ_i`. -/
theorem term_eq_zero_of_notMem (i : A.ι) {y : M} (hy : y ∉ tsupport (A.φ i)) (t : ℝ) (x : M) :
    A.term i t x y = 0 := by
  have : A.φ i y = 0 := image_eq_zero_of_notMem_tsupport hy
  simp only [term, this, zero_mul, ite_self]

/-- Off the chart source (with `y` in the support of `φ_i`) the term vanishes near `x`. -/
theorem term_eventuallyEq_zero (i : A.ι) {x y : M} (hx : x ∉ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).source)
    (hy : y ∈ tsupport (A.φ i)) (t : ℝ) : (fun x' => A.term i t x' y) =ᶠ[𝓝 x] fun _ => 0 := by
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  set c := κ (A.z i) with hc
  have h := A.isChartParametrix i
  have hyS := A.subordinate i hy
  have hρr := A.ρ_lt_r i
  set C := κ.symm '' closedBall c (A.r i - A.ρ i) with hC
  have hCsub : closedBall c (A.r i - A.ρ i) ⊆ κ.target := fun p hp => A.mem_target_of_lt i (by
    rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_pos i])
  have hCc : IsCompact C := (isCompact_closedBall c _).image_of_continuousOn
    ((continuousOn_extChartAt_symm (A.z i)).mono hCsub)
  have hCs : C ⊆ κ.source := by rintro _ ⟨p, hp, rfl⟩; exact κ.map_target (hCsub hp)
  filter_upwards [hCc.isClosed.isOpen_compl.mem_nhds fun hxC => hx (hCs hxC)] with x' hx'
  simp only [term]
  split_ifs with hx's
  · rw [h.H_eq]
    have hθ0 : A.θ i (κ x' - κ y) = 0 := image_eq_zero_of_notMem_tsupport fun hs => by
      have h1 := A.θ_support i hs
      rw [mem_closedBall, dist_zero_right] at h1
      have h2 : ‖κ y - c‖ < A.ρ i := by rw [← dist_eq_norm]; exact hyS.2
      have h3 : ‖κ x' - c‖ ≤ A.r i - A.ρ i := by
        have := norm_sub_le_norm_sub_add_norm_sub (κ x') (κ y) c
        linarith
      exact hx' ⟨κ x', by rw [mem_closedBall, dist_eq_norm]; exact h3, κ.left_inv hx's⟩
    rw [hθ0]; ring
  · rfl

omit [T2Space M] in
/-- The chart parametrix of the `i`-th chart is smooth in its second variable, for `t > 0` and base points in the
chart ball. -/
theorem contDiffOn_H_snd (i : A.ι) {t : ℝ} (ht : 0 < t) {p : Fin n → ℝ}
    (hp : ‖p - extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)‖ < A.r i) (S : Set (Fin n → ℝ)) :
    ContDiffOn ℝ ∞ (A.H i t p) S := by
  have hj := (A.isChartParametrix i).contDiffOn_joint (NondegMetric.ofRiemannian_isRiemMetric hR (A.z i)).coord.toLightlike
  exact (hj.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
    (fun w _ => ⟨ht, hp⟩) : ContDiffOn ℝ ∞ (fun w => A.H i t p w) S)

variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]

/-- **The Laplacian of the `i`-th term** is `φ_i(y)` times the chart Laplacian of `H_i`. -/
theorem laplaceBeltrami_term (i : A.ι) {t : ℝ} (ht : 0 < t) {x y : M}
    (hx : x ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).source) (hy : y ∈ tsupport (A.φ i)) :
    (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x' => A.term i t x' y) x =
      A.φ i y * coordLaplacian ((NondegMetric.ofRiemannian hR).coordMetric (A.z i))
        (A.H i t (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) y)) (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) x) := by
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  have hyρ : ‖κ y - κ (A.z i)‖ < A.r i := by
    have := (A.subordinate i hy).2
    rw [mem_preimage, mem_ball, dist_eq_norm] at this
    exact lt_trans this (A.ρ_lt_r i)
  rw [(NondegMetric.ofRiemannian hR).laplaceBeltrami_eq_coord ((A.contMDiff_term_left i ht y).of_le (by norm_num)) (A.z i) hx,
    NondegMetric.laplaceCoord_eq_coordLaplacian]
  have heq : (fun x' => A.term i t x' y) ∘ κ.symm =ᶠ[𝓝 (κ x)] fun w => A.φ i y * A.H i t (κ y) w := by
    filter_upwards [(isOpen_extChartAt_target (A.z i)).mem_nhds (κ.map_source hx)] with w hw
    simp only [Function.comp, term]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (κ.map_target hw)), κ.right_inv hw]
  rw [coordLaplacian_congr_of_eventuallyEq heq,
    (NondegMetric.ofRiemannian_isRiemMetric hR (A.z i)).coord.toLightlike.coordLaplacian_const_mul _
      (A.contDiffOn_H_snd i ht hyρ _) (κ.map_source hx)]

omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- Where `x` is off the chart source or `y` off the support of `φ_i`, the Laplacian of the term vanishes. -/
theorem laplaceBeltrami_term_eq_zero (i : A.ι) (t : ℝ) {x y : M}
    (h : x ∉ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).source ∨ y ∉ tsupport (A.φ i)) :
    (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x' => A.term i t x' y) x = 0 := by
  by_cases hy : y ∈ tsupport (A.φ i)
  · have hx := h.resolve_right (not_not.2 hy)
    rw [(NondegMetric.ofRiemannian hR).laplaceBeltrami_congr (A.term_eventuallyEq_zero i hx hy t)]
    exact NondegMetric.laplaceBeltrami_zero _ x
  · rw [show (fun x' => A.term i t x' y) = fun _ => 0 from funext fun x' => A.term_eq_zero_of_notMem i hy t x']
    exact NondegMetric.laplaceBeltrami_zero _ x

/-- **The heat error of the manifold parametrix is `O(t^{N − n/2})`** uniformly on `(0, 1] × M × M`. -/
theorem heatError_le :
    ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : M, ∃ D, HasDerivAt (fun s => A.kernel s x y) D t ∧
      |D + (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x' => A.kernel t x' y) x| ≤
        C * t ^ ((N : ℝ) - n / 2) := by
  have hb := fun i => (A.isChartParametrix i).heatError_le
  choose Ci hCi using hb
  refine ⟨∑ i, |Ci i|, fun t ht x y => ?_⟩
  have ht0 : 0 < t := ht.1
  have hpow : 0 ≤ t ^ ((N : ℝ) - n / 2) := (Real.rpow_pos_of_pos ht0 _).le
  have hterm : ∀ i, ∃ Di, HasDerivAt (fun s => A.term i s x y) Di t ∧
      |Di + (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x' => A.term i t x' y) x| ≤
        |Ci i| * t ^ ((N : ℝ) - n / 2) := by
    intro i
    set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
    by_cases hxy : x ∈ κ.source ∧ y ∈ tsupport (A.φ i)
    · obtain ⟨hx, hy⟩ := hxy
      have hyρ : ‖κ y - κ (A.z i)‖ < A.r i := by
        have := (A.subordinate i hy).2
        rw [mem_preimage, mem_ball, dist_eq_norm] at this
        exact lt_trans this (A.ρ_lt_r i)
      obtain ⟨Dc, hDc, hb⟩ := hCi i t ht (κ y) hyρ (κ x)
      refine ⟨A.φ i y * Dc, ?_, ?_⟩
      · have hfun : (fun s => A.term i s x y) = fun s => A.φ i y * A.H i s (κ y) (κ x) := by
          funext s; simp only [term]; rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]
        rw [hfun]; exact hDc.const_mul _
      · rw [A.laplaceBeltrami_term i ht0 hx hy, ← mul_add, abs_mul,
          abs_of_nonneg (A.φ.nonneg i y)]
        calc A.φ i y * |Dc + coordLaplacian _ (A.H i t (κ y)) (κ x)| ≤ 1 * (Ci i * t ^ ((N : ℝ) - n / 2)) :=
              mul_le_mul (A.φ.le_one i y) hb (abs_nonneg _) zero_le_one
          _ ≤ |Ci i| * t ^ ((N : ℝ) - n / 2) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hpow
    · have hor : x ∉ κ.source ∨ y ∉ tsupport (A.φ i) := by
        by_contra hc; push Not at hc; exact hxy hc
      refine ⟨0, ?_, ?_⟩
      · have hfun : (fun s => A.term i s x y) = fun _ => 0 := by
          funext s
          rcases hor with hx | hy
          · simp only [term]; rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]
          · exact A.term_eq_zero_of_notMem i hy s x
        rw [hfun]; exact hasDerivAt_const t 0
      · rw [A.laplaceBeltrami_term_eq_zero i t hor, add_zero, abs_zero]; positivity
  choose D hD hDb using hterm
  refine ⟨∑ i, D i, ?_, ?_⟩
  · have := HasDerivAt.sum (u := Finset.univ) (A := fun i s => A.term i s x y) (A' := D) fun i _ => hD i
    convert this using 1
    funext s; simp [kernel, Finset.sum_apply]
  · have hsum : (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x' => A.kernel t x' y) x =
        ∑ i, (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x' => A.term i t x' y) x :=
      (NondegMetric.ofRiemannian hR).laplaceBeltrami_sum Finset.univ
        (fun i => A.contMDiff_term_left i ht0 y) x
    rw [hsum, ← Finset.sum_add_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hDb i)

end ParametrixAtlas

end Lightlike
