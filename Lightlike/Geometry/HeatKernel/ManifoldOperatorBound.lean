import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldDelta
import Lightlike.Spacetime.LaplaceBeltrami.Smooth

/-!
# The base density and the `C^ℓ` bound of the parametrix operators

For a `C^k` function `f` on `M` and the `i`-th chart of a parametrix atlas, the base density
`F_i = √det g_i · (φ_i f) ∘ κ_i⁻¹` on the chart target, `0` outside (`Lightlike.ParametrixAtlas.baseDensity`), is `C^k`
on `ℝⁿ` (`contDiff_baseDensity`) and its derivatives of order `≤ ℓ` are bounded by `C B` when those of `f ∘ κ_i⁻¹` are
bounded by `B` on the closed chart ball of radius `ρ_i` (`exists_baseDensity_deriv_bound`). It is the input of the chart
`C^ℓ` operator bound (`Lightlike.ParametrixAtlas.operator_bound`) for the manifold parametrix. The parametrix operators
`K_t f(x) = ∫ H(t, x, y) f(y) dvol(y)` are then bounded on `C^ℓ(M)` uniformly in `t ∈ (0, 1]`, for every `C^ℓ` function
`f` (`Lightlike.ParametrixAtlas.kernelOp_isCBound`); finite smoothness is what the Levi series has.
-/

open Set Filter Metric MeasureTheory Manifold
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Leibniz with uniform bounds, within a set.** -/
theorem norm_iteratedFDerivWithin_mul_le_of_bounds {s : Set E} (hs : UniqueDiffOn ℝ s) {f h : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f s) (hh : ContDiffOn ℝ ∞ h s) {x : E} (hx : x ∈ s) (ℓ : ℕ) {A B : ℝ}
    (hA : ∀ m ≤ ℓ, ‖iteratedFDerivWithin ℝ m f s x‖ ≤ A) (hB : ∀ m ≤ ℓ, ‖iteratedFDerivWithin ℝ m h s x‖ ≤ B) :
    ∀ m ≤ ℓ, ‖iteratedFDerivWithin ℝ m (fun y => f y * h y) s x‖ ≤ 2 ^ ℓ * A * B := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  intro m hm
  refine (norm_iteratedFDerivWithin_mul_le (N := ∞) hf hh hs hx (by exact_mod_cast le_top)).trans ?_
  calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f s x‖ *
        ‖iteratedFDerivWithin ℝ (m - i) h s x‖
      ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A * B := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        gcongr
        · exact hA i (hi'.trans hm)
        · exact hB (m - i) ((Nat.sub_le m i).trans hm)
    _ = 2 ^ m * A * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose m
    _ ≤ 2 ^ ℓ * A * B := by
        gcongr
        · norm_num

/-- **Leibniz with uniform bounds, within a set**, for `C^ℓ` functions. -/
theorem norm_iteratedFDerivWithin_mul_le_of_bounds_of_le {s : Set E} (hs : UniqueDiffOn ℝ s) {f h : E → ℝ}
    {ℓ : ℕ} (hf : ContDiffOn ℝ ℓ f s) (hh : ContDiffOn ℝ ℓ h s) {x : E} (hx : x ∈ s) {A B : ℝ}
    (hA : ∀ m ≤ ℓ, ‖iteratedFDerivWithin ℝ m f s x‖ ≤ A) (hB : ∀ m ≤ ℓ, ‖iteratedFDerivWithin ℝ m h s x‖ ≤ B) :
    ∀ m ≤ ℓ, ‖iteratedFDerivWithin ℝ m (fun y => f y * h y) s x‖ ≤ 2 ^ ℓ * A * B := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  intro m hm
  refine (norm_iteratedFDerivWithin_mul_le (N := ℓ) hf hh hs hx (by exact_mod_cast hm)).trans ?_
  calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f s x‖ *
        ‖iteratedFDerivWithin ℝ (m - i) h s x‖
      ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A * B := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        gcongr
        · exact hA i (hi'.trans hm)
        · exact hB (m - i) ((Nat.sub_le m i).trans hm)
    _ = 2 ^ m * A * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose m
    _ ≤ 2 ^ ℓ * A * B := by
        gcongr
        · norm_num

/-- **A uniform bound on the derivatives of a smooth map on a compact set** (vector-valued). -/
theorem exists_bound_iteratedFDerivWithin_vec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E}
    (hs : UniqueDiffOn ℝ s) {f : E → F} (hf : ContDiffOn ℝ ∞ f s) {K : Set E} (hK : IsCompact K) (hKs : K ⊆ s)
    (ℓ : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ ℓ, ∀ q ∈ K, ‖iteratedFDerivWithin ℝ i f s q‖ ≤ M := by
  have hc : ContinuousOn (fun q => ∑ i ∈ Finset.range (ℓ + 1), ‖iteratedFDerivWithin ℝ i f s q‖) s :=
    continuousOn_finsetSum _ fun i _ =>
      (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hs).norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono hKs)
  refine ⟨|M|, abs_nonneg _, fun i hi q hq => ?_⟩
  have h1 := hM q hq
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h1
  have h2 : ‖iteratedFDerivWithin ℝ i f s q‖ ≤ ∑ j ∈ Finset.range (ℓ + 1), ‖iteratedFDerivWithin ℝ j f s q‖ :=
    Finset.single_le_sum (f := fun j => ‖iteratedFDerivWithin ℝ j f s q‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  linarith [le_abs_self M]

end Helpers

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]

open scoped Classical in
/-- **The base density** `F_i = √det g_i · (φ_i f) ∘ κ_i⁻¹` on the chart target, `0` outside. -/
def baseDensity (i : A.ι) (f : M → ℝ) (p : Fin n → ℝ) : ℝ :=
  if p ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).target then
    (NondegMetric.ofRiemannian hR).volDensity (A.z i) p *
      (A.φ i ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm p) * f ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm p))
  else 0

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
theorem baseDensity_of_mem (i : A.ι) (f : M → ℝ) {p : Fin n → ℝ}
    (hp : p ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).target) :
    A.baseDensity i f p = (NondegMetric.ofRiemannian hR).volDensity (A.z i) p *
      (A.φ i ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm p) * f ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm p)) := by
  simp only [baseDensity]; exact ite_eq_left_of_eq_true _ _ (eq_true hp)

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
theorem baseDensity_eq_zero (i : A.ι) (f : M → ℝ) {p : Fin n → ℝ}
    (hp : p ∉ extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) '' tsupport (A.φ i)) : A.baseDensity i f p = 0 := by
  simp only [baseDensity]
  split_ifs with hpt
  · have : A.φ i ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm p) = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
      hp ⟨_, hs, (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).right_inv hpt⟩
    rw [this]; ring
  · rfl

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- The chart image of the support of `φ_i` is compact. -/
theorem isCompact_image_tsupport [CompactSpace M] (i : A.ι) :
    IsCompact (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) '' tsupport (A.φ i)) :=
  (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)).image_of_continuousOn
    ((continuousOn_extChartAt (A.z i)).mono fun _ hy => (A.subordinate i hy).1)

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- `C^k` functions on `M` are `C^k` in charts, on the chart target. -/
theorem contDiffOn_comp_chart_symm {k : ℕ∞} {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (k : WithTop ℕ∞) f) (x₀ : M) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (f ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm)
      (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target := by
  have : IsManifold 𝓘(ℝ, Fin n → ℝ) (k : WithTop ℕ∞) M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have := (contMDiff_iff.1 hf).2 x₀ (0 : ℝ)
  simpa [extChartAt_model_space_eq_id] using this

/-- The `C^k` part of the base density on the chart target. -/
theorem contDiffOn_baseDensity_target (i : A.ι) {k : ℕ∞} {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (k : WithTop ℕ∞) f) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (fun p => (NondegMetric.ofRiemannian hR).volDensity (A.z i) p *
      (A.φ i ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm p) * f ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm p)))
      (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).target :=
  (((NondegMetric.ofRiemannian hR).contDiffOn_volDensity (A.z i)).of_le (by exact_mod_cast le_top)).mul
    (((contDiffOn_comp_chart_symm (A.φ i).contMDiff (A.z i)).of_le (by exact_mod_cast le_top)).mul
      (contDiffOn_comp_chart_symm hf (A.z i)))

/-- **The base density of a `C^k` function is `C^k`.** -/
theorem contDiff_baseDensity [CompactSpace M] (i : A.ι) {k : ℕ∞} {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (k : WithTop ℕ∞) f) :
    ContDiff ℝ (k : WithTop ℕ∞) (A.baseDensity i f) := by
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hpt : p ∈ κ.target
  · have hev : A.baseDensity i f =ᶠ[𝓝 p] fun p => (NondegMetric.ofRiemannian hR).volDensity (A.z i) p *
        (A.φ i (κ.symm p) * f (κ.symm p)) :=
      Filter.eventually_of_mem ((isOpen_extChartAt_target (A.z i)).mem_nhds hpt) fun q hq =>
        A.baseDensity_of_mem i f hq
    exact ((A.contDiffOn_baseDensity_target i hf).contDiffAt
      ((isOpen_extChartAt_target (A.z i)).mem_nhds hpt)).congr_of_eventuallyEq hev
  · have hpK : p ∉ κ '' tsupport (A.φ i) := fun hpK => hpt (by
      obtain ⟨y, hy, rfl⟩ := hpK; exact κ.map_source (A.subordinate i hy).1)
    have hev : A.baseDensity i f =ᶠ[𝓝 p] fun _ => 0 :=
      Filter.eventually_of_mem ((A.isCompact_image_tsupport i).isClosed.isOpen_compl.mem_nhds hpK) fun q hq =>
        A.baseDensity_eq_zero i f hq
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- **Derivative bounds of the base density**: there is `C` (depending only on the chart and `φ_i`) such that the
derivatives of order `≤ ℓ` of `F_i` are bounded by `C B` whenever those of `f ∘ κ_i⁻¹` are bounded by `B` on the closed
chart ball of radius `ρ_i`. -/
theorem exists_baseDensity_deriv_bound [CompactSpace M] (i : A.ι) (ℓ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ f → ∀ B : ℝ,
      (∀ j ≤ ℓ, ∀ p ∈ closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
        ‖iteratedFDeriv ℝ j (f ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm) p‖ ≤ B) →
      ∀ j ≤ ℓ, ∀ p, ‖iteratedFDeriv ℝ j (A.baseDensity i f) p‖ ≤ C * B := by
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  set c := κ (A.z i) with hc
  set U := κ.target with hU
  have hUo : IsOpen U := isOpen_extChartAt_target (A.z i)
  have hUs : UniqueDiffOn ℝ U := hUo.uniqueDiffOn
  have hKb : closedBall c (A.ρ i) ⊆ U := fun p hp => A.mem_target_of_lt i (by
    rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_lt_r i])
  obtain ⟨Mρ, hMρ0, hMρ⟩ := exists_bound_iteratedFDerivWithin hUs
    ((NondegMetric.ofRiemannian hR).contDiffOn_volDensity (A.z i)) (isCompact_closedBall c (A.ρ i)) hKb ℓ
  obtain ⟨MΦ, hMΦ0, hMΦ⟩ := exists_bound_iteratedFDerivWithin hUs
    (contDiffOn_comp_chart_symm (A.φ i).contMDiff (A.z i)) (isCompact_closedBall c (A.ρ i)) hKb ℓ
  refine ⟨2 ^ ℓ * Mρ * (2 ^ ℓ * MΦ), by positivity, fun f hf B hB j hj p => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) c (mem_closedBall_self (A.ρ_pos i).le))
  by_cases hpK : p ∈ κ '' tsupport (A.φ i)
  · have hpball : p ∈ closedBall c (A.ρ i) := by
      obtain ⟨y, hy, rfl⟩ := hpK
      have := (A.subordinate i hy).2
      rw [mem_preimage, mem_ball] at this
      exact ball_subset_closedBall this
    have hpU := hKb hpball
    set G : (Fin n → ℝ) → ℝ := fun p => (NondegMetric.ofRiemannian hR).volDensity (A.z i) p *
      (A.φ i (κ.symm p) * f (κ.symm p)) with hG
    have hev : A.baseDensity i f =ᶠ[𝓝[U] p] G :=
      Filter.eventually_of_mem (self_mem_nhdsWithin) fun q hq => A.baseDensity_of_mem i f hq
    rw [← iteratedFDerivWithin_of_isOpen j hUo hpU, hev.iteratedFDerivWithin_eq (A.baseDensity_of_mem i f hpU) j]
    have hΦf := norm_iteratedFDerivWithin_mul_le_of_bounds_of_le hUs
      ((contDiffOn_comp_chart_symm (A.φ i).contMDiff (A.z i)).of_le (by exact_mod_cast le_top))
      (contDiffOn_comp_chart_symm hf (A.z i)) hpU
      (A := MΦ) (B := B) (fun m hm => hMΦ m hm p hpball) (fun m hm => by
        rw [iteratedFDerivWithin_of_isOpen m hUo hpU]; exact hB m hm p hpball)
    have := norm_iteratedFDerivWithin_mul_le_of_bounds_of_le hUs
      (((NondegMetric.ofRiemannian hR).contDiffOn_volDensity (A.z i)).of_le (by exact_mod_cast le_top))
      (((contDiffOn_comp_chart_symm (A.φ i).contMDiff (A.z i)).of_le (by exact_mod_cast le_top)).mul
        (contDiffOn_comp_chart_symm hf (A.z i))) hpU
      (A := Mρ) (B := 2 ^ ℓ * MΦ * B) (fun m hm => hMρ m hm p hpball) hΦf j hj
    calc _ ≤ 2 ^ ℓ * Mρ * (2 ^ ℓ * MΦ * B) := this
      _ = _ := by ring
  · have hev : A.baseDensity i f =ᶠ[𝓝 p] fun _ => 0 :=
      Filter.eventually_of_mem ((A.isCompact_image_tsupport i).isClosed.isOpen_compl.mem_nhds hpK) fun q hq =>
        A.baseDensity_eq_zero i f hq
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    positivity

/-- **`C^ℓ` bounds in the atlas charts**: the derivatives of order `≤ ℓ` of `f ∘ κ_i⁻¹` are bounded by `B` on the closed
chart balls of radius `ρ_i` (which cover `M`). -/
def IsCBound (ℓ : ℕ) (f : M → ℝ) (B : ℝ) : Prop :=
  ∀ i, ∀ j ≤ ℓ, ∀ p ∈ closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
    ‖iteratedFDeriv ℝ j (f ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm) p‖ ≤ B

/-- **The parametrix operator** `(K_t f)(x) = ∫_M H(t, x, y) f(y) dvol(y)`. -/
def kernelOp (t : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  ∫ y, A.kernel t x y * f y ∂(NondegMetric.ofRiemannian hR).volumeMeasure

/-- The chart operator `T_j f(w) = ∫ H_j(t, p, w) F_j(p) dp` of the base density. -/
def chartOp (j : A.ι) (t : ℝ) (f : M → ℝ) (w : Fin n → ℝ) : ℝ := ∫ p, A.H j t p w * A.baseDensity j f p

open scoped Classical in
/-- **The parametrix operator in terms of the chart operators**:
`(K_t f)(x) = Σ_j [x ∈ dom κ_j] T_j f(κ_j x)`. -/
theorem kernelOp_eq [CompactSpace M] {t : ℝ} (ht : 0 < t) {f : M → ℝ} (hf : Continuous f) (x : M) :
    A.kernelOp t f x = ∑ j, if x ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j)).source then
      A.chartOp j t f (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) x) else 0 := by
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have hint : ∀ j, Integrable (fun y => A.term j t x y * f y) (NondegMetric.ofRiemannian hR).volumeMeasure :=
    fun j => integrableOn_univ.1 (((A.continuous_term_right j ht x).mul hf).continuousOn.integrableOn_compact
      isCompact_univ)
  rw [kernelOp, show (fun y => A.kernel t x y * f y) = fun y => ∑ j, A.term j t x y * f y from
      funext fun y => by simp only [kernel, Finset.sum_mul], integral_finsetSum _ fun j _ => hint j]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hx
  · exact A.integral_term_mul_right j ht hx hf (fun p hp => A.baseDensity_of_mem j f hp)
      (fun p hp => A.baseDensity_eq_zero j f hp)
  · have h0 : ∀ y, A.term j t x y = 0 := fun y => by
      simp only [term]; exact ite_eq_right_of_eq_false _ _ (eq_false hx)
    simp [h0]

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- The chart operator vanishes outside the chart ball of radius `r_j − ρ_j`. -/
theorem chartOp_eq_zero (j : A.ι) (t : ℝ) (f : M → ℝ) {w : Fin n → ℝ}
    (hw : A.r j - A.ρ j < ‖w - extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) (A.z j)‖) : A.chartOp j t f w = 0 := by
  rw [chartOp]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
  show A.H j t p w * A.baseDensity j f p = 0
  by_cases hp : p ∈ extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) '' tsupport (A.φ j)
  · have hpρ : ‖p - extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) (A.z j)‖ < A.ρ j := by
      obtain ⟨y, hy, rfl⟩ := hp
      have := (A.subordinate j hy).2
      rw [mem_preimage, mem_ball, dist_eq_norm] at this; exact this
    rw [(A.isChartParametrix j).H_eq]
    have hθ0 : A.θ j (w - p) = 0 := image_eq_zero_of_notMem_tsupport fun hs => by
      have h1 := A.θ_support j hs
      rw [mem_closedBall, dist_zero_right] at h1
      have := norm_sub_le_norm_sub_add_norm_sub w p (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) (A.z j))
      linarith
    rw [hθ0]; ring
  · rw [A.baseDensity_eq_zero j f hp, mul_zero]

omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M] in
/-- **Derivatives through a chart change**: on the compact set of points `p` of the closed chart ball of radius `ρ_i`
with `κ_i⁻¹ p` in the support set `C_j` of the `j`-th chart operator, the derivatives of `T ∘ κ_j ∘ κ_i⁻¹` of order
`≤ ℓ` are bounded by `C_τ C_T` whenever those of the smooth `T` are bounded by `C_T`. -/
theorem exists_bound_comp_chart_change (i j : A.ι) (ℓ : ℕ) :
    ∃ Cτ : ℝ, 0 ≤ Cτ ∧ ∀ T : (Fin n → ℝ) → ℝ, ContDiff ℝ ℓ T → ∀ CT : ℝ,
      (∀ k ≤ ℓ, ∀ w, ‖iteratedFDeriv ℝ k T w‖ ≤ CT) →
      ∀ p ∈ closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
        (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm p ∈
          (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j)).symm ''
            closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) (A.z j)) (A.r j - A.ρ j) →
        ∀ m ≤ ℓ, ‖iteratedFDeriv ℝ m
          (T ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j)) ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm) p‖ ≤ Cτ * CT := by
  set κi := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκi
  set κj := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) with hκj
  set τ := κj ∘ κi.symm with hτ
  set O := (κi.symm ≫ κj).source with hO
  have hOeq : O = κi.target ∩ κi.symm ⁻¹' κj.source := by rw [hO, PartialEquiv.trans_source]; rfl
  have hOo : IsOpen O := by
    rw [hOeq]
    exact (continuousOn_extChartAt_symm (A.z i)).isOpen_inter_preimage (isOpen_extChartAt_target _)
      (isOpen_extChartAt_source _)
  have hτs : ContDiffOn ℝ ∞ τ O := contDiffOn_ext_coord_change (A.z j) (A.z i)
  -- the compact set
  set Cj := κj.symm '' closedBall (κj (A.z j)) (A.r j - A.ρ j) with hCj
  have hCjsub : closedBall (κj (A.z j)) (A.r j - A.ρ j) ⊆ κj.target := fun p hp => A.mem_target_of_lt j (by
    rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_pos j])
  have hCjc : IsCompact Cj := (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm (A.z j)).mono hCjsub)
  have hCjs : Cj ⊆ κj.source := by rintro _ ⟨q, hq, rfl⟩; exact κj.map_target (hCjsub hq)
  have hBi : closedBall (κi (A.z i)) (A.ρ i) ⊆ κi.target := fun p hp => A.mem_target_of_lt i (by
    rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_lt_r i])
  set Q := closedBall (κi (A.z i)) (A.ρ i) ∩ κi.symm ⁻¹' Cj with hQ
  have hQc : IsCompact Q := (isCompact_closedBall _ _).of_isClosed_subset
    (((continuousOn_extChartAt_symm (A.z i)).mono hBi).preimage_isClosed_of_isClosed isClosed_closedBall
      hCjc.isClosed) inter_subset_left
  have hQO : Q ⊆ O := fun p hp => by rw [hOeq]; exact ⟨hBi hp.1, hCjs hp.2⟩
  obtain ⟨Mτ, hMτ0, hMτ⟩ := exists_bound_iteratedFDerivWithin_vec hOo.uniqueDiffOn hτs hQc hQO ℓ
  set D := max 1 Mτ with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨ℓ.factorial * D ^ ℓ, by positivity, fun T hT CT hCT p hp hpC m hm => ?_⟩
  have hpQ : p ∈ Q := ⟨hp, hpC⟩
  have hpO := hQO hpQ
  have hCT0 : 0 ≤ CT := (norm_nonneg _).trans (hCT 0 (Nat.zero_le _) 0)
  rw [← iteratedFDerivWithin_of_isOpen m hOo hpO]
  have h := norm_iteratedFDerivWithin_comp_le (N := ℓ) (g := T) (f := τ) (t := univ) hT.contDiffOn
    (hτs.of_le (by exact_mod_cast le_top)) (n := m) (by exact_mod_cast hm) uniqueDiffOn_univ hOo.uniqueDiffOn (mapsTo_univ _ _) hpO
    (C := CT) (D := D) (fun k hk => by rw [iteratedFDerivWithin_univ]; exact hCT k (hk.trans hm) _)
    (fun k hk1 hk => ((hMτ k (hk.trans hm) p hpQ).trans (le_max_right _ _)).trans (le_self_pow₀ hD1 (by omega)))
  refine h.trans ?_
  have h1 : (m.factorial : ℝ) ≤ ℓ.factorial := by exact_mod_cast Nat.factorial_le hm
  have h2 : D ^ m ≤ D ^ ℓ := pow_le_pow_right₀ hD1 hm
  calc (m.factorial : ℝ) * CT * D ^ m ≤ ℓ.factorial * CT * D ^ ℓ := by gcongr
    _ = _ := by ring

/-- **Bounds of the chart operators**: there is `C_T` with `‖D^m T_j f(w)‖ ≤ C_T B` for `m ≤ ℓ`, all `w`,
`t ∈ (0, 1]`, whenever `f` has `C^ℓ` bound `B` in the atlas charts. -/
theorem exists_chartOp_bound [CompactSpace M] (j : A.ι) (ℓ : ℕ) :
    ∃ CT : ℝ, 0 ≤ CT ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ f → ∀ B : ℝ,
      A.IsCBound ℓ f B → ContDiff ℝ ℓ (A.chartOp j t f) ∧ ∀ m ≤ ℓ, ∀ w, ‖iteratedFDeriv ℝ m (A.chartOp j t f) w‖ ≤ CT * B := by
  obtain ⟨Cb, hCb0, hCb⟩ := A.exists_baseDensity_deriv_bound j ℓ
  have hop := fun m => A.operator_bound j m
  choose Co hCo0 hCo using hop
  refine ⟨(∑ m ∈ Finset.range (ℓ + 1), Co m) * Cb, by
    have := Finset.sum_nonneg fun m (_ : m ∈ Finset.range (ℓ + 1)) => hCo0 m; positivity,
    fun t ht f hf B hB => ?_⟩
  have hF := A.contDiff_baseDensity j hf
  have hF0 : ∀ p, A.ρ j ≤ ‖p - extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) (A.z j)‖ → A.baseDensity j f p = 0 := by
    intro p hp
    refine A.baseDensity_eq_zero j f fun hpK => ?_
    obtain ⟨y, hy, rfl⟩ := hpK
    have := (A.subordinate j hy).2
    rw [mem_preimage, mem_ball, dist_eq_norm] at this; linarith
  have hFb := hCb f hf B (fun k hk p hp => hB j k hk p hp)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB j 0 (Nat.zero_le _) _ (mem_closedBall_self (A.ρ_pos j).le))
  refine ⟨(hCo ℓ t ht _ hF hF0 (Cb * B) fun k hk p => hFb k hk p).1, fun m hm w => ?_⟩
  have h := (hCo m t ht _ (hF.of_le (by exact_mod_cast hm)) hF0 (Cb * B) fun k hk p => hFb k (hk.trans hm) p).2 w
  have h1 : Co m ≤ ∑ m' ∈ Finset.range (ℓ + 1), Co m' :=
    Finset.single_le_sum (f := Co) (fun m _ => hCo0 m) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  calc ‖iteratedFDeriv ℝ m (A.chartOp j t f) w‖ ≤ Co m * (Cb * B) := h
    _ ≤ (∑ m' ∈ Finset.range (ℓ + 1), Co m') * (Cb * B) := by gcongr
    _ = _ := by ring

open scoped Classical in
/-- **The parametrix operators are bounded on `C^ℓ(M)` uniformly in `t ∈ (0, 1]`**: if `f` has `C^ℓ` bound `B` in
the atlas charts, `K_t f` has `C^ℓ` bound `C B`. -/
theorem kernelOp_isCBound [CompactSpace M] (ℓ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ f → ∀ B : ℝ,
      A.IsCBound ℓ f B → A.IsCBound ℓ (A.kernelOp t f) (C * B) := by
  have hT := fun j => A.exists_chartOp_bound j ℓ
  choose CT hCT0 hCT using hT
  have hτ := fun ij : A.ι × A.ι => A.exists_bound_comp_chart_change ij.1 ij.2 ℓ
  choose Cτ hCτ0 hCτ using hτ
  refine ⟨∑ i, ∑ j, Cτ (i, j) * CT j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hCτ0 _) (hCT0 j), fun t ht f hf B hB i m hm p hp => ?_⟩
  have ht0 : 0 < t := ht.1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i 0 (Nat.zero_le _) _ (mem_closedBall_self (A.ρ_pos i).le))
  set κi := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκi
  have hBi : closedBall (κi (A.z i)) (A.ρ i) ⊆ κi.target := fun p hp => A.mem_target_of_lt i (by
    rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_lt_r i])
  have hpt := hBi hp
  -- the representation through the chart operators
  set S : A.ι → (Fin n → ℝ) → ℝ := fun j q =>
    if κi.symm q ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j)).source then
      A.chartOp j t f (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) (κi.symm q)) else 0 with hS
  have hrep : A.kernelOp t f ∘ κi.symm = fun q => ∑ j, S j q := funext fun q => by
    simp only [Function.comp_apply, hS]; exact A.kernelOp_eq ht0 hf.continuous _
  -- each `S j` near `p`: a smooth formula on an open set
  have hloc : ∀ j, ∃ V : Set (Fin n → ℝ), IsOpen V ∧ p ∈ V ∧ ContDiffOn ℝ ℓ (S j) V ∧
      ‖iteratedFDeriv ℝ m (S j) p‖ ≤ Cτ (i, j) * CT j * B := by
    intro j
    set κj := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) with hκj
    set Cj := κj.symm '' closedBall (κj (A.z j)) (A.r j - A.ρ j) with hCj
    have hCjsub : closedBall (κj (A.z j)) (A.r j - A.ρ j) ⊆ κj.target := fun p hp => A.mem_target_of_lt j (by
      rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_pos j])
    have hCjc : IsCompact Cj := (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm (A.z j)).mono hCjsub)
    have hCjs : Cj ⊆ κj.source := by rintro _ ⟨q, hq, rfl⟩; exact κj.map_target (hCjsub hq)
    obtain ⟨hTs, hTb⟩ := hCT j t ht f hf B hB
    -- `S j` vanishes where `κ_i⁻¹ q ∉ C_j`
    have hS0 : ∀ q, κi.symm q ∉ Cj → S j q = 0 := by
      intro q hq
      simp only [hS]
      split_ifs with hqs
      · refine A.chartOp_eq_zero j t f ?_
        by_contra hle; push Not at hle
        exact hq ⟨κj (κi.symm q), by rw [mem_closedBall, dist_eq_norm]; exact hle, κj.left_inv hqs⟩
      · rfl
    set O := κi.target ∩ κi.symm ⁻¹' κj.source with hO
    have hOo : IsOpen O := (continuousOn_extChartAt_symm (A.z i)).isOpen_inter_preimage
      (isOpen_extChartAt_target _) (isOpen_extChartAt_source _)
    by_cases hpC : κi.symm p ∈ Cj
    · have hpO : p ∈ O := ⟨hpt, hCjs hpC⟩
      have hSeq : ∀ q ∈ O, S j q = (A.chartOp j t f ∘ κj ∘ κi.symm) q := fun q hq => by
        simp only [hS, Function.comp_apply]; exact ite_eq_left_of_eq_true _ _ (eq_true hq.2)
      have hτs : ContDiffOn ℝ ∞ (κj ∘ κi.symm) O := by
        have := contDiffOn_ext_coord_change (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞) (A.z j) (A.z i)
        rwa [PartialEquiv.trans_source] at this
      refine ⟨O, hOo, hpO, ((hTs.comp_contDiffOn (hτs.of_le (by exact_mod_cast le_top))).congr
        fun q hq => hSeq q hq), ?_⟩
      have hev : S j =ᶠ[𝓝 p] (A.chartOp j t f ∘ κj ∘ κi.symm) := Filter.eventually_of_mem (hOo.mem_nhds hpO) hSeq
      rw [(hev.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
      have := hCτ (i, j) (A.chartOp j t f) hTs (CT j * B) (fun k hk w => hTb k hk w) p hp hpC m hm
      calc _ ≤ Cτ (i, j) * (CT j * B) := this
        _ = _ := by ring
    · set V := κi.target ∩ κi.symm ⁻¹' Cjᶜ with hV
      have hVo : IsOpen V := (continuousOn_extChartAt_symm (A.z i)).isOpen_inter_preimage
        (isOpen_extChartAt_target _) hCjc.isClosed.isOpen_compl
      have hpV : p ∈ V := ⟨hpt, hpC⟩
      have hSV : ∀ q ∈ V, S j q = 0 := fun q hq => hS0 q hq.2
      refine ⟨V, hVo, hpV, (contDiffOn_const (c := (0 : ℝ))).congr fun q hq => hSV q hq, ?_⟩
      have hev : S j =ᶠ[𝓝 p] fun _ => (0 : ℝ) := Filter.eventually_of_mem (hVo.mem_nhds hpV) hSV
      rw [(hev.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg (hCτ0 _) (hCT0 j)) hB0
  choose V hVo hpV hSs hSb using hloc
  set W := ⋂ j, V j with hW
  have hWo : IsOpen W := isOpen_iInter_of_finite hVo
  have hpW : p ∈ W := mem_iInter.2 hpV
  have hWs : ∀ j, ContDiffOn ℝ ℓ (S j) W := fun j => (hSs j).mono (iInter_subset _ j)
  rw [hrep, ← iteratedFDerivWithin_of_isOpen m hWo hpW,
    show (fun q => ∑ j, S j q) = ∑ j, S j from funext fun q => by simp [Finset.sum_apply],
    iteratedFDerivWithin_sum_apply (f := S) hWo.uniqueDiffOn hpW
      (fun j _ => ((hWs j).of_le (by exact_mod_cast hm)) p hpW)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖iteratedFDerivWithin ℝ m (S j) W p‖ = ∑ j, ‖iteratedFDeriv ℝ m (S j) p‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [iteratedFDerivWithin_of_isOpen m hWo hpW]
    _ ≤ ∑ j, Cτ (i, j) * CT j * B := Finset.sum_le_sum fun j _ => hSb j
    _ = (∑ j, Cτ (i, j) * CT j) * B := by rw [Finset.sum_mul]
    _ ≤ (∑ i', ∑ j, Cτ (i', j) * CT j) * B :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i' => ∑ j, Cτ (i', j) * CT j)
          (fun i' _ => Finset.sum_nonneg fun j _ => mul_nonneg (hCτ0 _) (hCT0 j)) (Finset.mem_univ i)) hB0

end ParametrixAtlas

end Lightlike
