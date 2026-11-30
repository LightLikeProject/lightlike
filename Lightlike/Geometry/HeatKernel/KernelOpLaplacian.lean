import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldKernelChart
import Lightlike.Geometry.HeatKernel.LeviRegularity
import Lightlike.Geometry.HeatKernel.CoordDensityDeriv
import Lightlike.Geometry.HeatKernel.ManifoldHeatErrorCont

/-!
# The Laplacian of the parametrix operators

The coordinate Laplacian commutes with a dominated integral of smooth functions
(`Lightlike.IsCoordMetric.coordLaplacian_integral`): it is a linear expression in the first and second partial
derivatives (`Lightlike.IsCoordMetric.coordLaplacian_eq_sum`), and these go under the integral
(`Lightlike.iteratedFDerivWithin_integral_of_dominated`). For the manifold parametrix this gives
`Δ_x ∫ H(τ, x, z) f(z) dvol(z) = ∫ Δ_x H(τ, x, z) f(z) dvol(z)` for `τ > 0` and continuous `f`
(`Lightlike.ParametrixAtlas.laplaceBeltrami_kernelOp`): the Laplacian part of Duhamel's formula (Liu Bo,
*Note on Global Analysis on Manifolds*, Lemma 3.2.5, p. 115, read).
-/

open Set Filter Metric MeasureTheory Manifold
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

section Coord

variable {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}

/-- The first partial derivative is the first iterated derivative on a basis vector. -/
theorem pd_eq_iteratedFDeriv_one {F : (Fin n → ℝ) → ℝ} (j : Fin n) (y : Fin n → ℝ) :
    pd j F y = iteratedFDeriv ℝ 1 F y (fun _ => Pi.single j 1) := by
  rw [iteratedFDeriv_one_apply]; rfl

/-- The second partial derivative is the second iterated derivative on two basis vectors. -/
theorem pd_pd_eq_iteratedFDeriv_two {V : Set (Fin n → ℝ)} (hV : IsOpen V) {F : (Fin n → ℝ) → ℝ}
    (hF : ContDiffOn ℝ 2 F V) {y : Fin n → ℝ} (hy : y ∈ V) (i j : Fin n) :
    pd i (pd j F) y = iteratedFDeriv ℝ 2 F y ![Pi.single i 1, Pi.single j 1] := by
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ F) y :=
    ((hF.fderiv_of_isOpen hV (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero y hy).differentiableAt
      (hV.mem_nhds hy)
  unfold pd
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- **The coordinate Laplacian commutes with a dominated integral of smooth functions** on an open set `V ⊆ U`. -/
theorem IsCoordMetric.coordLaplacian_integral (hg : IsCoordMetric g U) {V : Set (Fin n → ℝ)} (hV : IsOpen V)
    (hVU : V ⊆ U) {G : (Fin n → ℝ) → Ω → ℝ} (hG : ∀ q, ContDiffOn ℝ ∞ (fun a => G a q) V)
    (hF : ContDiffOn ℝ ∞ (fun a => ∫ q, G a q ∂ν) V)
    (hmeas : ∀ m ≤ 2, ∀ a ∈ V, AEStronglyMeasurable (fun q => iteratedFDerivWithin ℝ m (fun a => G a q) V a) ν)
    {b : Ω → ℝ} (hb : Integrable b ν)
    (hbd : ∀ m ≤ 2, ∀ q, ∀ a ∈ V, ‖iteratedFDerivWithin ℝ m (fun a => G a q) V a‖ ≤ b q)
    {y : Fin n → ℝ} (hy : y ∈ V) :
    coordLaplacian g (fun a => ∫ q, G a q ∂ν) y = ∫ q, coordLaplacian g (fun a => G a q) y ∂ν := by
  have hgV := hg.mono hV hVU
  have hG2 : ∀ q, ContDiffOn ℝ 2 (fun a => G a q) V := fun q => (hG q).of_le (by norm_num)
  have hdom := fun m (hm : m ≤ 2) => iteratedFDerivWithin_integral_of_dominated (ν := ν) hV
    (Eventually.of_forall hG2) hmeas hb (fun m hm => Eventually.of_forall (hbd m hm)) hm hy
  have hint : ∀ m ≤ 2, Integrable (fun q => iteratedFDerivWithin ℝ m (fun a => G a q) V y) ν := fun m hm =>
    hb.mono' (hmeas m hm y hy) (Eventually.of_forall fun q => hbd m hm q y hy)
  -- the partial derivatives go under the integral
  have hP : ∀ j, pd j (fun a => ∫ q, G a q ∂ν) y = ∫ q, pd j (fun a => G a q) y ∂ν := by
    intro j
    rw [pd_eq_iteratedFDeriv_one, ← iteratedFDerivWithin_of_isOpen 1 hV hy, hdom 1 (by norm_num),
      ContinuousMultilinearMap.integral_apply (hint 1 (by norm_num))]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only
    rw [iteratedFDerivWithin_of_isOpen 1 hV hy, ← pd_eq_iteratedFDeriv_one]
  have hQ : ∀ i j, pd i (pd j (fun a => ∫ q, G a q ∂ν)) y = ∫ q, pd i (pd j (fun a => G a q)) y ∂ν := by
    intro i j
    rw [pd_pd_eq_iteratedFDeriv_two hV (hF.of_le (by norm_num)) hy,
      ← iteratedFDerivWithin_of_isOpen 2 hV hy, hdom 2 le_rfl,
      ContinuousMultilinearMap.integral_apply (hint 2 le_rfl)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only
    rw [iteratedFDerivWithin_of_isOpen 2 hV hy, ← pd_pd_eq_iteratedFDeriv_two hV (hG2 q) hy]
  have hPi : ∀ j, Integrable (fun q => pd j (fun a => G a q) y) ν := fun j => by
    have := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Fin n → ℝ) ℝ (fun _ => Pi.single j 1)).integrable_comp
      (hint 1 (by norm_num))
    refine this.congr (Eventually.of_forall fun q => ?_)
    simp only [ContinuousMultilinearMap.apply_apply]
    rw [iteratedFDerivWithin_of_isOpen 1 hV hy, ← pd_eq_iteratedFDeriv_one]
  have hQi : ∀ i j, Integrable (fun q => pd i (pd j (fun a => G a q)) y) ν := fun i j => by
    have := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Fin n → ℝ) ℝ ![Pi.single i 1, Pi.single j 1]).integrable_comp
      (hint 2 le_rfl)
    refine this.congr (Eventually.of_forall fun q => ?_)
    simp only [ContinuousMultilinearMap.apply_apply]
    rw [iteratedFDerivWithin_of_isOpen 2 hV hy, ← pd_pd_eq_iteratedFDeriv_two hV (hG2 q) hy]
  -- the non-divergence form on both sides
  rw [hgV.coordLaplacian_eq_sum hF hy]
  have hE : ∀ q, coordLaplacian g (fun a => G a q) y =
      -∑ i, (pd i (coordDensity g) y / coordDensity g y * ∑ j, (g y)⁻¹ i j * pd j (fun a => G a q) y +
        ∑ j, (pd i (fun z => (g z)⁻¹ i j) y * pd j (fun a => G a q) y +
          (g y)⁻¹ i j * pd i (pd j (fun a => G a q)) y)) := fun q => hgV.coordLaplacian_eq_sum (hG q) hy
  simp_rw [hE, hP, hQ]
  have hI1 : ∀ i, Integrable (fun q => pd i (coordDensity g) y / coordDensity g y *
      ∑ j, (g y)⁻¹ i j * pd j (fun a => G a q) y) ν := fun i =>
    (integrable_finsetSum _ fun j _ => (hPi j).const_mul _).const_mul _
  have hI2 : ∀ i, Integrable (fun q => ∑ j, (pd i (fun z => (g z)⁻¹ i j) y * pd j (fun a => G a q) y +
      (g y)⁻¹ i j * pd i (pd j (fun a => G a q)) y)) ν := fun i =>
    integrable_finsetSum _ fun j _ => ((hPi j).const_mul _).add ((hQi i j).const_mul _)
  rw [integral_neg, integral_finsetSum (f := fun i q =>
      pd i (coordDensity g) y / coordDensity g y * ∑ j, (g y)⁻¹ i j * pd j (fun a => G a q) y +
        ∑ j, (pd i (fun z => (g z)⁻¹ i j) y * pd j (fun a => G a q) y +
          (g y)⁻¹ i j * pd i (pd j (fun a => G a q)) y)) _ fun i _ => (hI1 i).add (hI2 i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (hI1 i) (hI2 i), integral_const_mul,
    integral_finsetSum (f := fun j q => (g y)⁻¹ i j * pd j (fun a => G a q) y) _ fun j _ => (hPi j).const_mul _,
    integral_finsetSum (f := fun j q => pd i (fun z => (g z)⁻¹ i j) y * pd j (fun a => G a q) y +
      (g y)⁻¹ i j * pd i (pd j (fun a => G a q)) y) _ fun j _ => ((hPi j).const_mul _).add ((hQi i j).const_mul _)]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_add ((hPi j).const_mul _) ((hQi i j).const_mul _), integral_const_mul, integral_const_mul]

end Coord

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)

/-- The chart derivatives in `x` of the parametrix at a fixed time are continuous in `z`. -/
theorem continuous_kernel_deriv {τ : ℝ} (hτ : 0 < τ) (x₀ : M) (m : ℕ) {a : Fin n → ℝ}
    (ha : a ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target) :
    Continuous (fun z => iteratedFDeriv ℝ m (fun a' => A.kernel τ ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm a') z) a) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨i', hzi'⟩ := A.exists_mem_source z₀
  set κ₀ := extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ with hκ₀
  set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
  set f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p => A.kernel τ (κ₀.symm p.1) (κi'.symm p.2) with hf
  set V := κ₀.target ×ˢ κi'.target with hV
  have hVo : IsOpen V := (isOpen_extChartAt_target _).prod (isOpen_extChartAt_target _)
  have hfs : ContDiffOn ℝ ∞ f V :=
    (A.contDiffOn_kernel_chart x₀ i').comp
      (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) => ((τ, p) : ℝ × (Fin n → ℝ) × (Fin n → ℝ)))
      (contDiffOn_const.prodMk contDiffOn_id) fun p hp => ⟨hτ, hp⟩
  have hc := continuousOn_iteratedFDeriv_slice hVo hfs (m := m) (by exact_mod_cast le_top)
  have hpe : (a, κi' z₀) ∈ V := ⟨ha, κi'.map_source hzi'⟩
  have hec : ContinuousAt (fun z : M => ((a, κi' z) : (Fin n → ℝ) × (Fin n → ℝ))) z₀ :=
    continuousAt_const.prodMk (continuousAt_extChartAt' hzi')
  refine ContinuousAt.congr ((hc.continuousAt (hVo.mem_nhds hpe)).comp
    (f := fun z : M => ((a, κi' z) : (Fin n → ℝ) × (Fin n → ℝ))) hec) ?_
  refine Filter.eventually_of_mem ((isOpen_extChartAt_source _).mem_nhds hzi') fun z hz => ?_
  simp only [Function.comp_apply, hf]
  congr 1
  funext a'
  rw [κi'.left_inv hz]

/-- **Uniform chart bounds of the parametrix in `x`**: near every point of a chart target and at a fixed time
`τ > 0`, the chart derivatives in `x` of order `≤ ℓ` of `H(τ, x, z)` are bounded uniformly in `z`. -/
theorem exists_kernel_deriv_bound [CompactSpace M] {τ : ℝ} (hτ : 0 < τ) (x₀ : M) {a₀ : Fin n → ℝ}
    (ha₀ : a₀ ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target) :
    ∃ δ > 0, closedBall a₀ δ ⊆ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target ∧ ∀ ℓ : ℕ, ∃ C : ℝ, ∀ m ≤ ℓ, ∀ z : M,
      ∀ a ∈ closedBall a₀ δ,
        ‖iteratedFDeriv ℝ m (fun a' => A.kernel τ ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm a') z) a‖ ≤ C := by
  set κ₀ := extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ with hκ₀
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target x₀) a₀ ha₀
  refine ⟨ε / 2, by linarith, (closedBall_subset_ball (by linarith)).trans hεs, fun ℓ => ?_⟩
  have hδ : closedBall a₀ (ε / 2) ⊆ κ₀.target := (closedBall_subset_ball (by linarith)).trans hεs
  have hb := fun i' : A.ι => by
    set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
    set f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p => A.kernel τ (κ₀.symm p.1) (κi'.symm p.2) with hf
    set V := κ₀.target ×ˢ κi'.target with hV
    have hVo : IsOpen V := (isOpen_extChartAt_target _).prod (isOpen_extChartAt_target _)
    have hfs : ContDiffOn ℝ ∞ f V :=
      (A.contDiffOn_kernel_chart x₀ i').comp
        (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) => ((τ, p) : ℝ × (Fin n → ℝ) × (Fin n → ℝ)))
        (contDiffOn_const.prodMk contDiffOn_id) fun p hp => ⟨hτ, hp⟩
    have hBi' : closedBall (κi' (A.z i')) (A.ρ i') ⊆ κi'.target := fun p hp => A.mem_target_of_lt i' (by
      rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_lt_r i'])
    have hK : IsCompact (closedBall a₀ (ε / 2) ×ˢ closedBall (κi' (A.z i')) (A.ρ i')) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hKV : closedBall a₀ (ε / 2) ×ˢ closedBall (κi' (A.z i')) (A.ρ i') ⊆ V := prod_mono hδ hBi'
    have hcs : ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∑ m ∈ Finset.range (ℓ + 1), ‖iteratedFDeriv ℝ m (fun a' => f (a', p.2)) p.1‖) V :=
      continuousOn_finsetSum _ fun m _ =>
        (continuousOn_iteratedFDeriv_slice hVo hfs (m := m) (by exact_mod_cast le_top)).norm
    exact (hK.exists_bound_of_continuousOn (hcs.mono hKV) :
      ∃ C, ∀ p ∈ closedBall a₀ (ε / 2) ×ˢ closedBall (κi' (A.z i')) (A.ρ i'), ‖∑ m ∈ Finset.range (ℓ + 1),
        ‖iteratedFDeriv ℝ m (fun a' => f (a', p.2)) p.1‖‖ ≤ C)
  choose C hC using hb
  refine ⟨∑ i', |C i'|, fun m hm z a ha => ?_⟩
  obtain ⟨i', hzi', hzb⟩ := A.exists_mem_ball z
  set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
  have h := hC i' (a, κi' z) ⟨ha, ball_subset_closedBall hzb⟩
  have hfun : (fun a' => A.kernel τ (κ₀.symm a') z) = fun a' => A.kernel τ (κ₀.symm a') (κi'.symm (κi' z)) := by
    funext a'; rw [κi'.left_inv hzi']
  rw [hfun]
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
  have h1 : ‖iteratedFDeriv ℝ m (fun a' => A.kernel τ (κ₀.symm a') (κi'.symm (κi' z))) a‖ ≤
      ∑ m' ∈ Finset.range (ℓ + 1), ‖iteratedFDeriv ℝ m' (fun a' => A.kernel τ (κ₀.symm a') (κi'.symm (κi' z))) a‖ :=
    Finset.single_le_sum (f := fun m' => ‖iteratedFDeriv ℝ m' (fun a' => A.kernel τ (κ₀.symm a')
      (κi'.symm (κi' z))) a‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  have h2 : C i' ≤ ∑ i'', |C i''| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i'' => |C i''|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i'))
  linarith

variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]

/-- **The Laplacian of the parametrix operators**: for `τ > 0` and `f` continuous,
`Δ_x ∫ H(τ, x, z) f(z) dvol(z) = ∫ Δ_x H(τ, x, z) f(z) dvol(z)`. -/
theorem laplaceBeltrami_kernelOp [CompactSpace M] {τ : ℝ} (hτ : 0 < τ) {f : M → ℝ} (hf : Continuous f) (x : M) :
    (NondegMetric.ofRiemannian hR).laplaceBeltrami (A.kernelOp τ f) x =
      ∫ z, (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x' => A.kernel τ x' z) x * f z
        ∂(NondegMetric.ofRiemannian hR).volumeMeasure := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) x with hκ
  set a₀ := κ x with ha₀
  have ha₀t : a₀ ∈ κ.target := κ.map_source (mem_extChartAt_source x)
  have hg := (NondegMetric.ofRiemannian_isRiemMetric hR x).coord.toLightlike
  obtain ⟨δ, hδ, hδs, hC⟩ := A.exists_kernel_deriv_bound hτ x ha₀t
  obtain ⟨Bf, hBf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  set V := ball a₀ δ with hV
  have hVo : IsOpen V := isOpen_ball
  have hVt : V ⊆ κ.target := ball_subset_closedBall.trans hδs
  have hy : a₀ ∈ V := mem_ball_self hδ
  -- the integrand in the chart
  set G : (Fin n → ℝ) → M → ℝ := fun a z => f z * A.kernel τ (κ.symm a) z with hG
  have hks : ∀ z, ContDiffOn ℝ ∞ (fun a => A.kernel τ (κ.symm a) z) κ.target := fun z => by
    obtain ⟨i', hzi'⟩ := A.exists_mem_source z
    set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
    have h := (A.contDiffOn_kernel_chart x i').comp
      (f := fun a : Fin n → ℝ => ((τ, a, κi' z) : ℝ × (Fin n → ℝ) × (Fin n → ℝ)))
      (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const)) fun a ha => ⟨hτ, ha, κi'.map_source hzi'⟩
    refine h.congr fun a _ => ?_
    simp only [Function.comp_apply]
    rw [κi'.left_inv hzi']
  have hGs : ∀ z, ContDiffOn ℝ ∞ (fun a => G a z) V := fun z => (contDiffOn_const.mul (hks z)).mono hVt
  have hGd : ∀ z, ∀ m, ∀ a ∈ V, iteratedFDerivWithin ℝ m (fun a => G a z) V a =
      f z • iteratedFDeriv ℝ m (fun a' => A.kernel τ (κ.symm a') z) a := fun z m a ha => by
    have h := iteratedFDerivWithin_const_smul_apply (a := f z) (f := fun a' => A.kernel τ (κ.symm a') z) (i := m)
      ((((hks z).mono hVt).of_le (m := (m : WithTop ℕ∞)) (by exact_mod_cast le_top)) a ha) hVo.uniqueDiffOn ha
    have h2 : iteratedFDerivWithin ℝ m (fun a' => A.kernel τ (κ.symm a') z) V a =
        iteratedFDeriv ℝ m (fun a' => A.kernel τ (κ.symm a') z) a := iteratedFDerivWithin_of_isOpen m hVo ha
    rw [h2] at h
    exact h
  have hmeas : ∀ m, ∀ a ∈ V, AEStronglyMeasurable (fun z => iteratedFDerivWithin ℝ m (fun a => G a z) V a) μ :=
    fun m a ha => ((hf.smul (A.continuous_kernel_deriv hτ x m (hVt ha))).congr fun z =>
      (hGd z m a ha).symm).aestronglyMeasurable
  have hbd : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ m ≤ ℓ, ∀ z, ∀ a ∈ V, ‖iteratedFDerivWithin ℝ m (fun a => G a z) V a‖ ≤ C :=
    fun ℓ => by
      obtain ⟨C, hC⟩ := hC ℓ
      refine ⟨Bf * C, fun m hm z a ha => ?_⟩
      rw [hGd z m a ha, norm_smul]
      exact mul_le_mul (hBf z (mem_univ _)) (hC m hm z a (ball_subset_closedBall ha)) (norm_nonneg _)
        ((norm_nonneg _).trans (hBf z (mem_univ _)))
  have hF : ContDiffOn ℝ ∞ (fun a => ∫ z, G a z ∂μ) V := by
    refine contDiffOn_infty.2 fun ℓ => ?_
    obtain ⟨C, hC⟩ := hbd ℓ
    exact contDiffOn_integral_of_dominated hVo (Eventually.of_forall fun z => (hGs z).of_le (by exact_mod_cast le_top))
      (fun m _ a ha => hmeas m a ha) (integrable_const C) (fun m hm => Eventually.of_forall fun z a ha => hC m hm z a ha)
  obtain ⟨C2, hC2⟩ := hbd 2
  have hcomm := hg.coordLaplacian_integral (ν := μ) hVo hVt hGs hF (fun m _ a ha => hmeas m a ha)
    (integrable_const C2) (fun m hm z a ha => hC2 m hm z a ha) hy
  -- back to the manifold
  have hL : (NondegMetric.ofRiemannian hR).laplaceBeltrami (A.kernelOp τ f) x =
      coordLaplacian ((NondegMetric.ofRiemannian hR).coordMetric x) (fun a => ∫ z, G a z ∂μ) a₀ := by
    rw [NondegMetric.laplaceBeltrami, NondegMetric.laplaceCoord_eq_coordLaplacian]
    congr 1
    funext a
    simp only [Function.comp_apply, kernelOp, hG]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [hL, hcomm]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [hG]
  rw [hg.coordLaplacian_const_mul (f z) (hks z) ha₀t, mul_comm]
  rfl

/-- **The heat error of the parametrix operators**: for `τ > 0` and `f` continuous,
`∂_τ K_τ f(x) + Δ_x K_τ f(x) = ∫ R(τ, x, z) f(z) dvol(z)` with `R = ∂_t H + Δ_x H` the heat error of the parametrix. -/
theorem kernelOp_heat [CompactSpace M] {τ : ℝ} (hτ : 0 < τ) {f : M → ℝ} (hf : Continuous f) (x : M) :
    ∃ D, HasDerivAt (fun s => A.kernelOp s f x) D τ ∧
      D + (NondegMetric.ofRiemannian hR).laplaceBeltrami (A.kernelOp τ f) x =
        ∫ z, A.heatErr τ x z * f z ∂(NondegMetric.ofRiemannian hR).volumeMeasure := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  refine ⟨_, A.hasDerivAt_kernelOp hτ hf x, ?_⟩
  rw [A.laplaceBeltrami_kernelOp hτ hf x]
  obtain ⟨-, hdc⟩ := A.hasDerivAt_kernel_time x
  have hcd : Continuous fun z => deriv (fun s' => A.kernel s' x z) τ :=
    continuousOn_univ.1 (hdc.comp (f := fun z : M => ((τ, z) : ℝ × M))
      (continuous_const.prodMk continuous_id).continuousOn fun z _ => ⟨hτ, mem_univ _⟩)
  have hRc : Continuous fun z => A.heatErr τ x z :=
    continuousOn_univ.1 (A.continuousOn_heatErr.comp (f := fun z : M => ((τ, x, z) : ℝ × M × M))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn fun z _ => ⟨hτ, mem_univ _⟩)
  have hLc : Continuous fun z => (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x' => A.kernel τ x' z) x :=
    (hRc.sub hcd).congr fun z => by simp only [Pi.sub_apply, heatErr]; ring
  have hcpt : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF =>
    hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  rw [← integral_add (f := fun z => deriv (fun s' => A.kernel s' x z) τ * f z)
    (g := fun z => (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x' => A.kernel τ x' z) x * f z)
    (hcpt (hcd.mul hf)) (hcpt (hLc.mul hf))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [heatErr]
  ring

end ParametrixAtlas

end Lightlike
