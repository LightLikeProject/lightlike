import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldKernelChart
import Lightlike.Geometry.HeatKernel.LeviRegularity
import Lightlike.Geometry.HeatKernel.CoordDensityDeriv
import Lightlike.Geometry.HeatKernel.ManifoldHeatErrorCont

/-!
# The Laplacian of the parametrix operators

The coordinate Laplacian commutes with a dominated integral of smooth functions
(`Lightlike.IsCoordMetric.coordLaplacian_integral`, for `C²` integrands): it is a linear expression in the first and second partial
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

/-- **The coordinate Laplacian commutes with a dominated integral of `C²` functions** on an open set `V ⊆ U`. -/
theorem IsCoordMetric.coordLaplacian_integral (hg : IsCoordMetric g U) {V : Set (Fin n → ℝ)} (hV : IsOpen V)
    (hVU : V ⊆ U) {G : (Fin n → ℝ) → Ω → ℝ} (hG : ∀ q, ContDiffOn ℝ 2 (fun a => G a q) V)
    (hF : ContDiffOn ℝ 2 (fun a => ∫ q, G a q ∂ν) V)
    (hmeas : ∀ m ≤ 2, ∀ a ∈ V, AEStronglyMeasurable (fun q => iteratedFDerivWithin ℝ m (fun a => G a q) V a) ν)
    {b : Ω → ℝ} (hb : Integrable b ν)
    (hbd : ∀ m ≤ 2, ∀ q, ∀ a ∈ V, ‖iteratedFDerivWithin ℝ m (fun a => G a q) V a‖ ≤ b q)
    {y : Fin n → ℝ} (hy : y ∈ V) :
    coordLaplacian g (fun a => ∫ q, G a q ∂ν) y = ∫ q, coordLaplacian g (fun a => G a q) y ∂ν := by
  have hgV := hg.mono hV hVU
  have hG2 : ∀ q, ContDiffOn ℝ 2 (fun a => G a q) V := hG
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
    rw [pd_pd_eq_iteratedFDeriv_two hV hF hy,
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

/-- The chart derivatives in `x` of the parametrix are jointly continuous in `(τ, z)` on `(0, ∞) × M`. -/
theorem continuousOn_kernel_deriv (x₀ : M) (m : ℕ) {a : Fin n → ℝ}
    (ha : a ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target) :
    ContinuousOn (fun p : ℝ × M =>
      iteratedFDeriv ℝ m (fun a' => A.kernel p.1 ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm a') p.2) a)
      (Ioi 0 ×ˢ univ) := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨i', hzi'⟩ := A.exists_mem_source p.2
  set κ₀ := extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ with hκ₀
  set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
  set f : (Fin n → ℝ) × (ℝ × (Fin n → ℝ)) → ℝ := fun q => A.kernel q.2.1 (κ₀.symm q.1) (κi'.symm q.2.2) with hf
  set V := κ₀.target ×ˢ (Ioi (0 : ℝ) ×ˢ κi'.target) with hV
  have hVo : IsOpen V := (isOpen_extChartAt_target _).prod (isOpen_Ioi.prod (isOpen_extChartAt_target _))
  have hfs : ContDiffOn ℝ ∞ f V :=
    (A.contDiffOn_kernel_chart x₀ i').comp
      (f := fun q : (Fin n → ℝ) × (ℝ × (Fin n → ℝ)) => ((q.2.1, (q.1, q.2.2)) : ℝ × (Fin n → ℝ) × (Fin n → ℝ)))
      (by fun_prop : ContDiff ℝ ∞ _).contDiffOn fun q hq => ⟨hq.2.1, hq.1, hq.2.2⟩
  have hc := continuousOn_iteratedFDeriv_slice hVo hfs (m := m) (by exact_mod_cast le_top)
  set e : ℝ × M → (Fin n → ℝ) × (ℝ × (Fin n → ℝ)) := fun p => (a, (p.1, κi' p.2)) with he
  have hpe : e p ∈ V := ⟨ha, hp.1, κi'.map_source hzi'⟩
  have hec : ContinuousAt e p :=
    continuousAt_const.prodMk (continuous_fst.continuousAt.prodMk
      (ContinuousAt.comp (g := κi') (f := Prod.snd) (continuousAt_extChartAt' hzi') continuous_snd.continuousAt))
  have hO : IsOpen {p' : ℝ × M | p'.2 ∈ κi'.source} := (isOpen_extChartAt_source _).preimage continuous_snd
  refine ContinuousAt.congr ((hc.continuousAt (hVo.mem_nhds hpe)).comp hec) ?_
  refine Filter.eventually_of_mem (hO.mem_nhds hzi') fun p' hp' => ?_
  simp only [Function.comp_apply, he, hf]
  congr 1
  funext a'
  rw [κi'.left_inv hp']

/-- The chart derivatives in `x` of the parametrix at a fixed time are continuous in `z`. -/
theorem continuous_kernel_deriv {τ : ℝ} (hτ : 0 < τ) (x₀ : M) (m : ℕ) {a : Fin n → ℝ}
    (ha : a ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target) :
    Continuous (fun z => iteratedFDeriv ℝ m (fun a' => A.kernel τ ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm a') z) a) :=
  continuousOn_univ.1 ((A.continuousOn_kernel_deriv x₀ m ha).comp (f := fun z : M => ((τ, z) : ℝ × M))
    (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ⟨hτ, mem_univ _⟩)

/-- **Uniform chart bounds of the parametrix in `x`**: near every point of a chart target and for times in a compact
interval `[τ₁, τ₂] ⊆ (0, ∞)`, the chart derivatives in `x` of order `≤ ℓ` of `H(τ, x, z)` are bounded uniformly in `τ`
and `z`. -/
theorem exists_kernel_deriv_bound [CompactSpace M] {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (x₀ : M) {a₀ : Fin n → ℝ}
    (ha₀ : a₀ ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target) :
    ∃ δ > 0, closedBall a₀ δ ⊆ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target ∧ ∀ ℓ : ℕ, ∃ C : ℝ, ∀ m ≤ ℓ,
      ∀ τ ∈ Icc τ₁ τ₂, ∀ z : M, ∀ a ∈ closedBall a₀ δ,
        ‖iteratedFDeriv ℝ m (fun a' => A.kernel τ ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm a') z) a‖ ≤ C := by
  set κ₀ := extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ with hκ₀
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target x₀) a₀ ha₀
  refine ⟨ε / 2, by linarith, (closedBall_subset_ball (by linarith)).trans hεs, fun ℓ => ?_⟩
  have hδ : closedBall a₀ (ε / 2) ⊆ κ₀.target := (closedBall_subset_ball (by linarith)).trans hεs
  have hb := fun i' : A.ι => by
    set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
    set f : (Fin n → ℝ) × (ℝ × (Fin n → ℝ)) → ℝ := fun q => A.kernel q.2.1 (κ₀.symm q.1) (κi'.symm q.2.2) with hf
    set V := κ₀.target ×ˢ (Ioi (0 : ℝ) ×ˢ κi'.target) with hV
    have hVo : IsOpen V := (isOpen_extChartAt_target _).prod (isOpen_Ioi.prod (isOpen_extChartAt_target _))
    have hfs : ContDiffOn ℝ ∞ f V :=
      (A.contDiffOn_kernel_chart x₀ i').comp
        (f := fun q : (Fin n → ℝ) × (ℝ × (Fin n → ℝ)) => ((q.2.1, (q.1, q.2.2)) : ℝ × (Fin n → ℝ) × (Fin n → ℝ)))
        (by fun_prop : ContDiff ℝ ∞ _).contDiffOn fun q hq => ⟨hq.2.1, hq.1, hq.2.2⟩
    have hBi' : closedBall (κi' (A.z i')) (A.ρ i') ⊆ κi'.target := fun p hp => A.mem_target_of_lt i' (by
      rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_lt_r i'])
    have hK : IsCompact (closedBall a₀ (ε / 2) ×ˢ (Icc τ₁ τ₂ ×ˢ closedBall (κi' (A.z i')) (A.ρ i'))) :=
      (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
    have hKV : closedBall a₀ (ε / 2) ×ˢ (Icc τ₁ τ₂ ×ˢ closedBall (κi' (A.z i')) (A.ρ i')) ⊆ V :=
      prod_mono hδ (prod_mono (fun τ hτ => show 0 < τ by linarith [hτ.1]) hBi')
    have hcs : ContinuousOn (fun p : (Fin n → ℝ) × (ℝ × (Fin n → ℝ)) =>
        ∑ m ∈ Finset.range (ℓ + 1), ‖iteratedFDeriv ℝ m (fun a' => f (a', p.2)) p.1‖) V :=
      continuousOn_finsetSum _ fun m _ =>
        (continuousOn_iteratedFDeriv_slice hVo hfs (m := m) (by exact_mod_cast le_top)).norm
    exact (hK.exists_bound_of_continuousOn (hcs.mono hKV) :
      ∃ C, ∀ p ∈ closedBall a₀ (ε / 2) ×ˢ (Icc τ₁ τ₂ ×ˢ closedBall (κi' (A.z i')) (A.ρ i')),
        ‖∑ m ∈ Finset.range (ℓ + 1), ‖iteratedFDeriv ℝ m (fun a' => f (a', p.2)) p.1‖‖ ≤ C)
  choose C hC using hb
  refine ⟨∑ i', |C i'|, fun m hm τ hτ z a ha => ?_⟩
  obtain ⟨i', hzi', hzb⟩ := A.exists_mem_ball z
  set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
  have h := hC i' (a, (τ, κi' z)) ⟨ha, hτ, ball_subset_closedBall hzb⟩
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
  obtain ⟨δ, hδ, hδs, hC⟩ := A.exists_kernel_deriv_bound (τ₂ := τ) hτ x ha₀t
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
      exact mul_le_mul (hBf z (mem_univ _)) (hC m hm τ ⟨le_rfl, le_rfl⟩ z a (ball_subset_closedBall ha))
        (norm_nonneg _)
        ((norm_nonneg _).trans (hBf z (mem_univ _)))
  have hF : ContDiffOn ℝ ∞ (fun a => ∫ z, G a z ∂μ) V := by
    refine contDiffOn_infty.2 fun ℓ => ?_
    obtain ⟨C, hC⟩ := hbd ℓ
    exact contDiffOn_integral_of_dominated hVo (Eventually.of_forall fun z => (hGs z).of_le (by exact_mod_cast le_top))
      (fun m _ a ha => hmeas m a ha) (integrable_const C) (fun m hm => Eventually.of_forall fun z a ha => hC m hm z a ha)
  obtain ⟨C2, hC2⟩ := hbd 2
  have hcomm := hg.coordLaplacian_integral (ν := μ) hVo hVt (fun z => (hGs z).of_le (by norm_num))
    (hF.of_le (by norm_num)) (fun m _ a ha => hmeas m a ha)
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

/-- **The parametrix operators are smoothing**: for `τ > 0` and `f` continuous, `K_τ f` is smooth near every point of
every chart, with its chart derivatives the integrals of those of `H`. -/
theorem contDiffOn_kernelOp_chart [CompactSpace M] {τ : ℝ} (hτ : 0 < τ) {f : M → ℝ} (hf : Continuous f) (x₀ : M)
    {a₀ : Fin n → ℝ} (ha₀ : a₀ ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target) :
    ∃ δ > 0, ball a₀ δ ⊆ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target ∧
      ContDiffOn ℝ ∞ (fun a => A.kernelOp τ f ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm a)) (ball a₀ δ) := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ with hκ
  obtain ⟨δ, hδ, hδs, hC⟩ := A.exists_kernel_deriv_bound (τ₂ := τ) hτ x₀ ha₀
  obtain ⟨Bf, hBf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  set V := ball a₀ δ with hV
  have hVo : IsOpen V := isOpen_ball
  have hVt : V ⊆ κ.target := ball_subset_closedBall.trans hδs
  set G : (Fin n → ℝ) → M → ℝ := fun a z => f z * A.kernel τ (κ.symm a) z with hG
  have hks : ∀ z, ContDiffOn ℝ ∞ (fun a => A.kernel τ (κ.symm a) z) κ.target := fun z => by
    obtain ⟨i', hzi'⟩ := A.exists_mem_source z
    set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
    have h := (A.contDiffOn_kernel_chart x₀ i').comp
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
  refine ⟨δ, hδ, hVt, ?_⟩
  have hF : ContDiffOn ℝ ∞ (fun a => ∫ z, G a z ∂μ) V := by
    refine contDiffOn_infty.2 fun ℓ => ?_
    obtain ⟨C, hC⟩ := hC ℓ
    exact contDiffOn_integral_of_dominated hVo
      (Eventually.of_forall fun z => (hGs z).of_le (by exact_mod_cast le_top))
      (fun m _ a ha => ((hf.smul (A.continuous_kernel_deriv hτ x₀ m (hVt ha))).congr fun z =>
        (hGd z m a ha).symm).aestronglyMeasurable)
      (integrable_const (Bf * C)) (fun m hm => Eventually.of_forall fun z a ha => by
        rw [hGd z m a ha, norm_smul]
        exact mul_le_mul (hBf z (mem_univ _)) (hC m hm τ ⟨le_rfl, le_rfl⟩ z a (ball_subset_closedBall ha))
          (norm_nonneg _) ((norm_nonneg _).trans (hBf z (mem_univ _))))
  refine hF.congr fun a _ => ?_
  simp only [kernelOp, hG]
  exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)

/-- **The parametrix operators are smoothing on `M`.** -/
theorem contMDiff_kernelOp [CompactSpace M] {τ : ℝ} (hτ : 0 < τ) {f : M → ℝ} (hf : Continuous f) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (A.kernelOp τ f) := by
  intro x
  have hxs : x ∈ (chartAt (Fin n → ℝ) x).source := mem_chart_source _ x
  obtain ⟨δ, hδ, -, hs⟩ := A.contDiffOn_kernelOp_chart hτ hf x
    ((extChartAt 𝓘(ℝ, Fin n → ℝ) x).map_source (mem_extChartAt_source x))
  rw [contMDiffAt_iff_source_of_mem_source hxs]
  exact contMDiffWithinAt_iff_contDiffWithinAt.2
    ((hs.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).contDiffWithinAt)

/-- **The chart derivatives of the parametrix operators**, for times in a compact interval `[τ₁, τ₂] ⊆ (0, ∞)`: near a
point of a chart target, `D^m (K_τ f ∘ κ⁻¹)(a) = ∫ f(z) D^m_a H(τ, κ⁻¹ a, z) dvol(z)`. -/
theorem iteratedFDeriv_kernelOp_chart [CompactSpace M] {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (x₀ : M) {a₀ : Fin n → ℝ}
    (ha₀ : a₀ ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target) :
    ∃ δ > 0, ball a₀ δ ⊆ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target ∧
      (∀ ℓ : ℕ, ∃ C : ℝ, ∀ m ≤ ℓ, ∀ τ ∈ Icc τ₁ τ₂, ∀ z : M, ∀ a ∈ ball a₀ δ,
        ‖iteratedFDeriv ℝ m (fun a' => A.kernel τ ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm a') z) a‖ ≤ C) ∧
      ∀ τ ∈ Icc τ₁ τ₂, ∀ {f : M → ℝ}, Continuous f → ∀ m : ℕ, ∀ a ∈ ball a₀ δ,
        iteratedFDeriv ℝ m (fun a => A.kernelOp τ f ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm a)) a =
          ∫ z, f z • iteratedFDeriv ℝ m
            (fun a' => A.kernel τ ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm a') z) a
            ∂(NondegMetric.ofRiemannian hR).volumeMeasure := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ with hκ
  obtain ⟨δ, hδ, hδs, hC⟩ := A.exists_kernel_deriv_bound (τ₂ := τ₂) hτ₁ x₀ ha₀
  set V := ball a₀ δ with hV
  have hVo : IsOpen V := isOpen_ball
  have hVt : V ⊆ κ.target := ball_subset_closedBall.trans hδs
  refine ⟨δ, hδ, hVt, fun ℓ => ?_, fun τ hτ f hf m a ha => ?_⟩
  · obtain ⟨C, hC⟩ := hC ℓ
    exact ⟨C, fun m hm τ hτ z a ha => hC m hm τ hτ z a (ball_subset_closedBall ha)⟩
  have hτ0 : 0 < τ := lt_of_lt_of_le hτ₁ hτ.1
  obtain ⟨Bf, hBf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  set G : (Fin n → ℝ) → M → ℝ := fun a z => f z * A.kernel τ (κ.symm a) z with hG
  have hks : ∀ z, ContDiffOn ℝ ∞ (fun a => A.kernel τ (κ.symm a) z) κ.target := fun z => by
    obtain ⟨i', hzi'⟩ := A.exists_mem_source z
    set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
    have h := (A.contDiffOn_kernel_chart x₀ i').comp
      (f := fun a : Fin n → ℝ => ((τ, a, κi' z) : ℝ × (Fin n → ℝ) × (Fin n → ℝ)))
      (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const)) fun a ha => ⟨hτ0, ha, κi'.map_source hzi'⟩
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
  obtain ⟨C, hC⟩ := hC m
  have h := iteratedFDerivWithin_integral_of_dominated (ν := μ) hVo
    (Eventually.of_forall fun z => (hGs z).of_le (by exact_mod_cast le_top))
    (fun m' _ a ha => ((hf.smul (A.continuous_kernel_deriv hτ0 x₀ m' (hVt ha))).congr fun z =>
      (hGd z m' a ha).symm).aestronglyMeasurable)
    (integrable_const (Bf * C)) (fun m' hm' => Eventually.of_forall fun z a ha => by
      rw [hGd z m' a ha, norm_smul]
      exact mul_le_mul (hBf z (mem_univ _)) (hC m' hm' τ hτ z a (ball_subset_closedBall ha))
        (norm_nonneg _) ((norm_nonneg _).trans (hBf z (mem_univ _)))) (m := m) le_rfl ha
  have hfun : (fun a => A.kernelOp τ f (κ.symm a)) = fun a => ∫ z, G a z ∂μ :=
    funext fun a => by
      simp only [kernelOp, hG]
      exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [hfun, ← iteratedFDerivWithin_of_isOpen m hVo ha, h]
  exact integral_congr_ae (Eventually.of_forall fun z => hGd z m a ha)

end ParametrixAtlas

end Lightlike
