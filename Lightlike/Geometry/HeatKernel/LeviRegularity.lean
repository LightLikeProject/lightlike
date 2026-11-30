import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldHeatErrorJoint
import Lightlike.Geometry.HeatKernel.ManifoldHeatErrorPartial
import Lightlike.Geometry.HeatKernel.DominatedIteratedDeriv
import Lightlike.Geometry.HeatKernel.ManifoldOperatorBound

/-!
# Regularity of Levi's convolution in the first variable

For the heat error `R` of the manifold parametrix of order `N ≥ n/2 + ℓ` and any kernel `Q` continuous and bounded by
`B` on `(0, 1] × M × M`, the convolution `x ↦ (R # Q)(t, x, y)` is `C^ℓ` on every open chart ball of radius `ρ_i`, with
chart derivatives of order `≤ ℓ` bounded by `C B` uniformly in `t ∈ (0, 1]` and `y`
(`Lightlike.ParametrixAtlas.levi_conv_regular`). The derivatives fall on `R` alone, under both integrals
(`Lightlike.iteratedFDerivWithin_integral_of_dominated`). This is the `C^ℓ` regularity of the Levi iterates and of the
Volterra series in the first variable (Liu Bo, *Note on Global Analysis on Manifolds*, Lemma 3.2.5, p. 115, read).
-/

open Set Filter Metric MeasureTheory Manifold
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

section Slice

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The derivatives of a slice** are the full derivatives along `inl`. -/
theorem iteratedFDeriv_slice_eq {f : E × F → G} {V : Set (E × F)} (hV : IsOpen V) {k : WithTop ℕ∞}
    (hf : ContDiffOn ℝ k f V) {a : E} {b : F} (hab : (a, b) ∈ V) {m : ℕ} (hm : (m : WithTop ℕ∞) ≤ k) :
    iteratedFDeriv ℝ m (fun a' => f (a', b)) a =
      (iteratedFDeriv ℝ m f (a, b)).compContinuousLinearMap fun _ => ContinuousLinearMap.inl ℝ E F := by
  set f₂ : E × F → G := fun z => f (z + (0, b)) with hf₂
  set V₂ := (fun z : E × F => z + (0, b)) ⁻¹' V with hV₂
  have hV₂o : IsOpen V₂ := hV.preimage (continuous_id.add continuous_const)
  have hf₂s : ContDiffOn ℝ k f₂ V₂ := hf.comp (contDiffOn_id.add contDiffOn_const) fun _ hz => hz
  have hS : (ContinuousLinearMap.inl ℝ E F) ⁻¹' V₂ = {a' | (a', b) ∈ V} := by
    ext a'; simp [hV₂]
  have hSo : IsOpen {a' | (a', b) ∈ V} := hV.preimage (continuous_id.prodMk continuous_const)
  have haS : a ∈ {a' | (a', b) ∈ V} := hab
  have hinl : ContinuousLinearMap.inl ℝ E F a ∈ V₂ := by simpa [hV₂] using hab
  have hg : (fun a' => f (a', b)) = f₂ ∘ ContinuousLinearMap.inl ℝ E F := funext fun a' => by simp [hf₂]
  rw [← iteratedFDerivWithin_of_isOpen m hSo haS, hg, ← hS,
    ContinuousLinearMap.iteratedFDerivWithin_comp_right _ hf₂s hV₂o.uniqueDiffOn (hS ▸ hSo.uniqueDiffOn) hinl hm,
    iteratedFDerivWithin_of_isOpen m hV₂o hinl]
  have h2 : iteratedFDeriv ℝ m f₂ (ContinuousLinearMap.inl ℝ E F a) = iteratedFDeriv ℝ m f (a, b) := by
    rw [hf₂, iteratedFDeriv_comp_add_right]; simp
  rw [h2]

/-- **The partial derivatives in the first variable are jointly continuous.** -/
theorem continuousOn_iteratedFDeriv_slice {f : E × F → G} {V : Set (E × F)} (hV : IsOpen V) {k : WithTop ℕ∞}
    (hf : ContDiffOn ℝ k f V) {m : ℕ} (hm : (m : WithTop ℕ∞) ≤ k) :
    ContinuousOn (fun p : E × F => iteratedFDeriv ℝ m (fun a' => f (a', p.2)) p.1) V := by
  have hc : ContinuousOn (fun p => iteratedFDeriv ℝ m f p) V :=
    (hf.continuousOn_iteratedFDerivWithin hm hV.uniqueDiffOn).congr fun p hp =>
      (iteratedFDerivWithin_of_isOpen m hV hp).symm
  refine ((ContinuousMultilinearMap.compContinuousLinearMapL (F := G)
    fun _ : Fin m => ContinuousLinearMap.inl ℝ E F).continuous.comp_continuousOn hc).congr fun p hp => ?_
  exact iteratedFDeriv_slice_eq hV hf (show (p.1, p.2) ∈ V from hp) hm

end Slice

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]

/-- **The chart derivatives of the heat error in `x` are jointly continuous in `(t, y)`.** -/
theorem continuousOn_heatErr_deriv (i : A.ι) (m : ℕ) {a : Fin n → ℝ}
    (ha : a ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).target) :
    ContinuousOn (fun p : ℝ × M =>
      iteratedFDeriv ℝ m (fun a' => A.heatErr p.1 ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a') p.2) a)
      (Ioi 0 ×ˢ univ) := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨i', hzi'⟩ := A.exists_mem_source p.2
  set κi := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκi
  set κi' := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i') with hκi'
  set f : (Fin n → ℝ) × (ℝ × (Fin n → ℝ)) → ℝ := fun q => A.heatErr q.2.1 (κi.symm q.1) (κi'.symm q.2.2) with hf
  set V := κi.target ×ˢ (Ioi (0 : ℝ) ×ˢ κi'.target) with hV
  have hVo : IsOpen V := (isOpen_extChartAt_target _).prod (isOpen_Ioi.prod (isOpen_extChartAt_target _))
  have hfs : ContDiffOn ℝ ∞ f V :=
    (A.contDiffOn_heatErr_chart i i').comp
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

/-- **Levi's convolution with the heat error is `C^ℓ` in the first variable**: for `N ≥ n/2 + ℓ` there is `C` such
that for every kernel `Q` continuous and bounded by `B` on `(0, 1] × M × M`, every `t ∈ (0, 1]` and `y`, the function
`a ↦ (R # Q)(t, κ_i⁻¹ a, y)` is `C^ℓ` on the open chart ball of radius `ρ_i` with derivatives of order `≤ ℓ` bounded
by `C B` there. -/
theorem levi_conv_regular [CompactSpace M] (ℓ : ℕ) (hN : (n : ℝ) / 2 + ℓ ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℝ → M → M → ℝ,
      ContinuousOn (fun p : ℝ × M × M => Q p.1 p.2.1 p.2.2) (leviDom M) → ∀ B : ℝ,
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ z y, |Q s z y| ≤ B) → ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y : M, ∀ i : A.ι,
        ContDiffOn ℝ ℓ (fun a => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr Q t
          ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a) y)
          (ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i)) ∧
        ∀ m ≤ ℓ, ∀ a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
          ‖iteratedFDeriv ℝ m (fun a => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr Q t
            ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a) y) a‖ ≤ C * B := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set V := μ.real univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  obtain ⟨CR, hCR0, hCR⟩ := A.heatErr_partial_le ℓ
  have hα : 0 ≤ (N : ℝ) - n / 2 - ℓ := by linarith
  refine ⟨CR * V, mul_nonneg hCR0 hV0, fun Q hQc B hQB t ht y i => ?_⟩
  have ht0 : 0 < t := ht.1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hQB t ht y y)
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  set U := ball (κ (A.z i)) (A.ρ i) with hU
  have hUo : IsOpen U := isOpen_ball
  have hUt : U ⊆ κ.target := fun p hp => A.mem_target_of_lt i (by
    rw [mem_ball, dist_eq_norm] at hp; linarith [A.ρ_lt_r i])
  have hts : ∀ s ∈ Ioo 0 t, t - s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  have hs1 : ∀ s ∈ Ioo 0 t, s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨hs.1, by linarith [hs.2, ht.2]⟩
  -- the heat error in the chart: smooth, with bounded derivatives on `U`
  have hRs : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ z : M, ContDiffOn ℝ ℓ (fun a => A.heatErr τ (κ.symm a) z) U := fun τ hτ z =>
    ((contDiffOn_comp_chart_symm (A.contMDiff_heatErr_fst hτ.1 z) (A.z i)).of_le
      (by exact_mod_cast le_top)).mono hUt
  have hRb : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ z : M, ∀ m ≤ ℓ, ∀ a ∈ U,
      ‖iteratedFDerivWithin ℝ m (fun a => A.heatErr τ (κ.symm a) z) U a‖ ≤ CR := by
    intro τ hτ z m hm a ha
    rw [iteratedFDerivWithin_of_isOpen m hUo ha]
    obtain ⟨-, -, -, -, hb⟩ := hCR τ hτ i z a (ball_subset_closedBall ha)
    refine (hb m hm).trans ?_
    calc CR * τ ^ ((N : ℝ) - n / 2 - ℓ) ≤ CR * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one hτ.1.le hτ.2 hα) hCR0
      _ = CR := mul_one _
  -- the inner integrand and its derivatives
  set F : ℝ → (Fin n → ℝ) → M → ℝ := fun s a z => Q s z y * A.heatErr (t - s) (κ.symm a) z with hF
  have hFs : ∀ s ∈ Ioo 0 t, ∀ z, ContDiffOn ℝ ℓ (fun a => F s a z) U := fun s hs z =>
    contDiffOn_const.mul (hRs _ (hts s hs) z)
  have hFd : ∀ s ∈ Ioo 0 t, ∀ z, ∀ m ≤ ℓ, ∀ a ∈ U,
      iteratedFDerivWithin ℝ m (fun a => F s a z) U a =
        Q s z y • iteratedFDerivWithin ℝ m (fun a => A.heatErr (t - s) (κ.symm a) z) U a := by
    intro s hs z m hm a ha
    exact iteratedFDerivWithin_const_smul_apply (a := Q s z y)
      (f := fun a => A.heatErr (t - s) (κ.symm a) z)
      (((hRs _ (hts s hs) z).of_le (by exact_mod_cast hm)) a ha) hUo.uniqueDiffOn ha
  have hFb : ∀ s ∈ Ioo 0 t, ∀ z, ∀ m ≤ ℓ, ∀ a ∈ U, ‖iteratedFDerivWithin ℝ m (fun a => F s a z) U a‖ ≤ B * CR := by
    intro s hs z m hm a ha
    rw [hFd s hs z m hm a ha, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hQB s (hs1 s hs) z y) (hRb _ (hts s hs) z m hm a ha) (norm_nonneg _) hB0
  -- the chart derivative of the heat error in `x`, as a function of `(τ, z)`
  have hDc : ∀ m, ∀ a ∈ U, ContinuousOn (fun p : ℝ × M =>
      iteratedFDeriv ℝ m (fun a' => A.heatErr p.1 (κ.symm a') p.2) a) (Ioi 0 ×ˢ univ) :=
    fun m a ha => A.continuousOn_heatErr_deriv i m (hUt ha)
  have hFdc : ∀ s ∈ Ioo 0 t, ∀ m ≤ ℓ, ∀ a ∈ U,
      Continuous (fun z => iteratedFDerivWithin ℝ m (fun a => F s a z) U a) := by
    intro s hs m hm a ha
    have h1 : Continuous fun z => Q s z y := continuous_of_continuousOn_leviDom' hQc (hs1 s hs) y
    have h2 : Continuous fun z => iteratedFDeriv ℝ m (fun a' => A.heatErr (t - s) (κ.symm a') z) a :=
      continuousOn_univ.1 ((hDc m a ha).comp (f := fun z : M => ((t - s, z) : ℝ × M))
        (continuous_const.prodMk continuous_id).continuousOn fun z _ => ⟨(hts s hs).1, mem_univ _⟩)
    refine (h1.smul h2).congr fun z => ?_
    rw [hFd s hs z m hm a ha, iteratedFDerivWithin_of_isOpen m hUo ha]
    rfl
  -- the inner integral
  set G : ℝ → (Fin n → ℝ) → ℝ := fun s a => ∫ z, F s a z ∂μ with hG
  have hGs : ∀ s ∈ Ioo 0 t, ContDiffOn ℝ ℓ (G s) U := fun s hs =>
    contDiffOn_integral_of_dominated hUo (Eventually.of_forall (hFs s hs))
      (fun m hm a ha => (hFdc s hs m hm a ha).aestronglyMeasurable) (integrable_const (B * CR))
      (fun m hm => Eventually.of_forall fun z a ha => hFb s hs z m hm a ha)
  have hGd : ∀ s ∈ Ioo 0 t, ∀ m ≤ ℓ, ∀ a ∈ U,
      iteratedFDerivWithin ℝ m (G s) U a = ∫ z, iteratedFDerivWithin ℝ m (fun a => F s a z) U a ∂μ :=
    fun s hs m hm a ha => iteratedFDerivWithin_integral_of_dominated hUo (Eventually.of_forall (hFs s hs))
      (fun m hm a ha => (hFdc s hs m hm a ha).aestronglyMeasurable) (integrable_const (B * CR))
      (fun m hm => Eventually.of_forall fun z a ha => hFb s hs z m hm a ha) hm ha
  have hGb : ∀ s ∈ Ioo 0 t, ∀ m ≤ ℓ, ∀ a ∈ U, ‖iteratedFDerivWithin ℝ m (G s) U a‖ ≤ B * CR * V := by
    intro s hs m hm a ha
    rw [hGd s hs m hm a ha]
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => hFb s hs z m hm a ha)).trans ?_
    exact le_of_eq rfl
  -- the derivatives of the inner integral are continuous in time
  have hGdc : ∀ m ≤ ℓ, ∀ a ∈ U, ContinuousOn (fun s => iteratedFDerivWithin ℝ m (G s) U a) (Ioo 0 t) := by
    intro m hm a ha
    have h := continuousOn_of_dominated (μ := μ) (s := Ioo 0 t) (bound := fun _ => B * CR)
      (F := fun s z => Q s z y • iteratedFDeriv ℝ m (fun a' => A.heatErr (t - s) (κ.symm a') z) a)
      (fun s hs => ((hFdc s hs m hm a ha).congr fun z => by
        rw [hFd s hs z m hm a ha, iteratedFDerivWithin_of_isOpen m hUo ha]).aestronglyMeasurable)
      (fun s hs => Eventually.of_forall fun z => by
        have := hFb s hs z m hm a ha
        rwa [hFd s hs z m hm a ha, iteratedFDerivWithin_of_isOpen m hUo ha] at this)
      (integrable_const _)
      (Eventually.of_forall fun z => by
        have h1 : ContinuousOn (fun s => Q s z y) (Ioo 0 t) :=
          hQc.comp (f := fun s : ℝ => ((s, z, y) : ℝ × M × M)) (Continuous.continuousOn (by fun_prop))
            fun s hs => ⟨hs1 s hs, mem_univ _⟩
        have h2 : ContinuousOn (fun s => iteratedFDeriv ℝ m (fun a' => A.heatErr (t - s) (κ.symm a') z) a)
            (Ioo 0 t) :=
          (hDc m a ha).comp (f := fun s : ℝ => ((t - s, z) : ℝ × M)) (Continuous.continuousOn (by fun_prop))
            fun s hs => ⟨(hts s hs).1, mem_univ _⟩
        exact h1.smul h2)
    refine h.congr fun s hs => ?_
    rw [hGd s hs m hm a ha]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [hFd s hs z m hm a ha, iteratedFDerivWithin_of_isOpen m hUo ha]
  -- the outer integral
  have hrep : (fun a => levi_conv μ A.heatErr Q t (κ.symm a) y) = fun a => ∫ s in Ioo 0 t, G s a := by
    funext a
    rw [levi_conv, intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [hG, hF]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  have hae : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) t)), s ∈ Ioo 0 t := ae_restrict_mem measurableSet_Ioo
  have hint : Integrable (fun _ : ℝ => B * CR * V) (volume.restrict (Ioo (0 : ℝ) t)) := integrableOn_const (by simp)
  have hHs := fun m (hm : m ≤ ℓ) a (ha : a ∈ U) =>
    ((hGdc m hm a ha).aestronglyMeasurable measurableSet_Ioo :
      AEStronglyMeasurable (fun s => iteratedFDerivWithin ℝ m (G s) U a) (volume.restrict (Ioo (0 : ℝ) t)))
  have hFs' : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) t)), ContDiffOn ℝ ℓ (fun a => G s a) U :=
    hae.mono fun s hs => hGs s hs
  have hb' : ∀ m ≤ ℓ, ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) t)), ∀ a ∈ U,
      ‖iteratedFDerivWithin ℝ m (fun a => G s a) U a‖ ≤ B * CR * V := fun m hm =>
    hae.mono fun s hs a ha => hGb s hs m hm a ha
  rw [hrep]
  refine ⟨contDiffOn_integral_of_dominated hUo hFs' hHs hint hb', fun m hm a ha => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen m hUo ha]
  refine (norm_iteratedFDerivWithin_integral_le hUo hFs' hHs hint hb' hm ha).trans ?_
  rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le ht0.le, sub_zero]
  calc t * (B * CR * V) ≤ 1 * (B * CR * V) :=
        mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (mul_nonneg hB0 hCR0) hV0)
    _ = CR * V * B := by ring

/-- **The Volterra series is `C^ℓ` in the first variable**: for `N ≥ n/2 + ℓ` the Levi series `Φ` of the heat error
satisfies `Φ = R − R # Φ`, so `a ↦ Φ(t, κ_i⁻¹ a, y)` is `C^ℓ` on the open chart ball of radius `ρ_i`, with derivatives
of order `≤ ℓ` bounded uniformly in `t ∈ (0, 1]` and `y`. -/
theorem levi_series_regular [CompactSpace M] (ℓ : ℕ) (hN : (n : ℝ) / 2 + ℓ ≤ N) :
    ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y : M, ∀ i : A.ι,
      ContDiffOn ℝ ℓ (fun a => levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr t
        ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a) y)
        (ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i)) ∧
      ∀ m ≤ ℓ, ∀ a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
        ‖iteratedFDeriv ℝ m (fun a => levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr t
          ((extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm a) y) a‖ ≤ C := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have hN' : (n : ℝ) / 2 ≤ N := by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  obtain ⟨hΦc, ⟨BΦ, hΦb⟩, hΦv⟩ := A.levi_heatErr hN'
  obtain ⟨C, hC0, hC⟩ := A.levi_conv_regular ℓ hN
  obtain ⟨CR, hCR0, hCR⟩ := A.heatErr_partial_le ℓ
  have hα : 0 ≤ (N : ℝ) - n / 2 - ℓ := by linarith
  refine ⟨CR + C * BΦ, fun t ht y i => ?_⟩
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  set U := ball (κ (A.z i)) (A.ρ i) with hU
  have hUo : IsOpen U := isOpen_ball
  have hUt : U ⊆ κ.target := fun p hp => A.mem_target_of_lt i (by
    rw [mem_ball, dist_eq_norm] at hp; linarith [A.ρ_lt_r i])
  obtain ⟨hcs, hcb⟩ := hC _ hΦc BΦ hΦb t ht y i
  have hRs : ContDiffOn ℝ ℓ (fun a => A.heatErr t (κ.symm a) y) U :=
    ((contDiffOn_comp_chart_symm (A.contMDiff_heatErr_fst ht.1 y) (A.z i)).of_le
      (by exact_mod_cast le_top)).mono hUt
  have hfun : (fun a => levi_series μ A.heatErr t (κ.symm a) y) =
      fun a => A.heatErr t (κ.symm a) y - levi_conv μ A.heatErr (levi_series μ A.heatErr) t (κ.symm a) y :=
    funext fun a => hΦv t ht _ y
  rw [hfun]
  refine ⟨hRs.sub hcs, fun m hm a ha => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen m hUo ha,
    show (fun a => A.heatErr t (κ.symm a) y - levi_conv μ A.heatErr (levi_series μ A.heatErr) t (κ.symm a) y) =
      (fun a => A.heatErr t (κ.symm a) y) - fun a => levi_conv μ A.heatErr (levi_series μ A.heatErr) t (κ.symm a) y
      from rfl,
    iteratedFDerivWithin_sub_apply ((hRs.of_le (by exact_mod_cast hm)) a ha)
      ((hcs.of_le (by exact_mod_cast hm)) a ha) hUo.uniqueDiffOn ha]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [iteratedFDerivWithin_of_isOpen m hUo ha]
    obtain ⟨-, -, -, -, hb⟩ := hCR t ht i y a (ball_subset_closedBall ha)
    refine (hb m hm).trans ?_
    calc CR * t ^ ((N : ℝ) - n / 2 - ℓ) ≤ CR * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one ht.1.le ht.2 hα) hCR0
      _ = CR := mul_one _
  · rw [iteratedFDerivWithin_of_isOpen m hUo ha]
    exact hcb m hm a ha

end ParametrixAtlas

end Lightlike
