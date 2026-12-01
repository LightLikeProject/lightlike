import Mathlib
import Lightlike.Geometry.HeatKernel.DuhamelFTC

/-!
# The Levi kernel solves the heat equation

For the manifold parametrix `H` of order `N ≥ n/2 + 2` and its Volterra series `Φ = R − R # Φ`, the Levi kernel
`K = H − H # Φ` satisfies `∂ₜ K(t, x, y) + Δ_x K(t, x, y) = 0` for `t ∈ (0, 1)`
(`Lightlike.ParametrixAtlas.levi_kernel_heat`): by Duhamel's formula
`(∂ₜ + Δ_x)(H # Φ) = Φ + R # Φ` (`Lightlike.ParametrixAtlas.levi_conv_kernel_sub`,
`Lightlike.ParametrixAtlas.laplaceBeltrami_levi_conv_kernel`, `Lightlike.ParametrixAtlas.kernelOp_heat`), so
`(∂ₜ + Δ_x) K = R − Φ − R # Φ = 0` (Liu Bo, *Note on Global Analysis on Manifolds*, (3.2.14)–(3.2.16), p. 112 and
Lemma 3.2.5, p. 115, read).
-/

open Set Filter Metric MeasureTheory Manifold intervalIntegral
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

section Coord

variable {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}

/-- **The coordinate Laplacian is additive on `C²` functions.** -/
theorem IsCoordMetric.coordLaplacian_sub (hg : IsCoordMetric g U) {F G : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hG : ContDiffOn ℝ 2 G U) {y : Fin n → ℝ} (hy : y ∈ U) :
    coordLaplacian g (fun z => F z - G z) y = coordLaplacian g F y - coordLaplacian g G y := by
  have hU := hg.isOpen
  have hFG : ContDiffOn ℝ 2 (fun z => F z - G z) U := hF.sub hG
  have hFd : DifferentiableAt ℝ F y := (hF.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hGd : DifferentiableAt ℝ G y := (hG.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have h1 : ∀ j, pd j (fun z => F z - G z) y = pd j F y - pd j G y := fun j => by
    unfold pd
    change fderiv ℝ (F - G) y (Pi.single j 1) = _
    rw [fderiv_sub hFd hGd]; rfl
  have h2 : ∀ i j, pd i (pd j (fun z => F z - G z)) y = pd i (pd j F) y - pd i (pd j G) y := fun i j => by
    rw [pd_pd_eq_iteratedFDeriv_two hU hFG hy, pd_pd_eq_iteratedFDeriv_two hU hF hy,
      pd_pd_eq_iteratedFDeriv_two hU hG hy]
    change iteratedFDeriv ℝ 2 (F - G) y _ = _
    rw [iteratedFDeriv_sub_apply (hF.contDiffAt (hU.mem_nhds hy)) (hG.contDiffAt (hU.mem_nhds hy))]
    rfl
  rw [hg.coordLaplacian_eq_sum hFG hy, hg.coordLaplacian_eq_sum hF hy, hg.coordLaplacian_eq_sum hG hy]
  simp only [h1, h2, mul_sub, ← add_sub_add_comm, Finset.sum_sub_distrib]
  ring

end Coord

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

omit [T2Space M] in
/-- **The Laplace–Beltrami operator is additive on `C²` functions.** -/
theorem laplaceBeltrami_sub_ofRiemannian {f h : M → ℝ} (hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 f)
    (hh : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 h) (x : M) :
    (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x' => f x' - h x') x =
      (NondegMetric.ofRiemannian hR).laplaceBeltrami f x - (NondegMetric.ofRiemannian hR).laplaceBeltrami h x := by
  have : IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hg := (NondegMetric.ofRiemannian_isRiemMetric hR x).coord.toLightlike
  have hfc : ContDiffOn ℝ 2 (f ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) x).symm) (extChartAt 𝓘(ℝ, Fin n → ℝ) x).target := by
    have := (contMDiff_iff.1 hf).2 x (0 : ℝ)
    simpa [extChartAt_model_space_eq_id] using this
  have hhc : ContDiffOn ℝ 2 (h ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) x).symm) (extChartAt 𝓘(ℝ, Fin n → ℝ) x).target := by
    have := (contMDiff_iff.1 hh).2 x (0 : ℝ)
    simpa [extChartAt_model_space_eq_id] using this
  unfold NondegMetric.laplaceBeltrami
  simp only [NondegMetric.laplaceCoord_eq_coordLaplacian]
  exact hg.coordLaplacian_sub hfc hhc ((extChartAt 𝓘(ℝ, Fin n → ℝ) x).map_source (mem_extChartAt_source x))

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]

/-- **The time derivative of Levi's correction term**: for `t ∈ (0, 1)`,
`∂ₜ (H # Φ)(t, x, y) = Φ(t, x, y) + ∫₀ᵗ ∂_τ K_τ Φ(s)|_{τ = t − s}(x) ds`. -/
theorem hasDerivAt_levi_conv_kernel [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) (x y : M) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
      (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t x y)
      (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr t x y +
        ∫ s in Ioo 0 t, A.dK x y (t - s) s) t := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  set Φ := levi_series μ A.heatErr with hΦ
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨hΦc, -, -⟩ := A.levi_heatErr hN'
  obtain ⟨-, ⟨B, hB⟩, hdc⟩ := A.dK_props hN x y
  set g : ℝ → ℝ := fun u => Φ u x y + ∫ s in Ioo 0 u, A.dK x y (u - s) s with hg
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hdc' : ContinuousOn (fun p : ℝ × ℝ => A.dK x y p.1 p.2) (Ioi 0 ×ˢ Ioo 0 1) :=
    hdc.mono (prod_mono le_rfl Ioo_subset_Ioc_self)
  have hdo : IsOpen (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) := isOpen_Ioi.prod isOpen_Ioo
  -- continuity of the integral term
  have hIc : ContinuousOn (fun u => ∫ s in Ioo 0 u, A.dK x y (u - s) s) (Ioo 0 1) := by
    intro u₀ hu₀
    refine ContinuousAt.continuousWithinAt ?_
    have hrep : ∀ u ∈ Ioo (0 : ℝ) 1, ∫ s in Ioo 0 u, A.dK x y (u - s) s =
        ∫ s in Ioo 0 1, (Ioo 0 u).indicator (fun s => A.dK x y (u - s) s) s := fun u hu => by
      rw [setIntegral_indicator measurableSet_Ioo, Ioo_inter_Ioo, max_self, min_eq_right hu.2.le]
    refine ContinuousAt.congr ?_ (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu₀) fun u hu => (hrep u hu).symm)
    refine continuousAt_of_dominated (bound := fun _ => B)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu₀) fun u hu => ?_)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu₀) fun u hu => ?_) (integrableOn_const (by simp)) ?_
    · have hcont : ContinuousOn (fun s => A.dK x y (u - s) s) (Ioo 0 u) :=
        hdc.comp (f := fun s : ℝ => ((u - s, s) : ℝ × ℝ)) (Continuous.continuousOn (by fun_prop))
          fun s hs => ⟨show 0 < u - s by linarith [hs.2], hs.1, by linarith [hs.2, hu.2]⟩
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
      exact (ContinuousOn.aestronglyMeasurable (μ := volume) hcont measurableSet_Ioo).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)
    · refine Eventually.of_forall fun s => ?_
      by_cases hs : s ∈ Ioo 0 u
      · rw [indicator_of_mem hs, Real.norm_eq_abs]
        exact hB _ ⟨by linarith [hs.2], by linarith [hs.1, hu.2]⟩ s ⟨hs.1, by linarith [hs.2, hu.2]⟩
      · rw [indicator_of_notMem hs, norm_zero]; exact hB0
    · filter_upwards [ae_restrict_of_ae (ae_ne_real u₀), ae_restrict_mem measurableSet_Ioo] with s hsne hs01
      rcases lt_or_gt_of_ne hsne with hlt | hgt
      · have hev : (fun u => (Ioo 0 u).indicator (fun s => A.dK x y (u - s) s) s) =ᶠ[𝓝 u₀]
            fun u => A.dK x y (u - s) s :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hlt) fun u hu =>
            indicator_of_mem (show s ∈ Ioo 0 u from ⟨hs01.1, hu⟩) _
        refine ContinuousAt.congr ?_ hev.symm
        have hmem : ((u₀ - s, s) : ℝ × ℝ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 := ⟨show 0 < u₀ - s by linarith, hs01⟩
        exact ContinuousAt.comp (g := fun p : ℝ × ℝ => A.dK x y p.1 p.2) (f := fun u : ℝ => ((u - s, s) : ℝ × ℝ))
          (hdc'.continuousAt (hdo.mem_nhds hmem)) (by fun_prop)
      · have hev : (fun u => (Ioo 0 u).indicator (fun s => A.dK x y (u - s) s) s) =ᶠ[𝓝 u₀] fun _ => 0 :=
          Filter.eventually_of_mem (isOpen_Iio.mem_nhds hgt) fun u hu =>
            indicator_of_notMem (fun h => absurd h.2 (not_lt.2 (le_of_lt hu))) _
        exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
  have hgc : ContinuousOn g (Ioo 0 1) := by
    refine ContinuousOn.add ?_ hIc
    exact hΦc.comp (f := fun s : ℝ => ((s, x, y) : ℝ × M × M)) (Continuous.continuousOn (by fun_prop))
      fun s hs => ⟨⟨hs.1, hs.2.le⟩, mem_univ _⟩
  -- the integrated identity around `t`
  set W : ℝ → ℝ := fun t => levi_conv μ A.kernel Φ t x y with hWdef
  have hWeq : ∀ u ∈ Ioo (0 : ℝ) 1, W u = W t + ∫ v in t..u, g v := fun u hu => by
    rcases le_total t u with htu | hut
    · have := A.levi_conv_kernel_sub hN x y ht.1 htu hu.2.le
      simp only [hWdef]; linarith [this]
    · have := A.levi_conv_kernel_sub hN x y hu.1 hut ht.2.le
      rw [intervalIntegral.integral_symm]
      simp only [hWdef]; linarith [this]
  have hd := (intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl)
    (hgc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hgc.continuousAt (isOpen_Ioo.mem_nhds ht))).const_add (W t)
  exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu => hWeq u hu)

/-- **The Levi kernel** `K(t, x, y) = H(t, x, y) − (H # Φ)(t, x, y)`. -/
def leviKernel (t : ℝ) (x y : M) : ℝ :=
  A.kernel t x y - levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure A.kernel
    (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t x y

/-- **The Levi kernel solves the heat equation**: for `N ≥ n/2 + 2` and `t ∈ (0, 1)`,
`∂ₜ K(t, x, y) + Δ_x K(t, x, y) = 0`. -/
theorem levi_kernel_heat [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) (x y : M) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ D, HasDerivAt (fun t => A.leviKernel t x y) D t ∧
      D + (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => A.leviKernel t x y) x = 0 := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨hΦc, ⟨BΦ, hΦb⟩, hΦv⟩ := A.levi_heatErr hN'
  obtain ⟨hdK, ⟨B, hB⟩, hdc⟩ := A.dK_props hN x y
  obtain ⟨CR, hCR0, hCR⟩ := A.abs_heatErr_le
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have hs1 : ∀ s ∈ Ioo 0 t, s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have hts : ∀ s ∈ Ioo 0 t, t - s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  have hfc : ∀ s ∈ Ioc (0 : ℝ) 1, Continuous fun z => Φ s z y := fun s hs =>
    continuous_of_continuousOn_leviDom' hΦc hs y
  -- the derivatives in time
  have hHd := (A.hasDerivAt_kernel_time x).1 t ht.1 y
  have hWd := A.hasDerivAt_levi_conv_kernel hN x y ht
  refine ⟨_, hHd.sub hWd, ?_⟩
  -- the Laplacian
  have hHs' : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (fun x => A.kernel t x y) := by
    show ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (fun x => ∑ i, A.term i t x y)
    exact contMDiff_finsetSum fun i _ => A.contMDiff_term_left i ht.1 y
  have hHs : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (fun x => A.kernel t x y) := hHs'.of_le (by norm_num)
  obtain ⟨CW, hCW⟩ := A.laplaceBeltrami_levi_conv_kernel hN
  obtain ⟨hWs, -, hWΔ, -⟩ := hCW y t ht1
  rw [show (fun x => A.leviKernel t x y) = fun x' => A.kernel t x' y - levi_conv μ A.kernel Φ t x' y from rfl,
    laplaceBeltrami_sub_ofRiemannian hHs hWs, hWΔ x]
  -- `dK + Δ K f_s = ∫ R f_s` on `(0, t)`
  have hsplit : ∀ s ∈ Ioo 0 t, A.dK x y (t - s) s +
      (NondegMetric.ofRiemannian hR).laplaceBeltrami (A.kernelOp (t - s) fun z => Φ s z y) x =
        ∫ z, A.heatErr (t - s) x z * Φ s z y ∂μ := fun s hs => by
    obtain ⟨D, hD, hDeq⟩ := A.kernelOp_heat (hts s hs).1 (hfc s (hs1 s hs)) x
    rw [← hD.unique (hdK (t - s) (hts s hs).1 s (hs1 s hs)), hDeq]
  -- integrability on `(0, t)`
  have hdKc : ContinuousOn (fun s => A.dK x y (t - s) s) (Ioo 0 t) :=
    hdc.comp (f := fun s : ℝ => ((t - s, s) : ℝ × ℝ)) (Continuous.continuousOn (by fun_prop))
      fun s hs => ⟨show 0 < t - s by linarith [hs.2], hs1 s hs⟩
  have hdKi : IntegrableOn (fun s => A.dK x y (t - s) s) (Ioo 0 t) := by
    refine (integrableOn_const (C := B) (by simp)).mono' (hdKc.aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_eq_abs]; exact hB _ (hts s hs) s (hs1 s hs)
  have hRc : ContinuousOn (fun s => ∫ z, A.heatErr (t - s) x z * Φ s z y ∂μ) (Ioo 0 t) := by
    refine continuousOn_of_dominated (bound := fun _ => CR * BΦ) (fun s hs => ?_) (fun s hs => ?_)
      (integrable_const _) (Eventually.of_forall fun z => ?_)
    · have h1 : Continuous fun z => A.heatErr (t - s) x z :=
        continuousOn_univ.1 (A.continuousOn_heatErr.comp (f := fun z : M => ((t - s, x, z) : ℝ × M × M))
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
          fun _ _ => ⟨(hts s hs).1, mem_univ _⟩)
      exact (h1.mul (hfc s (hs1 s hs))).aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul ((hCR _ (hts s hs) x z).trans ?_) (hΦb s (hs1 s hs) z y) (abs_nonneg _) hCR0
      calc CR * (t - s) ^ ((N : ℝ) - n / 2) ≤ CR * 1 :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_one (hts s hs).1.le (hts s hs).2 (by linarith)) hCR0
        _ = CR := mul_one _
    · have h1 : ContinuousOn (fun s => A.heatErr (t - s) x z) (Ioo 0 t) :=
        A.continuousOn_heatErr.comp (f := fun s : ℝ => ((t - s, x, z) : ℝ × M × M))
          (Continuous.continuousOn (by fun_prop)) fun s hs => ⟨show 0 < t - s by linarith [hs.2], mem_univ _⟩
      have h2 : ContinuousOn (fun s => Φ s z y) (Ioo 0 t) :=
        hΦc.comp (f := fun s : ℝ => ((s, z, y) : ℝ × M × M)) (Continuous.continuousOn (by fun_prop))
          fun s hs => ⟨hs1 s hs, mem_univ _⟩
      exact h1.mul h2
  have hRi : IntegrableOn (fun s => ∫ z, A.heatErr (t - s) x z * Φ s z y ∂μ) (Ioo 0 t) := by
    refine (integrableOn_const (C := CR * BΦ * μ.real univ) (by simp)).mono'
      (hRc.aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_)
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => ?_))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul ((hCR _ (hts s hs) x z).trans ?_) (hΦb s (hs1 s hs) z y) (abs_nonneg _) hCR0
    calc CR * (t - s) ^ ((N : ℝ) - n / 2) ≤ CR * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one (hts s hs).1.le (hts s hs).2 (by linarith)) hCR0
      _ = CR := mul_one _
  have hLi : IntegrableOn (fun s => (NondegMetric.ofRiemannian hR).laplaceBeltrami
      (A.kernelOp (t - s) fun z => Φ s z y) x) (Ioo 0 t) :=
    (hRi.sub hdKi).congr_fun (fun s hs => by simp only [Pi.sub_apply]; rw [← hsplit s hs]; ring)
      measurableSet_Ioo
  have hsum : (∫ s in Ioo 0 t, A.dK x y (t - s) s) + ∫ s in Ioo 0 t,
      (NondegMetric.ofRiemannian hR).laplaceBeltrami (A.kernelOp (t - s) fun z => Φ s z y) x =
        levi_conv μ A.heatErr Φ t x y := by
    rw [← integral_add hdKi hLi, setIntegral_congr_fun measurableSet_Ioo hsplit, levi_conv,
      intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  have hvol := hΦv t ht1 x y
  have hheat : A.heatErr t x y = deriv (fun s => A.kernel s x y) t +
      (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x' => A.kernel t x' y) x := rfl
  linarith [hsum, hvol, hheat]


/-- **Levi's correction solves the inhomogeneous heat equation** `(∂ₜ + Δ_x)(H # Φ) = R`: for `t ∈ (0, 1)`, with
`∂ₜ (H # Φ) = Φ + ∫₀ᵗ dK` (`hasDerivAt_levi_conv_kernel`). -/
theorem levi_conv_kernel_heat [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) (x y : M) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr t x y +
        ∫ s in Ioo 0 t, A.dK x y (t - s) s) +
      (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => levi_conv (NondegMetric.ofRiemannian hR).volumeMeasure
        A.kernel (levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr) t x y) x =
      A.heatErr t x y := by
  obtain ⟨D, hD, hDeq⟩ := A.levi_kernel_heat hN x y ht
  have hHd := (A.hasDerivAt_kernel_time x).1 t ht.1 y
  have hWd := A.hasDerivAt_levi_conv_kernel hN x y ht
  have hDe := hD.unique (hHd.sub hWd)
  have hHs' : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (fun x => A.kernel t x y) := by
    show ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (fun x => ∑ i, A.term i t x y)
    exact contMDiff_finsetSum fun i _ => A.contMDiff_term_left i ht.1 y
  obtain ⟨CW, hCW⟩ := A.laplaceBeltrami_levi_conv_kernel hN
  obtain ⟨hWs, -, -, -⟩ := hCW y t ⟨ht.1, ht.2.le⟩
  have hΔ := laplaceBeltrami_sub_ofRiemannian (hR := hR) (hHs'.of_le (by norm_num)) hWs x
  have hheat : A.heatErr t x y = deriv (fun s => A.kernel s x y) t +
      (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x' => A.kernel t x' y) x := rfl
  simp only [leviKernel] at hDeq
  rw [hΔ, hDe] at hDeq
  linarith

end ParametrixAtlas

end Lightlike
