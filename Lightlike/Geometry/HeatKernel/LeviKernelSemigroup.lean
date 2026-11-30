import Mathlib
import Lightlike.Geometry.HeatKernel.LeviKernelSymm

/-!
# The semigroup property of the Levi kernel

For `s, t > 0` with `s + t < 1`, `K(t + s, x, y) = ∫ K(t, x, z) K(s, z, y) dvol(z)`
(`Lightlike.ParametrixAtlas.leviKernel_semigroup`): for smooth `f`, `τ ↦ S_{τ+s} f` and `τ ↦ S_τ (S_s f)` solve the heat
equation with the same initial value `S_s f`, so they agree by uniqueness (`Lightlike.heat_unique`); then Fubini and
the fundamental lemma.
-/

open Set Filter Metric MeasureTheory Manifold intervalIntegral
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

/-- **The semigroup property of the solution operator**: `S_{τ+s} f = S_τ (S_s f)` for smooth `f`, `s > 0`,
`τ ∈ (0, 1 − s)`. -/
theorem solOp_semigroup [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ f) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∀ τ ∈ Ioo 0 (1 - s), ∀ x, A.solOp (τ + s) f x = A.solOp τ (A.solOp s f) x := by
  set g := NondegMetric.ofRiemannian hR with hg
  have hf2 : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 f := hf.of_le (by norm_num)
  have hfc := hf.continuous
  set h := A.solOp s f with hh
  have hh2 : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 h := (A.solOp_heat hN hfc hs).1
  have hhc := hh2.continuous
  have hin : ∀ τ ∈ Ioo 0 (1 - s), τ + s ∈ Ioo (0 : ℝ) 1 ∧ τ ∈ Ioo (0 : ℝ) 1 := fun τ hτ =>
    ⟨⟨by linarith [hτ.1, hs.1], by linarith [hτ.2]⟩, ⟨hτ.1, by linarith [hτ.2, hs.1]⟩⟩
  set u : ℝ → M → ℝ := fun τ x => if τ = 0 then 0 else A.solOp (τ + s) f x - A.solOp τ h x with hu
  set u' : ℝ → M → ℝ := fun τ x => -g.laplaceBeltrami (u τ) x with hu'
  have huS : ∀ τ, τ ≠ 0 → u τ = fun x => A.solOp (τ + s) f x - A.solOp τ h x := fun τ hτ0 =>
    funext fun x => by simp only [hu, hτ0, ↓reduceIte]
  have hC2 : ∀ τ ∈ Ioo 0 (1 - s), ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 (u τ) := fun τ hτ => by
    rw [huS τ hτ.1.ne']
    exact (A.solOp_heat hN hfc (hin τ hτ).1).1.sub (A.solOp_heat hN hhc (hin τ hτ).2).1
  have hd : ∀ τ ∈ Ioo 0 (1 - s), ∀ x, HasDerivAt (fun σ => u σ x) (u' τ x) τ := by
    intro τ hτ x
    have h1 := (A.hasDerivAt_solOp hN hfc (hin τ hτ).1 x).comp τ ((hasDerivAt_id τ).add_const s)
    have h2 := A.hasDerivAt_solOp hN hhc (hin τ hτ).2 x
    have hev : (fun σ => u σ x) =ᶠ[𝓝 τ] fun σ => A.solOp (σ + s) f x - A.solOp σ h x :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hτ.1) fun σ hσ => by
        simp only [hu, (show (0 : ℝ) < σ from hσ).ne', ↓reduceIte]
    have hΔ : u' τ x = -g.laplaceBeltrami (A.solOp (τ + s) f) x * 1 - -g.laplaceBeltrami (A.solOp τ h) x := by
      simp only [hu', huS τ hτ.1.ne']
      rw [laplaceBeltrami_sub_ofRiemannian (A.solOp_heat hN hfc (hin τ hτ).1).1
        (A.solOp_heat hN hhc (hin τ hτ).2).1 x]
      ring
    rw [hΔ]
    exact (h1.sub h2).congr_of_eventuallyEq hev
  obtain ⟨CS, hCS0, hCS⟩ := A.solOp_bounds hN hf2
  obtain ⟨CS', hCS0', hCS'⟩ := A.solOp_bounds hN hh2
  obtain ⟨CL, hCL0, hCL⟩ := A.abs_laplaceBeltrami_le
  obtain ⟨L, hL0, hL⟩ := A.solOp_lipschitz_time hN hf2
  have hres := heat_unique hR (u := u) (u' := u') (T := 1 - s)
    (fun τ hτ => by
      by_cases hτ0 : τ = 0
      · simp only [hu, hτ0, ↓reduceIte]; exact continuous_const
      · rw [huS τ hτ0]
        have hτ' : τ ∈ Ioo 0 (1 - s) := ⟨lt_of_le_of_ne hτ.1 (Ne.symm hτ0), hτ.2⟩
        exact (A.solOp_heat hN hfc (hin τ hτ').1).1.continuous.sub (A.solOp_heat hN hhc (hin τ hτ').2).1.continuous)
    (fun x τ hτ => by
      by_cases hτ0 : τ = 0
      · subst hτ0
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨a, ha, haδ⟩ := A.leviKernel_delta hN hhc (ε / 3) (by linarith)
        refine ⟨min a (min ((1 - s) / 2) (ε / (3 * (L + 1)))), lt_min ha (lt_min (by linarith [hs.2])
          (by positivity)), fun σ hσ hdσ => ?_⟩
        rw [Real.dist_eq, sub_zero] at hdσ
        simp only [hu, ↓reduceIte, Real.dist_eq, sub_zero]
        by_cases hσ0 : σ = 0
        · simp only [hσ0, ↓reduceIte, abs_zero]; exact hε
        · simp only [hσ0, ↓reduceIte]
          have hσpos : 0 < σ := lt_of_le_of_ne hσ.1 (Ne.symm hσ0)
          rw [abs_of_pos hσpos] at hdσ
          have hσa : σ < a := hdσ.trans_le (min_le_left _ _)
          have hσ2 : σ < (1 - s) / 2 := hdσ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          have hσε : σ < ε / (3 * (L + 1)) := hdσ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
          have e1 := haδ σ ⟨hσpos, hσa⟩ x
          have e2 := hL s hs (σ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x
          rw [show σ + s - s = σ by ring, abs_of_pos hσpos] at e2
          have e3 : L * σ ≤ ε / 3 := by
            have : L * σ ≤ L * (ε / (3 * (L + 1))) := mul_le_mul_of_nonneg_left hσε.le hL0
            refine this.trans ?_
            rw [show L * (ε / (3 * (L + 1))) = ε / 3 * (L / (L + 1)) by field_simp]
            refine mul_le_of_le_one_right (by linarith) ?_
            rw [div_le_one (by linarith)]; linarith
          have : |A.solOp (σ + s) f x - A.solOp σ h x| ≤ |A.solOp (σ + s) f x - A.solOp s f x| +
              |A.solOp σ h x - h x| := by
            rw [show A.solOp (σ + s) f x - A.solOp σ h x =
              (A.solOp (σ + s) f x - A.solOp s f x) - (A.solOp σ h x - h x) by simp only [hh]; ring]
            exact abs_sub _ _
          simp only [solOp] at e1 e2 this ⊢
          linarith
      · have hτ' : τ ∈ Ioo 0 (1 - s) := ⟨lt_of_le_of_ne hτ.1 (Ne.symm hτ0), hτ.2⟩
        exact (hd τ hτ' x).continuousAt.continuousWithinAt)
    (fun t₁ ht₁ => ⟨CS + CS', fun τ hτ x => by
      by_cases hτ0 : τ = 0
      · simp only [hu, hτ0, ↓reduceIte, abs_zero]; positivity
      · simp only [hu, hτ0, ↓reduceIte]
        have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
        refine (abs_sub _ _).trans (add_le_add ((hCS (τ + s) ⟨by linarith [hs.1], by linarith [hτ.2]⟩).1 x)
          ((hCS' τ ⟨hτpos, by linarith [hτ.2, hs.1]⟩).1 x))⟩)
    (fun τ hτ => (g.continuous_laplaceBeltrami (hC2 τ hτ)).neg)
    (fun a b ha hb => ⟨CL * CS + CL * CS', fun τ hτ x => by
      have hτ' : τ ∈ Ioo 0 (1 - s) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      simp only [hu', abs_neg]
      rw [huS τ hτ'.1.ne', laplaceBeltrami_sub_ofRiemannian (A.solOp_heat hN hfc (hin τ hτ').1).1
        (A.solOp_heat hN hhc (hin τ hτ').2).1 x]
      exact (abs_sub _ _).trans (add_le_add
        (hCL _ (A.solOp_heat hN hfc (hin τ hτ').1).1 _ (hCS _ ⟨(hin τ hτ').1.1, (hin τ hτ').1.2.le⟩).2 x)
        (hCL _ (A.solOp_heat hN hhc (hin τ hτ').2).1 _ (hCS' _ ⟨(hin τ hτ').2.1, (hin τ hτ').2.2.le⟩).2 x))⟩)
    (fun x => by simp only [hu, ↓reduceIte])
    hC2 hd (fun τ _ x => by simp only [hu']; ring)
  intro τ hτ x
  have := hres τ ⟨hτ.1.le, hτ.2⟩ x
  simp only [hu, hτ.1.ne', ↓reduceIte] at this
  linarith

/-- **The semigroup property of the Levi kernel**: `K(t + s, x, y) = ∫ K(t, x, z) K(s, z, y) dvol(z)` for `s, t > 0`
with `s + t < 1`. -/
theorem leviKernel_semigroup [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : t + s < 1) (x y : M) :
    A.leviKernel (t + s) x y =
      ∫ z, A.leviKernel t x z * A.leviKernel s z y ∂(NondegMetric.ofRiemannian hR).volumeMeasure := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  have := (NondegMetric.ofRiemannian hR).isOpenPosMeasure_volumeMeasure
  have hs1 : s ∈ Ioc (0 : ℝ) 1 := ⟨hs, by linarith⟩
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, by linarith⟩
  have hts1 : t + s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, hst.le⟩
  have hKs := A.continuous_leviKernel hN hs1
  have hKt := A.continuous_leviKernel hN ht1
  have hKts := A.continuous_leviKernel hN hts1
  have hcpt : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF =>
    hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have hcpt2 : ∀ {F : M × M → ℝ}, Continuous F → Integrable F (μ.prod μ) := fun hF =>
    hF.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  -- `y ↦ ∫ K(t, x, z) K(s, z, y) dz` is continuous
  have hRc : Continuous fun y => ∫ z, A.leviKernel t x z * A.leviKernel s z y ∂μ := by
    obtain ⟨Bt, hBt⟩ := isCompact_univ.exists_bound_of_continuousOn hKt.continuousOn
    obtain ⟨Bs, hBs⟩ := isCompact_univ.exists_bound_of_continuousOn hKs.continuousOn
    refine continuous_of_dominated (bound := fun _ => Bt * Bs) (fun y => ?_) (fun y => ?_) (integrable_const _)
      (Eventually.of_forall fun z => ?_)
    · exact ((hKt.comp (continuous_const.prodMk continuous_id)).mul
        (hKs.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      rw [norm_mul]
      exact mul_le_mul (hBt (x, z) (mem_univ _)) (hBs (z, y) (mem_univ _)) (norm_nonneg _)
        ((norm_nonneg _).trans (hBt (x, z) (mem_univ _)))
    · exact continuous_const.mul (hKs.comp (continuous_const.prodMk continuous_id))
  set D : M → ℝ := fun y => A.leviKernel (t + s) x y - ∫ z, A.leviKernel t x z * A.leviKernel s z y ∂μ with hD
  have hDc : Continuous D := (hKts.comp (continuous_const.prodMk continuous_id)).sub hRc
  have hae := ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, Fin n → ℝ) (μ := μ) (f := D)
    hDc.locallyIntegrable fun f hf _ => by
      have hfc := hf.continuous
      have hsg := A.solOp_semigroup hN hf ⟨hs, by linarith⟩ t ⟨ht, by linarith⟩ x
      simp only [solOp] at hsg
      have hswap := integral_integral_swap (μ := μ) (ν := μ)
        (f := fun y z => f y * (A.leviKernel t x z * A.leviKernel s z y))
        (hcpt2 ((hfc.comp continuous_fst).mul ((hKt.comp (continuous_const.prodMk continuous_snd)).mul
          (hKs.comp (continuous_snd.prodMk continuous_fst)))))
      have h1 : ∫ y, f y • D y ∂μ = (∫ y, A.leviKernel (t + s) x y * f y ∂μ) -
          ∫ y, ∫ z, f y * (A.leviKernel t x z * A.leviKernel s z y) ∂μ ∂μ := by
        rw [← integral_sub (f := fun y => A.leviKernel (t + s) x y * f y)
          (g := fun y => ∫ z, f y * (A.leviKernel t x z * A.leviKernel s z y) ∂μ)
          (hcpt ((hKts.comp (continuous_const.prodMk continuous_id)).mul hfc))
          (hcpt ((hfc.mul hRc).congr fun y => (MeasureTheory.integral_const_mul _ _).symm))]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [smul_eq_mul, hD]
        rw [MeasureTheory.integral_const_mul]; ring
      have h2 : ∫ y, ∫ z, f y * (A.leviKernel t x z * A.leviKernel s z y) ∂μ ∂μ =
          ∫ z, A.leviKernel t x z * ∫ y, A.leviKernel s z y * f y ∂μ ∂μ := by
        rw [hswap]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only
        rw [← MeasureTheory.integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y => by ring)
      rw [h1, h2, sub_eq_zero]
      exact hsg
  have heq := (Continuous.ae_eq_iff_eq μ hDc continuous_const).1 hae
  have := congrFun heq y
  simp only [hD] at this
  linarith

end ParametrixAtlas

end Lightlike
