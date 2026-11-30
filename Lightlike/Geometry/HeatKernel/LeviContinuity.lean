import Mathlib
import Lightlike.Geometry.HeatKernel.LeviConvolution

/-!
# Continuity of Levi's convolution and of the Volterra series

On a topological finite measure space `(X, μ)`, the convolution `P # Q` of two kernels that are continuous on
`(0, 1] × X × X` and bounded there is again continuous on `(0, 1] × X × X` (`Lightlike.continuousOn_levi_conv`).
The proof writes `(P # Q)(t) = t ∫₀¹ ∫_X P(t − tσ, x, z) Q(tσ, z, y) dμ(z) dσ` and applies dominated convergence twice.
Hence every iterated remainder `r^{(k)}` is continuous (`continuousOn_levi_iter`), and the Volterra series
`Φ = Σ_k (−1)^k r^{(k)}` converges uniformly on `(0, 1] × X × X` to a continuous kernel with `|Φ| ≤ a e^{a μ(X)}`
(`Lightlike.continuousOn_levi_series`, `abs_levi_series_le`; Liu Bo, *Note on Global Analysis on Manifolds*,
Lemma 3.2.4, p. 114, read).
-/

open Set Filter MeasureTheory intervalIntegral Nat

noncomputable section

namespace Lightlike

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [FirstCountableTopology X]
  (μ : Measure X) [IsFiniteMeasure μ]

/-- The domain `(0, 1] × X × X` of the kernels. -/
abbrev leviDom (X : Type*) : Set (ℝ × X × X) := Ioc (0 : ℝ) 1 ×ˢ univ

/-- The rescaled inner integral `G(σ, t, x, y) = ∫_X P(t − tσ, x, z) Q(tσ, z, y) dμ(z)`. -/
def leviInner (P Q : ℝ → X → X → ℝ) (q : ℝ × ℝ × X × X) : ℝ :=
  ∫ z, P (q.2.1 - q.2.1 * q.1) q.2.2.1 z * Q (q.2.1 * q.1) z q.2.2.2 ∂μ

omit [TopologicalSpace X] [OpensMeasurableSpace X] [FirstCountableTopology X] [IsFiniteMeasure μ] in
/-- The convolution in the rescaled time variable: `(P # Q)(t) = t ∫_{(0,1)} G(σ, t, ·, ·) dσ`. -/
theorem levi_conv_eq (P Q : ℝ → X → X → ℝ) {t : ℝ} (ht : 0 < t) (x y : X) :
    levi_conv μ P Q t x y = t * ∫ σ in Ioo (0 : ℝ) 1, leviInner μ P Q (σ, t, x, y) := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun s => ∫ z, P (t - s) x z * Q s z y ∂μ) ht.ne'
  rw [mul_zero, mul_one] at h
  rw [levi_conv, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [leviInner]
  rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

variable {μ}

omit [MeasurableSpace X] [OpensMeasurableSpace X] [FirstCountableTopology X] in
/-- A kernel continuous on `(0, 1] × X × X` is continuous in its last variable at every time of `(0, 1]`. -/
theorem continuous_of_continuousOn_leviDom {P : ℝ → X → X → ℝ}
    (hP : ContinuousOn (fun p : ℝ × X × X => P p.1 p.2.1 p.2.2) (leviDom X)) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (x : X) : Continuous (P τ x) :=
  continuousOn_univ.1 <| (hP.comp (f := fun z : X => ((τ, x, z) : ℝ × X × X))
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
    (fun _ _ => ⟨hτ, mem_univ _⟩) : ContinuousOn (fun z => P τ x z) univ)

omit [MeasurableSpace X] [OpensMeasurableSpace X] [FirstCountableTopology X] in
/-- A kernel continuous on `(0, 1] × X × X` is continuous in its middle variable at every time of `(0, 1]`. -/
theorem continuous_of_continuousOn_leviDom' {P : ℝ → X → X → ℝ}
    (hP : ContinuousOn (fun p : ℝ × X × X => P p.1 p.2.1 p.2.2) (leviDom X)) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (y : X) : Continuous (fun z => P τ z y) :=
  continuousOn_univ.1 <| (hP.comp (f := fun z : X => ((τ, z, y) : ℝ × X × X))
    (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
    (fun _ _ => ⟨hτ, mem_univ _⟩) : ContinuousOn (fun z => P τ z y) univ)

theorem mem_Ioc_sub_mul {σ t : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    t - t * σ ∈ Ioc (0 : ℝ) 1 := by
  constructor
  · nlinarith [hσ.2, ht.1]
  · nlinarith [hσ.1, ht.1, ht.2]

theorem mem_Ioc_mul {σ t : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) : t * σ ∈ Ioc (0 : ℝ) 1 :=
  ⟨mul_pos ht.1 hσ.1, by nlinarith [hσ.2, ht.1, ht.2, hσ.1]⟩

/-- **The rescaled inner integral is continuous** on `(0, 1) × (0, 1] × X × X`. -/
theorem continuousOn_leviInner {P Q : ℝ → X → X → ℝ} {A B : ℝ}
    (hPb : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x z, |P τ x z| ≤ A) (hQb : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z y, |Q s z y| ≤ B)
    (hP : ContinuousOn (fun p : ℝ × X × X => P p.1 p.2.1 p.2.2) (leviDom X))
    (hQ : ContinuousOn (fun p : ℝ × X × X => Q p.1 p.2.1 p.2.2) (leviDom X)) :
    ContinuousOn (leviInner μ P Q) (Ioo (0 : ℝ) 1 ×ˢ leviDom X) := by
  refine continuousOn_of_dominated (bound := fun _ => A * B) ?_ ?_ (integrable_const _) ?_
  · rintro q ⟨hσ, ht, -⟩
    exact ((continuous_of_continuousOn_leviDom hP (mem_Ioc_sub_mul hσ ht) _).mul
      (continuous_of_continuousOn_leviDom' hQ (mem_Ioc_mul hσ ht) _)).aestronglyMeasurable
  · rintro q ⟨hσ, ht, -⟩
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hPb _ (mem_Ioc_sub_mul hσ ht) _ _) (hQb _ (mem_Ioc_mul hσ ht) _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (hPb _ (mem_Ioc_sub_mul hσ ht) q.2.2.1 z))
  · refine Eventually.of_forall fun z => ?_
    have h1 : ContinuousOn (fun q : ℝ × ℝ × X × X => P (q.2.1 - q.2.1 * q.1) q.2.2.1 z)
        (Ioo (0 : ℝ) 1 ×ˢ leviDom X) :=
      hP.comp (f := fun q : ℝ × ℝ × X × X => ((q.2.1 - q.2.1 * q.1, q.2.2.1, z) : ℝ × X × X))
        (Continuous.continuousOn (by fun_prop))
        (fun q (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ leviDom X) => ⟨mem_Ioc_sub_mul hq.1 hq.2.1, mem_univ _⟩)
    have h2 : ContinuousOn (fun q : ℝ × ℝ × X × X => Q (q.2.1 * q.1) z q.2.2.2) (Ioo (0 : ℝ) 1 ×ˢ leviDom X) :=
      hQ.comp (f := fun q : ℝ × ℝ × X × X => ((q.2.1 * q.1, z, q.2.2.2) : ℝ × X × X))
        (Continuous.continuousOn (by fun_prop))
        (fun q (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ leviDom X) => ⟨mem_Ioc_mul hq.1 hq.2.1, mem_univ _⟩)
    exact h1.mul h2

/-- **Levi's convolution of continuous bounded kernels is continuous** on `(0, 1] × X × X`. -/
theorem continuousOn_levi_conv {P Q : ℝ → X → X → ℝ} {A B : ℝ}
    (hPb : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x z, |P τ x z| ≤ A) (hQb : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z y, |Q s z y| ≤ B)
    (hP : ContinuousOn (fun p : ℝ × X × X => P p.1 p.2.1 p.2.2) (leviDom X))
    (hQ : ContinuousOn (fun p : ℝ × X × X => Q p.1 p.2.1 p.2.2) (leviDom X)) :
    ContinuousOn (fun p : ℝ × X × X => levi_conv μ P Q p.1 p.2.1 p.2.2) (leviDom X) := by
  have hG := continuousOn_leviInner (μ := μ) hPb hQb hP hQ
  have hI : ContinuousOn (fun p : ℝ × X × X => ∫ σ in Ioo (0 : ℝ) 1, leviInner μ P Q (σ, p)) (leviDom X) := by
    refine continuousOn_of_dominated (bound := fun _ => A * B * μ.real univ) ?_ ?_
      (integrableOn_const (by simp)) ?_
    · intro p hp
      exact (hG.comp (f := fun σ : ℝ => ((σ, p) : ℝ × ℝ × X × X))
        (continuous_id.prodMk continuous_const).continuousOn (fun σ hσ => ⟨hσ, hp⟩) :
        ContinuousOn (fun σ => leviInner μ P Q (σ, p)) (Ioo 0 1)).aestronglyMeasurable measurableSet_Ioo
    · intro p hp
      refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun σ hσ => ?_)
      refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hPb _ (mem_Ioc_sub_mul hσ hp.1) _ _) (hQb _ (mem_Ioc_mul hσ hp.1) _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (hPb _ (mem_Ioc_sub_mul hσ hp.1) p.2.1 z))
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun σ hσ => ?_)
      exact hG.comp (f := fun p : ℝ × X × X => ((σ, p) : ℝ × ℝ × X × X))
        (continuous_const.prodMk continuous_id).continuousOn (fun p hp => ⟨hσ, hp⟩)
  refine (continuousOn_fst.mul hI).congr fun p hp => ?_
  exact levi_conv_eq μ P Q hp.1.1 _ _

omit [TopologicalSpace X] [OpensMeasurableSpace X] [FirstCountableTopology X] in
/-- The bound of the `k`-th iterated remainder as a constant on `(0, 1]`. -/
theorem abs_levi_iter_le_const {R : ℝ → X → X → ℝ} {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α)
    (hR : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x y, |R τ x y| ≤ a * τ ^ α) (k : ℕ) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y, |levi_iter μ R k t x y| ≤ a ^ (k + 1) * μ.real univ ^ k / k ! := by
  intro t ht x y
  refine (abs_levi_iter_le μ ha hα hR k t ht x y).trans ?_
  have h1 : t ^ ((k + 1 : ℕ) * α + k) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by positivity)
  have h0 : 0 ≤ a ^ (k + 1) * (μ univ).toReal ^ k / k ! := by positivity
  calc _ ≤ a ^ (k + 1) * (μ univ).toReal ^ k / k ! * 1 := mul_le_mul_of_nonneg_left h1 h0
    _ = _ := by rw [mul_one]; rfl

/-- **Every iterated remainder of a continuous remainder is continuous** on `(0, 1] × X × X`. -/
theorem continuousOn_levi_iter {R : ℝ → X → X → ℝ} {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α)
    (hR : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x y, |R τ x y| ≤ a * τ ^ α)
    (hRc : ContinuousOn (fun p : ℝ × X × X => R p.1 p.2.1 p.2.2) (leviDom X)) (k : ℕ) :
    ContinuousOn (fun p : ℝ × X × X => levi_iter μ R k p.1 p.2.1 p.2.2) (leviDom X) := by
  have hR1 : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x y, |R τ x y| ≤ a := fun τ hτ x y =>
    (hR τ hτ x y).trans (mul_le_of_le_one_right ha (Real.rpow_le_one hτ.1.le hτ.2 hα))
  induction k with
  | zero => exact hRc
  | succ k ih =>
    exact continuousOn_levi_conv hR1 (abs_levi_iter_le_const ha hα hR k) hRc ih

/-- **The Volterra series** `Φ = Σ_k (−1)^k r^{(k)}`. -/
def levi_series (μ : Measure X) (R : ℝ → X → X → ℝ) (t : ℝ) (x y : X) : ℝ :=
  ∑' k, (-1 : ℝ) ^ k * levi_iter μ R k t x y

theorem summable_levi_bound (a V : ℝ) : Summable fun k : ℕ => a ^ (k + 1) * V ^ k / k ! := by
  have := (Real.summable_pow_div_factorial (a * V)).mul_left a
  refine this.congr fun k => ?_
  rw [mul_pow]; ring

/-- **The Volterra series converges uniformly to a continuous kernel** on `(0, 1] × X × X`. -/
theorem continuousOn_levi_series {R : ℝ → X → X → ℝ} {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α)
    (hR : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x y, |R τ x y| ≤ a * τ ^ α)
    (hRc : ContinuousOn (fun p : ℝ × X × X => R p.1 p.2.1 p.2.2) (leviDom X)) :
    ContinuousOn (fun p : ℝ × X × X => levi_series μ R p.1 p.2.1 p.2.2) (leviDom X) := by
  refine continuousOn_tsum (u := fun k : ℕ => a ^ (k + 1) * μ.real univ ^ k / k !)
    (fun k => continuousOn_const.mul (continuousOn_levi_iter ha hα hR hRc k)) (summable_levi_bound _ _)
    fun k p hp => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_levi_iter_le_const ha hα hR k p.1 hp.1 _ _

omit [TopologicalSpace X] [OpensMeasurableSpace X] [FirstCountableTopology X] in
/-- **The bound of the Volterra series**: `|Φ(t, x, y)| ≤ a e^{a μ(X)}` on `(0, 1]`, and the series is summable. -/
theorem abs_levi_series_le {R : ℝ → X → X → ℝ} {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α)
    (hR : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x y, |R τ x y| ≤ a * τ ^ α) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y, Summable (fun k : ℕ => (-1 : ℝ) ^ k * levi_iter μ R k t x y) ∧
      |levi_series μ R t x y| ≤ a * Real.exp (a * μ.real univ) := by
  intro t ht x y
  have hb : ∀ k : ℕ, ‖(-1 : ℝ) ^ k * levi_iter μ R k t x y‖ ≤ a ^ (k + 1) * μ.real univ ^ k / k ! := fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_levi_iter_le_const ha hα hR k t ht x y
  have hs := (summable_levi_bound a (μ.real univ)).of_norm_bounded hb
  refine ⟨hs, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum hb (summable_levi_bound _ _)).trans
    (le_of_eq ?_))
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
  exact tsum_congr fun k => by rw [mul_pow]; ring

end Lightlike
