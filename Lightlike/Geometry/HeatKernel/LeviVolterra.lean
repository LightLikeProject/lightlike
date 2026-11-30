import Mathlib
import Lightlike.Geometry.HeatKernel.LeviContinuity

/-!
# The Volterra equation of the Levi series

For a remainder `R` continuous on `(0, 1] × X × X` with `|R(τ)| ≤ a τ^α` (`α ≥ 0`), the Volterra series
`Φ = Σ_k (−1)^k r^{(k)}` solves the Volterra integral equation `Φ = R − R # Φ` on `(0, 1] × X × X`
(`Lightlike.levi_series_volterra`). The series is integrated term by term by dominated convergence, first in space and
then in time (`Lightlike.hasSum_levi_conv_series`). This is the equation that makes `K = H − H # Φ` a solution of the
heat equation (Liu Bo, *Note on Global Analysis on Manifolds*, (3.2.14)–(3.2.16), p. 112, and Lemma 3.2.4, p. 114,
read).
-/

open Set Filter MeasureTheory intervalIntegral Nat

noncomputable section

namespace Lightlike

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [FirstCountableTopology X]
  {μ : Measure X} [IsFiniteMeasure μ]

omit [FirstCountableTopology X] in
/-- The space integral of a product of continuous kernels is continuous in the time of the second factor. -/
theorem continuousOn_inner_time {P Q : ℝ → X → X → ℝ} {A B : ℝ}
    (hPb : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x z, |P τ x z| ≤ A) (hQb : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z y, |Q s z y| ≤ B)
    (hP : ContinuousOn (fun p : ℝ × X × X => P p.1 p.2.1 p.2.2) (leviDom X))
    (hQ : ContinuousOn (fun p : ℝ × X × X => Q p.1 p.2.1 p.2.2) (leviDom X)) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (x y : X) : ContinuousOn (fun s => ∫ z, P (t - s) x z * Q s z y ∂μ) (Ioo 0 t) := by
  have hts : ∀ s ∈ Ioo 0 t, t - s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  have hs1 : ∀ s ∈ Ioo 0 t, s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨hs.1, by linarith [hs.2, ht.2]⟩
  refine continuousOn_of_dominated (bound := fun _ => A * B) ?_ ?_ (integrable_const _) ?_
  · intro s hs
    exact ((continuous_of_continuousOn_leviDom hP (hts s hs) _).mul
      (continuous_of_continuousOn_leviDom' hQ (hs1 s hs) _)).aestronglyMeasurable
  · intro s hs
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hPb _ (hts s hs) _ _) (hQb _ (hs1 s hs) _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (hPb _ (hts s hs) x z))
  · refine Eventually.of_forall fun z => ?_
    have h1 : ContinuousOn (fun s => P (t - s) x z) (Ioo 0 t) :=
      hP.comp (f := fun s : ℝ => ((t - s, x, z) : ℝ × X × X)) (Continuous.continuousOn (by fun_prop))
        (fun s hs => ⟨hts s hs, mem_univ _⟩)
    have h2 : ContinuousOn (fun s => Q s z y) (Ioo 0 t) :=
      hQ.comp (f := fun s : ℝ => ((s, z, y) : ℝ × X × X)) (Continuous.continuousOn (by fun_prop))
        (fun s hs => ⟨hs1 s hs, mem_univ _⟩)
    exact h1.mul h2

/-- **Term-by-term convolution of the Volterra series**: `R # Φ = Σ_k (−1)^k r^{(k+1)}` on `(0, 1]`. -/
theorem hasSum_levi_conv_series {R : ℝ → X → X → ℝ} {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α)
    (hR : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x y, |R τ x y| ≤ a * τ ^ α)
    (hRc : ContinuousOn (fun p : ℝ × X × X => R p.1 p.2.1 p.2.2) (leviDom X)) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (x y : X) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * levi_iter μ R (k + 1) t x y) (levi_conv μ R (levi_series μ R) t x y) := by
  set V := μ.real univ with hV
  set c : ℕ → ℝ := fun k => a ^ (k + 1) * V ^ k / k ! with hc
  have hc0 : ∀ k, 0 ≤ c k := fun k => by positivity
  have hR1 : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x y, |R τ x y| ≤ a := fun τ hτ x y =>
    (hR τ hτ x y).trans (mul_le_of_le_one_right ha (Real.rpow_le_one hτ.1.le hτ.2 hα))
  have hit := fun k => abs_levi_iter_le_const (μ := μ) ha hα hR k
  have hitc := fun k => continuousOn_levi_iter (μ := μ) ha hα hR hRc k
  have hts : ∀ s ∈ Ioo 0 t, t - s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  have hs1 : ∀ s ∈ Ioo 0 t, s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨hs.1, by linarith [hs.2, ht.2]⟩
  -- the space integral, term by term
  have hin : ∀ s ∈ Ioo 0 t, HasSum (fun k : ℕ => (-1 : ℝ) ^ k * ∫ z, R (t - s) x z * levi_iter μ R k s z y ∂μ)
      (∫ z, R (t - s) x z * levi_series μ R s z y ∂μ) := by
    intro s hs
    have h := hasSum_integral_of_dominated_convergence (μ := μ)
      (F := fun (k : ℕ) z => (-1 : ℝ) ^ k * (R (t - s) x z * levi_iter μ R k s z y))
      (f := fun z => R (t - s) x z * levi_series μ R s z y) (fun k _ => a * c k)
      (fun k => (continuous_const.mul ((continuous_of_continuousOn_leviDom hRc (hts s hs) x).mul
        (continuous_of_continuousOn_leviDom' (hitc k) (hs1 s hs) y))).aestronglyMeasurable)
      (fun k => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul]
        exact mul_le_mul (hR1 _ (hts s hs) _ _) (hit k s (hs1 s hs) z y) (abs_nonneg _) ha)
      (Eventually.of_forall fun _ => (summable_levi_bound a V).mul_left a)
      (integrable_const _)
      (Eventually.of_forall fun z => by
        have := ((abs_levi_series_le (μ := μ) ha hα hR s (hs1 s hs) z y).1.hasSum).mul_left (R (t - s) x z)
        convert this using 1
        · funext k; ring
        · rfl)
    simpa only [MeasureTheory.integral_const_mul] using h
  -- the time integral, term by term
  have hout := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioo 0 t))
    (F := fun (k : ℕ) s => (-1 : ℝ) ^ k * ∫ z, R (t - s) x z * levi_iter μ R k s z y ∂μ)
    (f := fun s => ∫ z, R (t - s) x z * levi_series μ R s z y ∂μ) (fun k _ => a * c k * V)
    (fun k => (continuousOn_const.mul (continuousOn_inner_time hR1 (hit k) hRc (hitc k) ht x y)).aestronglyMeasurable
      measurableSet_Ioo)
    (fun k => (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hR1 _ (hts s hs) _ _) (hit k s (hs1 s hs) z y) (abs_nonneg _) ha))
    (Eventually.of_forall fun _ => ((summable_levi_bound a V).mul_left a).mul_right V)
    (integrableOn_const (by simp))
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hin))
  have hconv : ∀ Q : ℝ → X → X → ℝ, levi_conv μ R Q t x y =
      ∫ s in Ioo 0 t, ∫ z, R (t - s) x z * Q s z y ∂μ := fun Q => by
    rw [levi_conv, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  rw [hconv]
  refine hout.congr_fun fun k => ?_
  simp only [levi_iter]
  rw [hconv, MeasureTheory.integral_const_mul]

/-- **The Volterra equation** `Φ = R − R # Φ` on `(0, 1] × X × X`. -/
theorem levi_series_volterra {R : ℝ → X → X → ℝ} {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α)
    (hR : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x y, |R τ x y| ≤ a * τ ^ α)
    (hRc : ContinuousOn (fun p : ℝ × X × X => R p.1 p.2.1 p.2.2) (leviDom X)) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (x y : X) : levi_series μ R t x y = R t x y - levi_conv μ R (levi_series μ R) t x y := by
  have hs := (abs_levi_series_le (μ := μ) ha hα hR t ht x y).1.hasSum
  have h1 := (hasSum_nat_add_iff' 1).2 hs
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, levi_iter] at h1
  have h2 := (hasSum_levi_conv_series (μ := μ) ha hα hR hRc ht x y).neg
  have h3 : HasSum (fun k : ℕ => (-1 : ℝ) ^ (k + 1) * levi_iter μ R (k + 1) t x y)
      (-levi_conv μ R (levi_series μ R) t x y) := by
    convert h2 using 1; funext k; ring
  have := h1.unique h3
  have e : levi_series μ R t x y = ∑' k : ℕ, (-1 : ℝ) ^ k * levi_iter μ R k t x y := rfl
  rw [e]
  linarith

end Lightlike
