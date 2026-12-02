import Lightlike.Gauge.Connection.SmallLoop
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The small-loop estimates, uniformly on a compact set

`SmallLoop.lean` proves `squareHolonomy_eq` with constants that depend on the base point `x`. Summing the estimate over
a subdivision of a parallelogram needs constants that hold for every base point of a compact set at once. This file
gives the uniform versions, starting from the uniform Taylor bound.

* `taylor_one_unif`: for `f` of class `C²` and `S` compact, one pair `K, δ` gives
  `‖f z - f x - Df(x)(z - x)‖ ≤ K ‖z - x‖²` for every `x ∈ S` and `‖z - x‖ ≤ δ`. The second derivative is bounded on a
  closed thickening of `S` (Mathlib's `IsCompact.exists_cthickening_subset_open`).
* `lipschitz_near_unif`: one pair `L, δ` gives `‖A z - A x‖ ≤ L ‖z - x‖` for every `x ∈ S` and `‖z - x‖ ≤ δ`.
-/

open Set Metric

namespace Lightlike.Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The Taylor bound of order one, uniform on a compact set.** -/
lemma taylor_one_unif {f : E → F} (hf : ContDiff ℝ 2 f) {S : Set E} (hS : IsCompact S) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ x ∈ S, ∀ z, ‖z - x‖ ≤ δ →
      ‖f z - f x - fderiv ℝ f x (z - x)‖ ≤ K * ‖z - x‖ ^ 2 := by
  have hD : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hDd : Differentiable ℝ (fderiv ℝ f) := hD.differentiable (by norm_num)
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ f)) := hD.continuous_fderiv (by norm_num)
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hn : Continuous fun u => ‖fderiv ℝ (fderiv ℝ f) u‖ :=
    (continuous_norm (E := E →L[ℝ] E →L[ℝ] F)).comp hD2c
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hn.continuousOn
  set K := |M| + 1 with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set U := {u : E | ‖fderiv ℝ (fderiv ℝ f) u‖ < K} with hU
  have hUo : IsOpen U := isOpen_lt hn continuous_const
  have hSU : S ⊆ U := fun x hx => by
    have := (Real.le_norm_self _).trans (hM x hx)
    show ‖fderiv ℝ (fderiv ℝ f) x‖ < K
    rw [hK]; linarith [le_abs_self M]
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_cthickening_subset_open hUo hSU
  refine ⟨K, δ, hK0, hδ, fun x hx z hz => ?_⟩
  have hball : closedBall x δ ⊆ U := fun u hu =>
    hδU (mem_cthickening_of_dist_le u x δ S hx (mem_closedBall.1 hu))
  have hlip : ∀ w ∈ closedBall x δ, ‖fderiv ℝ f w - fderiv ℝ f x‖ ≤ K * ‖w - x‖ := by
    intro w hw
    have := (convex_closedBall x δ).norm_image_sub_le_of_norm_fderiv_le (fun u _ => hDd u)
      (fun u hu => (hball hu).le) (mem_closedBall_self hδ.le) hw
    simpa [mul_comm] using this
  set ρ := ‖z - x‖ with hρ
  have hsub : closedBall x ρ ⊆ closedBall x δ := closedBall_subset_closedBall hz
  have hbd : ∀ u ∈ closedBall x ρ, ‖fderiv ℝ f u - fderiv ℝ f x‖ ≤ K * ρ := fun u hu =>
    calc ‖fderiv ℝ f u - fderiv ℝ f x‖ ≤ K * ‖u - x‖ := hlip u (hsub hu)
      _ ≤ K * ρ := mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact mem_closedBall.1 hu) hK0
  have := (convex_closedBall x ρ).norm_image_sub_le_of_norm_fderiv_le' (φ := fderiv ℝ f x)
    (fun u _ => hfd u) hbd (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  refine this.trans (le_of_eq ?_)
  rw [hρ]; ring

variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄]

/-- **The first-order bound of a `C²` connection, uniform on a compact set.** -/
lemma lipschitz_near_unif {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) {S : Set E} (hS : IsCompact S) :
    ∃ L δ : ℝ, 0 ≤ L ∧ 0 < δ ∧ ∀ x ∈ S, ∀ z, ‖z - x‖ ≤ δ → ‖A z - A x‖ ≤ L * ‖z - x‖ := by
  obtain ⟨K, δ, hK, hδ, hT⟩ := taylor_one_unif hA hS
  have hDc : Continuous (fderiv ℝ A) := hA.continuous_fderiv (by norm_num)
  have hn : Continuous fun u => ‖fderiv ℝ A u‖ := (continuous_norm (E := E →L[ℝ] E →L[ℝ] 𝔄)).comp hDc
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hn.continuousOn
  refine ⟨|M| + K * δ, δ, by positivity, hδ, fun x hx z hz => ?_⟩
  have h1 := hT x hx z hz
  have hMx : ‖fderiv ℝ A x‖ ≤ |M| := ((Real.le_norm_self _).trans (hM x hx)).trans (le_abs_self M)
  calc ‖A z - A x‖ = ‖(A z - A x - fderiv ℝ A x (z - x)) + fderiv ℝ A x (z - x)‖ := by rw [sub_add_cancel]
    _ ≤ ‖A z - A x - fderiv ℝ A x (z - x)‖ + ‖fderiv ℝ A x (z - x)‖ := norm_add_le _ _
    _ ≤ K * ‖z - x‖ ^ 2 + |M| * ‖z - x‖ :=
        add_le_add h1 ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hMx (norm_nonneg _)))
    _ ≤ (|M| + K * δ) * ‖z - x‖ := by
        have : K * ‖z - x‖ ^ 2 ≤ K * δ * ‖z - x‖ := by
          rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hK) (norm_nonneg _)
        nlinarith


open MeasureTheory intervalIntegral in
open scoped Interval in
/-- The first Dyson term to second order, the expansion at `x` from a Taylor bound at `x`. -/
lemma dyson1_expansion_of [CompleteSpace 𝔄] {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) {x : E} {K δ : ℝ} (hK : 0 ≤ K)
    (hT : ∀ z, ‖z - x‖ ≤ δ → ‖A z - A x - fderiv ℝ A x (z - x)‖ ≤ K * ‖z - x‖ ^ 2) :
    ∀ y ζ : E, ‖y - x‖ + ‖ζ‖ ≤ δ →
      ‖dyson1 A y ζ - (A x ζ + fderiv ℝ A x (y - x) ζ + (1 / 2 : ℝ) • fderiv ℝ A x ζ ζ)‖ ≤
        K * (‖y - x‖ + ‖ζ‖) ^ 2 * ‖ζ‖ := by
  intro y ζ hyz
  have hcA : Continuous A := hA.continuous
  set D := fderiv ℝ A x with hD
  have hpoly : ∫ s in (0 : ℝ)..1, (A x ζ + D (y - x) ζ + s • D ζ ζ) =
      A x ζ + D (y - x) ζ + (1 / 2 : ℝ) • D ζ ζ := by
    rw [intervalIntegral.integral_add (intervalIntegrable_const) (by
        exact (continuous_id.smul continuous_const).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_smul_const, integral_id]
    norm_num
  have hcf : Continuous fun s : ℝ => A (y + s • ζ) ζ :=
    (hcA.comp (by fun_prop : Continuous fun s : ℝ => y + s • ζ)).clm_apply continuous_const
  unfold dyson1
  rw [← hpoly, ← intervalIntegral.integral_sub (hcf.intervalIntegrable _ _) (by
      exact (continuous_const.add (continuous_id.smul continuous_const)).intervalIntegrable _ _)]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := K * (‖y - x‖ + ‖ζ‖) ^ 2 * ‖ζ‖)
    (f := fun s => A (y + s • ζ) ζ - (A x ζ + D (y - x) ζ + s • D ζ ζ)) fun s hs => by
      have hs' : s ∈ Icc (0 : ℝ) 1 := by rw [uIoc_of_le zero_le_one] at hs; exact ⟨hs.1.le, hs.2⟩
      have hz : ‖(y + s • ζ) - x‖ ≤ ‖y - x‖ + ‖ζ‖ := by
        calc ‖(y + s • ζ) - x‖ = ‖(y - x) + s • ζ‖ := by congr 1; abel
          _ ≤ ‖y - x‖ + ‖s • ζ‖ := norm_add_le _ _
          _ ≤ ‖y - x‖ + ‖ζ‖ := by
              rw [norm_smul, Real.norm_of_nonneg hs'.1]
              nlinarith [norm_nonneg ζ, hs'.2]
      have h1 := hT (y + s • ζ) (hz.trans hyz)
      have e : A (y + s • ζ) ζ - (A x ζ + D (y - x) ζ + s • D ζ ζ) =
          (A (y + s • ζ) - A x - D ((y + s • ζ) - x)) ζ := by
        simp only [ContinuousLinearMap.sub_apply, map_add, map_sub, map_smul, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply]
        abel
      rw [e]
      calc ‖(A (y + s • ζ) - A x - D ((y + s • ζ) - x)) ζ‖ ≤ ‖A (y + s • ζ) - A x - D ((y + s • ζ) - x)‖ * ‖ζ‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ K * ‖(y + s • ζ) - x‖ ^ 2 * ‖ζ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ K * (‖y - x‖ + ‖ζ‖) ^ 2 * ‖ζ‖ := by
            gcongr
  rw [sub_zero, abs_one, mul_one] at this
  exact this


/-- **The first Dyson term to second order, uniformly on a compact set.** -/
lemma dyson1_expansion_unif [CompleteSpace 𝔄] {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) {S : Set E}
    (hS : IsCompact S) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ x ∈ S, ∀ y ζ : E, ‖y - x‖ + ‖ζ‖ ≤ δ →
      ‖dyson1 A y ζ - (A x ζ + fderiv ℝ A x (y - x) ζ + (1 / 2 : ℝ) • fderiv ℝ A x ζ ζ)‖ ≤
        K * (‖y - x‖ + ‖ζ‖) ^ 2 * ‖ζ‖ := by
  obtain ⟨K, δ, hK, hδ, hT⟩ := taylor_one_unif hA hS
  exact ⟨K, δ, hK, hδ, fun x hx => dyson1_expansion_of hA hK (hT x hx)⟩


open MeasureTheory intervalIntegral in
open scoped Interval in
/-- The second Dyson term to second order, from a Lipschitz bound at `x`, with its constant explicit. -/
lemma dyson2_expansion_of [CompleteSpace 𝔄] {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) {x : E} {L δ : ℝ}
    (hL : 0 ≤ L) (hδ : 0 < δ) (hLip : ∀ z, ‖z - x‖ ≤ δ → ‖A z - A x‖ ≤ L * ‖z - x‖) :
    ∀ y ζ : E, ‖y - x‖ + ‖ζ‖ ≤ δ →
      ‖dyson2 A y ζ - (1 / 2 : ℝ) • (A x ζ * A x ζ)‖ ≤ (2 * ‖A x‖ * L + L ^ 2 * δ) * (‖y - x‖ + ‖ζ‖) ^ 3 := by
  intro y ζ hyz
  set r := ‖y - x‖ + ‖ζ‖ with hr
  have hr0 : 0 ≤ r := by positivity
  have hζr : ‖ζ‖ ≤ r := by rw [hr]; linarith [norm_nonneg (y - x)]
  set a : 𝔄 := A x ζ with ha
  set M : ℝ → 𝔄 := fun s => A (y + s • ζ) ζ with hM
  have hcM : Continuous M := (hA.continuous.comp (by fun_prop : Continuous fun s : ℝ => y + s • ζ)).clm_apply
    continuous_const
  -- `‖M s - a‖ ≤ L r ‖ζ‖` on `[0, 1]`
  have he : ∀ s ∈ Icc (0 : ℝ) 1, ‖M s - a‖ ≤ L * r * ‖ζ‖ := by
    intro s hs
    have hz : ‖(y + s • ζ) - x‖ ≤ r := by
      calc ‖(y + s • ζ) - x‖ = ‖(y - x) + s • ζ‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖s • ζ‖ := norm_add_le _ _
        _ ≤ r := by rw [norm_smul, Real.norm_of_nonneg hs.1]; nlinarith [norm_nonneg ζ, hs.2]
    have h1 := hLip (y + s • ζ) (hz.trans hyz)
    calc ‖M s - a‖ = ‖(A (y + s • ζ) - A x) ζ‖ := by simp [hM, ha]
      _ ≤ ‖A (y + s • ζ) - A x‖ * ‖ζ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * ‖(y + s • ζ) - x‖ * ‖ζ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ L * r * ‖ζ‖ := by gcongr
  have hna : ‖a‖ ≤ ‖A x‖ * ‖ζ‖ := ContinuousLinearMap.le_opNorm _ _
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hprim : Continuous fun s => ∫ r in (0 : ℝ)..s, M r :=
    intervalIntegral.continuous_primitive (fun _ _ => hcM.intervalIntegrable _ _) 0
  have hpoly : ∫ s in (0 : ℝ)..1, s • (a * a) = (1 / 2 : ℝ) • (a * a) := by
    rw [intervalIntegral.integral_smul_const, integral_id]; norm_num
  have hdiff : dyson2 A y ζ - (1 / 2 : ℝ) • (a * a) =
      ∫ s in (0 : ℝ)..1, ((M s - a) * (∫ r in (0 : ℝ)..s, M r) + a * ∫ r in (0 : ℝ)..s, (M r - a)) := by
    rw [← hpoly]
    unfold dyson2
    rw [← intervalIntegral.integral_sub (f := fun s => A (y + s • ζ) ζ * ∫ r in (0 : ℝ)..s, A (y + r • ζ) ζ)
      (g := fun s => s • (a * a)) ((hcM.mul hprim).intervalIntegrable _ _)
      ((continuous_id.smul continuous_const).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [intervalIntegral.integral_sub (hcM.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero]
    noncomm_ring
  rw [hdiff]
  have hbd : ∀ s ∈ Ι (0 : ℝ) 1, ‖(M s - a) * (∫ r in (0 : ℝ)..s, M r) + a * ∫ r in (0 : ℝ)..s, (M r - a)‖ ≤
      2 * ‖A x‖ * L * r * ‖ζ‖ ^ 2 + L ^ 2 * r ^ 2 * ‖ζ‖ ^ 2 := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by rw [uIoc_of_le h01] at hs; exact ⟨hs.1.le, hs.2⟩
    have hsub : ∀ t ∈ Ι (0 : ℝ) s, t ∈ Icc (0 : ℝ) 1 := fun t ht => by
      rw [uIoc_of_le hs'.1] at ht; exact ⟨ht.1.le, ht.2.trans hs'.2⟩
    have hs1 : |s - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hs'.1]; exact hs'.2
    have hint1 : ‖∫ r in (0 : ℝ)..s, M r‖ ≤ ‖A x‖ * ‖ζ‖ + L * r * ‖ζ‖ := by
      have := norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := ‖A x‖ * ‖ζ‖ + L * r * ‖ζ‖)
        (f := M) fun t ht => by
          calc ‖M t‖ = ‖(M t - a) + a‖ := by rw [sub_add_cancel]
            _ ≤ ‖M t - a‖ + ‖a‖ := norm_add_le _ _
            _ ≤ L * r * ‖ζ‖ + ‖A x‖ * ‖ζ‖ := add_le_add (he t (hsub t ht)) hna
            _ = _ := by ring
      calc _ ≤ (‖A x‖ * ‖ζ‖ + L * r * ‖ζ‖) * |s - 0| := this
        _ ≤ (‖A x‖ * ‖ζ‖ + L * r * ‖ζ‖) * 1 := mul_le_mul_of_nonneg_left hs1 (by positivity)
        _ = _ := mul_one _
    have hint2 : ‖∫ r in (0 : ℝ)..s, (M r - a)‖ ≤ L * r * ‖ζ‖ := by
      have := norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := L * r * ‖ζ‖)
        (f := fun t => M t - a) fun t ht => he t (hsub t ht)
      calc _ ≤ L * r * ‖ζ‖ * |s - 0| := this
        _ ≤ L * r * ‖ζ‖ * 1 := mul_le_mul_of_nonneg_left hs1 (by positivity)
        _ = _ := mul_one _
    calc ‖(M s - a) * (∫ r in (0 : ℝ)..s, M r) + a * ∫ r in (0 : ℝ)..s, (M r - a)‖
        ≤ ‖M s - a‖ * ‖∫ r in (0 : ℝ)..s, M r‖ + ‖a‖ * ‖∫ r in (0 : ℝ)..s, (M r - a)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (L * r * ‖ζ‖) * (‖A x‖ * ‖ζ‖ + L * r * ‖ζ‖) + (‖A x‖ * ‖ζ‖) * (L * r * ‖ζ‖) :=
          add_le_add (mul_le_mul (he s hs') hint1 (norm_nonneg _) (by positivity))
            (mul_le_mul hna hint2 (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have := norm_integral_le_of_norm_le_const hbd
  rw [sub_zero, abs_one, mul_one] at this
  refine this.trans ?_
  have hζ2 : ‖ζ‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hζr 2
  have hrδ : r ≤ δ := hyz
  calc 2 * ‖A x‖ * L * r * ‖ζ‖ ^ 2 + L ^ 2 * r ^ 2 * ‖ζ‖ ^ 2
      ≤ 2 * ‖A x‖ * L * r * r ^ 2 + L ^ 2 * r ^ 2 * (δ * r) := by
        gcongr
        nlinarith [norm_nonneg ζ]
    _ = (2 * ‖A x‖ * L + L ^ 2 * δ) * r ^ 3 := by ring


/-- **The second Dyson term to second order, uniformly on a compact set.** -/
lemma dyson2_expansion_unif [CompleteSpace 𝔄] {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) {S : Set E}
    (hS : IsCompact S) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ x ∈ S, ∀ y ζ : E, ‖y - x‖ + ‖ζ‖ ≤ δ →
      ‖dyson2 A y ζ - (1 / 2 : ℝ) • (A x ζ * A x ζ)‖ ≤ C * (‖y - x‖ + ‖ζ‖) ^ 3 := by
  obtain ⟨L, δ, hL, hδ, hLip⟩ := lipschitz_near_unif hA hS
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hA.continuous.norm.continuousOn
  refine ⟨2 * |B| * L + L ^ 2 * δ, δ, by positivity, hδ, fun x hx y ζ hyz => ?_⟩
  refine (dyson2_expansion_of hA hL hδ (hLip x hx) y ζ hyz).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have : ‖A x‖ ≤ |B| := ((Real.le_norm_self _).trans (hB x hx)).trans (le_abs_self B)
  nlinarith

end Lightlike.Gauge

namespace Lightlike.Gauge

/-! ### The uniform `Small` calculus: `‖f x ε‖ ≤ C ε^k` for small `ε > 0`, one `C, ε₀` for all `x ∈ S` -/

variable {ι : Type*} {𝔅 : Type*} [NormedRing 𝔅]

/-- `f x` is of order `ε^k` as `ε → 0⁺`, uniformly in `x ∈ S`. -/
def SmallU (S : Set ι) (k : ℕ) (f : ι → ℝ → 𝔅) : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ‖f x ε‖ ≤ C * ε ^ k

variable {S : Set ι}

lemma SmallU.add {k : ℕ} {f g : ι → ℝ → 𝔅} (hf : SmallU S k f) (hg : SmallU S k g) :
    SmallU S k (fun x ε => f x ε + g x ε) := by
  obtain ⟨C₁, e₁, h₁, hf⟩ := hf
  obtain ⟨C₂, e₂, h₂, hg⟩ := hg
  refine ⟨C₁ + C₂, min e₁ e₂, lt_min h₁ h₂, fun x hx ε hε hεe => ?_⟩
  calc ‖f x ε + g x ε‖ ≤ ‖f x ε‖ + ‖g x ε‖ := norm_add_le _ _
    _ ≤ C₁ * ε ^ k + C₂ * ε ^ k := add_le_add (hf x hx ε hε (hεe.trans (min_le_left _ _)))
        (hg x hx ε hε (hεe.trans (min_le_right _ _)))
    _ = (C₁ + C₂) * ε ^ k := by ring

lemma SmallU.neg {k : ℕ} {f : ι → ℝ → 𝔅} (hf : SmallU S k f) : SmallU S k (fun x ε => -f x ε) := by
  obtain ⟨C, e, h, hf⟩ := hf
  exact ⟨C, e, h, fun x hx ε hε hεe => by rw [norm_neg]; exact hf x hx ε hε hεe⟩

lemma SmallU.sub {k : ℕ} {f g : ι → ℝ → 𝔅} (hf : SmallU S k f) (hg : SmallU S k g) :
    SmallU S k (fun x ε => f x ε - g x ε) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma SmallU.mul {k l : ℕ} {f g : ι → ℝ → 𝔅} (hf : SmallU S k f) (hg : SmallU S l g) :
    SmallU S (k + l) (fun x ε => f x ε * g x ε) := by
  obtain ⟨C₁, e₁, h₁, hf⟩ := hf
  obtain ⟨C₂, e₂, h₂, hg⟩ := hg
  refine ⟨C₁ * C₂, min e₁ e₂, lt_min h₁ h₂, fun x hx ε hε hεe => ?_⟩
  have a := hf x hx ε hε (hεe.trans (min_le_left _ _))
  have b := hg x hx ε hε (hεe.trans (min_le_right _ _))
  have hC₁ : 0 ≤ C₁ * ε ^ k := le_trans (norm_nonneg _) a
  calc ‖f x ε * g x ε‖ ≤ ‖f x ε‖ * ‖g x ε‖ := norm_mul_le _ _
    _ ≤ (C₁ * ε ^ k) * (C₂ * ε ^ l) := mul_le_mul a b (norm_nonneg _) hC₁
    _ = C₁ * C₂ * ε ^ (k + l) := by ring

lemma SmallU.mono {k l : ℕ} (hkl : l ≤ k) {f : ι → ℝ → 𝔅} (hf : SmallU S k f) : SmallU S l f := by
  obtain ⟨C, e, h, hf⟩ := hf
  refine ⟨max C 0, min e 1, lt_min h one_pos, fun x hx ε hε hεe => ?_⟩
  have h1 : ε ≤ 1 := hεe.trans (min_le_right _ _)
  calc ‖f x ε‖ ≤ C * ε ^ k := hf x hx ε hε (hεe.trans (min_le_left _ _))
    _ ≤ max C 0 * ε ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * ε ^ l := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le h1 hkl) (le_max_right _ _)

lemma SmallU.congr {k : ℕ} {f g : ι → ℝ → 𝔅} (hf : SmallU S k f) (h : ∀ x ε, f x ε = g x ε) : SmallU S k g := by
  obtain ⟨C, e, he, hf⟩ := hf
  exact ⟨C, e, he, fun x hx ε hε hεe => h x ε ▸ hf x hx ε hε hεe⟩

/-- `ε^k • c x` is of order `k` uniformly, when `c` is bounded on `S`. -/
lemma smallU_pow_smul [NormedAlgebra ℝ 𝔅] (k : ℕ) {c : ι → 𝔅} {B : ℝ} (hB : ∀ x ∈ S, ‖c x‖ ≤ B) :
    SmallU S k (fun x ε => ε ^ k • c x) :=
  ⟨B, 1, one_pos, fun x hx ε hε _ => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hB x hx) (by positivity)⟩

lemma smallU_zero (k : ℕ) : SmallU S k (fun _ _ => (0 : 𝔅)) :=
  ⟨0, 1, one_pos, fun _ _ ε _ _ => by simp⟩

end Lightlike.Gauge

namespace Lightlike.Gauge

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄] [CompleteSpace 𝔄]

/-- **A leg's first Dyson term in `ε`, uniformly on a compact set of base points.** -/
lemma leg_dyson1_unif {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) {S : Set E} (hS : IsCompact S) (yv zv : E) :
    SmallU S 3 (fun x ε => dyson1 A (x + ε • yv) (ε • zv) -
      (ε • A x zv + ε ^ 2 • (fderiv ℝ A x yv zv + (1 / 2 : ℝ) • fderiv ℝ A x zv zv))) := by
  obtain ⟨K, δ, hK, hδ, h⟩ := dyson1_expansion_unif hA hS
  refine ⟨K * (‖yv‖ + ‖zv‖) ^ 2 * ‖zv‖, δ / (‖yv‖ + ‖zv‖ + 1), by positivity, fun x hx ε hε hεe => ?_⟩
  have hyx : (x + ε • yv) - x = ε • yv := by abel
  have hb := h x hx (x + ε • yv) (ε • zv) (by rw [hyx]; exact scaled_le hδ yv zv hε hεe)
  rw [hyx] at hb
  have e : A x (ε • zv) + fderiv ℝ A x (ε • yv) (ε • zv) + (1 / 2 : ℝ) • fderiv ℝ A x (ε • zv) (ε • zv) =
      ε • A x zv + ε ^ 2 • (fderiv ℝ A x yv zv + (1 / 2 : ℝ) • fderiv ℝ A x zv zv) := by
    simp only [map_smul, ContinuousLinearMap.smul_apply]
    module
  rw [e] at hb
  refine hb.trans (le_of_eq ?_)
  simp only [norm_smul, Real.norm_of_nonneg hε.le]
  ring

/-- **A leg's second Dyson term in `ε`, uniformly on a compact set of base points.** -/
lemma leg_dyson2_unif {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) {S : Set E} (hS : IsCompact S) (yv zv : E) :
    SmallU S 3 (fun x ε => dyson2 A (x + ε • yv) (ε • zv) - ε ^ 2 • ((1 / 2 : ℝ) • (A x zv * A x zv))) := by
  obtain ⟨C, δ, hC, hδ, h⟩ := dyson2_expansion_unif hA hS
  refine ⟨C * (‖yv‖ + ‖zv‖) ^ 3, δ / (‖yv‖ + ‖zv‖ + 1), by positivity, fun x hx ε hε hεe => ?_⟩
  have hyx : (x + ε • yv) - x = ε • yv := by abel
  have hb := h x hx (x + ε • yv) (ε • zv) (by rw [hyx]; exact scaled_le hδ yv zv hε hεe)
  rw [hyx] at hb
  have e : (1 / 2 : ℝ) • (A x (ε • zv) * A x (ε • zv)) = ε ^ 2 • ((1 / 2 : ℝ) • (A x zv * A x zv)) := by
    simp only [map_smul, smul_mul_smul_comm]
    module
  rw [e] at hb
  refine hb.trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hε.le]
  ring

lemma legP_expansion_unif {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) {S : Set E} (hS : IsCompact S) (yv zv : E) :
    SmallU S 3 (fun x ε => legP A x yv zv ε - (-(ε • A x zv) + ε ^ 2 • legG A x yv zv)) := by
  refine ((leg_dyson1_unif hA hS yv zv).neg.add (leg_dyson2_unif hA hS yv zv)).congr fun x ε => ?_
  unfold legP legG
  simp only [smul_sub, smul_add]
  abel

lemma continuous_legG {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) (yv zv : E) :
    Continuous fun x => legG A x yv zv := by
  have hc : Continuous A := hA.continuous
  have hd : Continuous (fderiv ℝ A) := hA.continuous_fderiv (by norm_num)
  unfold legG
  have h1 : Continuous fun x => A x zv := hc.clm_apply continuous_const
  have h2 : Continuous fun x => fderiv ℝ A x yv zv := (hd.clm_apply continuous_const).clm_apply continuous_const
  have h3 : Continuous fun x => fderiv ℝ A x zv zv := (hd.clm_apply continuous_const).clm_apply continuous_const
  exact ((h1.mul h1).const_smul _).sub (h2.add (h3.const_smul _))

lemma legP_add_c_unif {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) {S : Set E} (hS : IsCompact S) (yv zv : E) :
    SmallU S 2 (fun x ε => legP A x yv zv ε + ε • A x zv) := by
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (continuous_legG hA yv zv).continuousOn
  refine (((legP_expansion_unif hA hS yv zv).mono (by norm_num)).add (smallU_pow_smul 2 hB)).congr fun x ε => ?_
  abel

lemma smallU_smul_one {S : Set E} {c : E → 𝔄} {B : ℝ} (hB : ∀ x ∈ S, ‖c x‖ ≤ B) :
    SmallU S 1 (fun x (ε : ℝ) => ε • c x) :=
  (smallU_pow_smul 1 hB).congr fun x ε => by rw [pow_one]

lemma legP_small_unif {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) {S : Set E} (hS : IsCompact S) (yv zv : E) :
    SmallU S 1 (fun x => legP A x yv zv) := by
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn
    (hA.continuous.clm_apply (continuous_const (y := zv))).continuousOn
  exact (((legP_add_c_unif hA hS yv zv).mono (by norm_num)).sub (smallU_smul_one hB)).congr fun x ε => by abel

end Lightlike.Gauge

namespace Lightlike.Gauge

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄] [CompleteSpace 𝔄]

/-- **The product of the four leg factors to second order, uniformly on a compact set of base points.** -/
theorem prod_legP_unif {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) {S : Set E} (hS : IsCompact S) (ξ η : E) :
    SmallU S 3 (fun x ε => (1 + legP A x η (-η) ε) * (1 + legP A x (ξ + η) (-ξ) ε) * (1 + legP A x ξ η ε) *
      (1 + legP A x 0 ξ ε) - (1 + ε ^ 2 • curvature A x η ξ)) := by
  have bnd : ∀ v : E, ∃ B, ∀ x ∈ S, ‖A x v‖ ≤ B := fun v =>
    hS.exists_bound_of_continuousOn (hA.continuous.clm_apply (continuous_const (y := v))).continuousOn
  obtain ⟨Bξ, hBξ⟩ := bnd ξ; obtain ⟨Bη, hBη⟩ := bnd η
  obtain ⟨Bξ', hBξ'⟩ := bnd (-ξ)
  have q₁ := legP_expansion_unif hA hS 0 ξ
  have q₂ := legP_expansion_unif hA hS ξ η
  have q₃ := legP_expansion_unif hA hS (ξ + η) (-ξ)
  have q₄ := legP_expansion_unif hA hS η (-η)
  have s₁ := legP_small_unif hA hS 0 ξ
  have s₂ := legP_small_unif hA hS ξ η
  have s₃ := legP_small_unif hA hS (ξ + η) (-ξ)
  have s₄ := legP_small_unif hA hS η (-η)
  have a₁ := legP_add_c_unif hA hS 0 ξ
  have a₂ := legP_add_c_unif hA hS ξ η
  have a₃ := legP_add_c_unif hA hS (ξ + η) (-ξ)
  have a₄ := legP_add_c_unif hA hS η (-η)
  have pair : ∀ {pi pj : E → ℝ → 𝔄} {ci cj : E → 𝔄} {B : ℝ}, (∀ x ∈ S, ‖ci x‖ ≤ B) →
      SmallU S 2 (fun x ε => pi x ε + ε • ci x) → SmallU S 1 pj →
      SmallU S 2 (fun x ε => pj x ε + ε • cj x) →
      SmallU S 3 (fun x ε => pi x ε * pj x ε - (ε • ci x) * (ε • cj x)) := by
    intro pi pj ci cj B hB hai hsj haj
    refine ((hai.mul hsj).sub ((smallU_smul_one hB).mul haj)).congr fun x ε => ?_
    noncomm_ring
  have t3 : ∀ {f g h : E → ℝ → 𝔄}, SmallU S 1 f → SmallU S 1 g → SmallU S 1 h →
      SmallU S 3 (fun x ε => f x ε * g x ε * h x ε) :=
    fun hf hg hh => (hf.mul hg).mul hh
  have t4 : SmallU S 3 (fun x ε => legP A x η (-η) ε * legP A x (ξ + η) (-ξ) ε * legP A x ξ η ε *
      legP A x 0 ξ ε) := ((((s₄.mul s₃).mul s₂).mul s₁)).mono (by norm_num)
  have big := (((((q₁.add q₂).add q₃).add q₄).add
    ((((((pair hBη a₂ s₁ a₁).add (pair hBξ' a₃ s₁ a₁)).add (pair hBξ' a₃ s₂ a₂)).add
      (pair (B := Bη) (fun x hx => by rw [map_neg, norm_neg]; exact hBη x hx) a₄ s₁ a₁)).add
      (pair (B := Bη) (fun x hx => by rw [map_neg, norm_neg]; exact hBη x hx) a₄ s₂ a₂)).add
      (pair (B := Bη) (fun x hx => by rw [map_neg, norm_neg]; exact hBη x hx) a₄ s₃ a₃))).add
    (((((t3 s₃ s₂ s₁).add (t3 s₄ s₂ s₁)).add (t3 s₄ s₃ s₁)).add (t3 s₄ s₃ s₂)).add t4))
  refine big.congr fun x ε => ?_
  have hc : A x ξ + A x η + A x (-ξ) + A x (-η) = 0 := by simp only [map_neg]; abel
  rw [prod_four_expand, ← sum_legG_add_pairs A x ξ η]
  have hε : ε • A x ξ + ε • A x η + ε • A x (-ξ) + ε • A x (-η) = 0 := by
    rw [← smul_add, ← smul_add, ← smul_add, hc, smul_zero]
  simp only [smul_add, sq_smul_mul]
  have hε' : ε • A x (-η) = -(ε • A x ξ + ε • A x η + ε • A x (-ξ)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hε
  rw [hε']
  noncomm_ring

end Lightlike.Gauge

namespace Lightlike.Gauge

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄] [CompleteSpace 𝔄] [NormOneClass 𝔄]

/-- **Holonomy of a small parallelogram is the curvature to second order, uniformly on a compact set of base
points**: one pair `C, ε₀` serves every `x ∈ S` (for fixed `ξ, η`). -/
theorem squareHolonomy_eq_unif {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) {S : Set E} (hS : IsCompact S)
    (ξ η : E) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ U₁ U₂ U₃ U₄ : ℝ → 𝔄,
      IsSegmentTransport A x (ε • ξ) U₁ →
      IsSegmentTransport A (x + ε • ξ) (ε • η) U₂ →
      IsSegmentTransport A (x + ε • ξ + ε • η) (-(ε • ξ)) U₃ →
      IsSegmentTransport A (x + ε • η) (-(ε • η)) U₄ →
      ‖U₄ 1 * U₃ 1 * U₂ 1 * U₁ 1 - (1 + ε ^ 2 • curvature A x η ξ)‖ ≤ C * ε ^ 3 := by
  obtain ⟨L, δ, hL, hδ, hLip'⟩ := lipschitz_near_unif hA hS
  obtain ⟨C₀, e₀, he₀, hP'⟩ := prod_legP_unif hA hS ξ η
  obtain ⟨Bm, hBm⟩ := hS.exists_bound_of_continuousOn hA.continuous.norm.continuousOn
  set N : ℝ := 2 * (‖ξ‖ + ‖η‖) + 1 with hN
  have hN0 : 0 < N := by positivity
  set B : ℝ := (|Bm| + L * δ) * (‖ξ‖ + ‖η‖ + 1) with hBdef
  have hB0 : 0 ≤ B := by positivity
  refine ⟨216 * B ^ 3 + C₀, min (min e₀ (δ / N)) (1 / (2 * B + 1)), by positivity, ?_⟩
  intro x hx ε hε hεe U₁ U₂ U₃ U₄ h₁ h₂ h₃ h₄
  have hLip := hLip' x hx
  have hAx : ‖A x‖ ≤ |Bm| := ((Real.le_norm_self _).trans (hBm x hx)).trans (le_abs_self Bm)
  have hεe₀ : ε ≤ e₀ := hεe.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεδ : ε ≤ δ / N := hεe.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεB : ε * B ≤ 1 / 2 := by
    have h := hεe.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  -- the integrand bound along a leg
  have bound : ∀ yv zv : E, ‖yv‖ + ‖zv‖ ≤ N → ‖zv‖ ≤ ‖ξ‖ + ‖η‖ + 1 →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖A (x + ε • yv + t • (ε • zv)) (ε • zv)‖ ≤ ε * B := by
    intro yv zv hn hζ t ht
    have hz : ‖(x + ε • yv + t • (ε • zv)) - x‖ ≤ δ := by
      have e1 : (x + ε • yv + t • (ε • zv)) - x = ε • (yv + t • zv) := by
        rw [smul_add, smul_comm t ε]; abel
      rw [e1, norm_smul, Real.norm_of_nonneg hε.le]
      have : ‖yv + t • zv‖ ≤ N := by
        calc ‖yv + t • zv‖ ≤ ‖yv‖ + ‖t • zv‖ := norm_add_le _ _
          _ ≤ ‖yv‖ + ‖zv‖ := by
              rw [norm_smul, Real.norm_of_nonneg ht.1]; nlinarith [norm_nonneg zv, ht.2]
          _ ≤ N := hn
      rw [le_div_iff₀ hN0] at hεδ
      nlinarith [norm_nonneg (yv + t • zv)]
    have hA' : ‖A (x + ε • yv + t • (ε • zv))‖ ≤ |Bm| + L * δ := by
      have := hLip _ hz
      calc ‖A (x + ε • yv + t • (ε • zv))‖ = ‖(A (x + ε • yv + t • (ε • zv)) - A x) + A x‖ := by
            rw [sub_add_cancel]
        _ ≤ L * ‖(x + ε • yv + t • (ε • zv)) - x‖ + ‖A x‖ := (norm_add_le _ _).trans (add_le_add this le_rfl)
        _ ≤ L * δ + |Bm| := by gcongr
        _ = _ := by ring
    calc ‖A (x + ε • yv + t • (ε • zv)) (ε • zv)‖ ≤ ‖A (x + ε • yv + t • (ε • zv))‖ * ‖ε • zv‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (|Bm| + L * δ) * (ε * (‖ξ‖ + ‖η‖ + 1)) := by
          rw [norm_smul, Real.norm_of_nonneg hε.le]
          exact mul_le_mul hA' (mul_le_mul_of_nonneg_left hζ hε.le) (by positivity) (by positivity)
      _ = ε * B := by rw [hBdef]; ring
  -- the four legs, in the form `(x + εyv, εzv)`
  have e1 : x = x + ε • (0 : E) := by simp
  have e3 : x + ε • ξ + ε • η = x + ε • (ξ + η) := by rw [smul_add, add_assoc]
  have hn1 : ‖(0 : E)‖ + ‖ξ‖ ≤ N := by rw [norm_zero, hN]; nlinarith [norm_nonneg ξ, norm_nonneg η]
  have hn2 : ‖ξ‖ + ‖η‖ ≤ N := by rw [hN]; nlinarith [norm_nonneg ξ, norm_nonneg η]
  have hn3 : ‖ξ + η‖ + ‖-ξ‖ ≤ N := by
    rw [norm_neg, hN]; nlinarith [norm_add_le ξ η, norm_nonneg ξ, norm_nonneg η]
  have hn4 : ‖η‖ + ‖-η‖ ≤ N := by rw [norm_neg, hN]; nlinarith [norm_nonneg ξ, norm_nonneg η]
  rw [e1] at h₁
  rw [e3, ← smul_neg] at h₃
  rw [← smul_neg] at h₄
  obtain ⟨k₁, n₁⟩ := leg_transport hA hε (bound 0 ξ hn1 (by linarith [norm_nonneg η])) hεB h₁
  obtain ⟨k₂, n₂⟩ := leg_transport hA hε (bound ξ η hn2 (by linarith [norm_nonneg ξ])) hεB h₂
  obtain ⟨k₃, n₃⟩ := leg_transport hA hε (bound (ξ + η) (-ξ) hn3 (by rw [norm_neg]; linarith [norm_nonneg η]))
    hεB h₃
  obtain ⟨k₄, n₄⟩ := leg_transport hA hε (bound η (-η) hn4 (by rw [norm_neg]; linarith [norm_nonneg ξ])) hεB h₄
  -- the leg factors `1 + pᵢ` have norm `≤ 3`
  have hsmall : 2 * (ε * B) ^ 3 ≤ 1 := by
    have : (ε * B) ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ (by positivity) hεB 3
    nlinarith
  have nP : ∀ {u v : 𝔄}, ‖u‖ ≤ 2 → ‖u - v‖ ≤ 2 * (ε * B) ^ 3 → ‖v‖ ≤ 3 := fun hu huv => by
    calc ‖_‖ = ‖_ - (_ - _)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 + 1 := add_le_add hu (huv.trans hsmall)
      _ = 3 := by norm_num
  have htel := norm_prod4_sub_le (M := 3) (e := 2 * (ε * B) ^ 3) (by norm_num) (n₁.trans (by norm_num))
    (n₂.trans (by norm_num)) (n₃.trans (by norm_num)) (nP n₂ k₂) (nP n₃ k₃) (nP n₄ k₄) k₁ k₂ k₃ k₄
  have hprod := hP' x hx ε hε hεe₀
  calc ‖U₄ 1 * U₃ 1 * U₂ 1 * U₁ 1 - (1 + ε ^ 2 • curvature A x η ξ)‖
      ≤ ‖U₄ 1 * U₃ 1 * U₂ 1 * U₁ 1 - (1 + legP A x η (-η) ε) * (1 + legP A x (ξ + η) (-ξ) ε) *
          (1 + legP A x ξ η ε) * (1 + legP A x 0 ξ ε)‖ +
        ‖(1 + legP A x η (-η) ε) * (1 + legP A x (ξ + η) (-ξ) ε) * (1 + legP A x ξ η ε) *
          (1 + legP A x 0 ξ ε) - (1 + ε ^ 2 • curvature A x η ξ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4 * 3 ^ 3 * (2 * (ε * B) ^ 3) + C₀ * ε ^ 3 := add_le_add htel hprod
    _ = (216 * B ^ 3 + C₀) * ε ^ 3 := by ring

end Lightlike.Gauge
