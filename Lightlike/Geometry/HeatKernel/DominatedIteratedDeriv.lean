import Mathlib

/-!
# Iterated derivatives under a dominated integral

Let `U` be open in a normed space `E`, `(Ω, ν)` a measure space and `F : E → Ω → G` such that every `F(·, q)` is
`C^ℓ` on `U`, with all its derivatives of order `≤ ℓ` measurable in `q` and bounded on `U` by one integrable function
`g(q)`. Then `a ↦ ∫ F(a, q) dν(q)` is `C^ℓ` on `U` and its derivatives of order `≤ ℓ` are the integrals of the
derivatives (`Lightlike.contDiffOn_integral_of_dominated`, `Lightlike.iteratedFDerivWithin_integral_of_dominated`).
The proof builds the Taylor series `a ↦ ∫ D^m F(a, q) dν` and differentiates it under the integral with
`hasFDerivAt_integral_of_dominated_of_fderiv_le`. This is the differentiation step of the Levi construction for the
heat kernel (Liu Bo, *Note on Global Analysis on Manifolds*, Lemma 3.2.5, p. 115, read).
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- The Taylor series of the integral: `a ↦ ∫ D^m F(a, q) dν(q)`. -/
def integralSeries (ν : Measure Ω) (U : Set E) (F : E → Ω → G) (a : E) : FormalMultilinearSeries ℝ E G :=
  fun m => ∫ q, iteratedFDerivWithin ℝ m (fun a => F a q) U a ∂ν

/-- **The integral of a dominated `C^ℓ` family has the integrated Taylor series.** -/
theorem hasFTaylorSeriesUpToOn_integral {U : Set E} (hU : IsOpen U) {ℓ : ℕ} {F : E → Ω → G}
    (hF : ∀ q, ContDiffOn ℝ ℓ (fun a => F a q) U)
    (hmeas : ∀ m ≤ ℓ, ∀ a ∈ U, AEStronglyMeasurable (fun q => iteratedFDerivWithin ℝ m (fun a => F a q) U a) ν)
    {g : Ω → ℝ} (hg : Integrable g ν)
    (hb : ∀ m ≤ ℓ, ∀ q, ∀ a ∈ U, ‖iteratedFDerivWithin ℝ m (fun a => F a q) U a‖ ≤ g q) :
    HasFTaylorSeriesUpToOn ℓ (fun a => ∫ q, F a q ∂ν) (integralSeries ν U F) U := by
  have hUd := hU.uniqueDiffOn (𝕜 := ℝ)
  have hint : ∀ m ≤ ℓ, ∀ a ∈ U, Integrable (fun q => iteratedFDerivWithin ℝ m (fun a => F a q) U a) ν :=
    fun m hm a ha => hg.mono' (hmeas m hm a ha) (Eventually.of_forall fun q => hb m hm q a ha)
  refine ⟨fun a ha => ?_, fun m hm a ha => ?_, fun m hm => ?_⟩
  · -- the zeroth term
    simp only [integralSeries]
    have := (continuousMultilinearCurryFin0 ℝ E G).toLinearIsometry.integral_comp_comm (μ := ν)
      (fun q => iteratedFDerivWithin ℝ 0 (fun a => F a q) U a)
    rw [show (∫ q, iteratedFDerivWithin ℝ 0 (fun a => F a q) U a ∂ν).curry0 =
      (continuousMultilinearCurryFin0 ℝ E G).toLinearIsometry (∫ q, iteratedFDerivWithin ℝ 0 (fun a => F a q) U a ∂ν)
        from rfl, ← this]
    congr 1
  · -- the derivative of the `m`-th term
    have hm' : m < ℓ := by exact_mod_cast hm
    set Fm : E → Ω → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) G :=
      fun a q => iteratedFDerivWithin ℝ m (fun a => F a q) U a with hFm
    set F' : E → Ω → E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) G :=
      fun a q => (iteratedFDerivWithin ℝ (m + 1) (fun a => F a q) U a).curryLeft with hF'
    have hd : ∀ q, ∀ x ∈ U, HasFDerivAt (Fm · q) (F' x q) x := by
      intro q x hx
      have h1 := ((hF q).differentiableOn_iteratedFDerivWithin (by exact_mod_cast hm') hUd x hx).differentiableAt
        (hU.mem_nhds hx)
      have h2 : fderiv ℝ (Fm · q) x = F' x q := by
        rw [← fderivWithin_of_isOpen hU hx, fderivWithin_iteratedFDerivWithin]
        rfl
      rw [← h2]; exact h1.hasFDerivAt
    have hF'meas : AEStronglyMeasurable (F' a) ν :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) G).continuous.comp_aestronglyMeasurable
        (hmeas (m + 1) (by omega) a ha)
    have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := ν) (F := Fm) (F' := F') (bound := g)
      (hU.mem_nhds ha) (Filter.eventually_of_mem (hU.mem_nhds ha) fun x hx => hmeas m hm'.le x hx)
      (hint m hm'.le a ha) hF'meas
      (Eventually.of_forall fun q x hx => by
        rw [hF', ContinuousMultilinearMap.curryLeft_norm]; exact hb (m + 1) (by omega) q x hx)
      hg (Eventually.of_forall fun q x hx => hd q x hx)
    have heq : ∫ q, F' a q ∂ν = (integralSeries ν U F a (m + 1)).curryLeft := by
      let L : (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) G) ≃L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) G :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) G).symm.toContinuousLinearEquiv
      have h3 := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := ν) L (fun q => F' a q)
      have h4 : (fun q => L (F' a q)) = fun q => iteratedFDerivWithin ℝ (m + 1) (fun a => F a q) U a :=
        funext fun q => ContinuousLinearEquiv.symm_apply_apply
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) G).toContinuousLinearEquiv _
      rw [h4] at h3
      simp only [integralSeries]
      rw [h3]
      exact (ContinuousLinearEquiv.apply_symm_apply
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) G).toContinuousLinearEquiv _).symm
    rw [heq] at h
    exact h.hasFDerivWithinAt
  · -- continuity of the `m`-th term
    have hm' : m ≤ ℓ := by exact_mod_cast hm
    exact continuousOn_of_dominated (bound := g) (fun a ha => hmeas m hm' a ha)
      (fun a ha => Eventually.of_forall fun q => hb m hm' q a ha) hg
      (Eventually.of_forall fun q => (hF q).continuousOn_iteratedFDerivWithin (by exact_mod_cast hm') hUd)

/-- **A dominated integral of `C^ℓ` functions is `C^ℓ`.** -/
theorem contDiffOn_integral_of_dominated {U : Set E} (hU : IsOpen U) {ℓ : ℕ} {F : E → Ω → G}
    (hF : ∀ q, ContDiffOn ℝ ℓ (fun a => F a q) U)
    (hmeas : ∀ m ≤ ℓ, ∀ a ∈ U, AEStronglyMeasurable (fun q => iteratedFDerivWithin ℝ m (fun a => F a q) U a) ν)
    {g : Ω → ℝ} (hg : Integrable g ν)
    (hb : ∀ m ≤ ℓ, ∀ q, ∀ a ∈ U, ‖iteratedFDerivWithin ℝ m (fun a => F a q) U a‖ ≤ g q) :
    ContDiffOn ℝ ℓ (fun a => ∫ q, F a q ∂ν) U :=
  (hasFTaylorSeriesUpToOn_integral hU hF hmeas hg hb).contDiffOn

/-- **The derivatives of a dominated integral are the integrals of the derivatives.** -/
theorem iteratedFDerivWithin_integral_of_dominated {U : Set E} (hU : IsOpen U) {ℓ : ℕ} {F : E → Ω → G}
    (hF : ∀ q, ContDiffOn ℝ ℓ (fun a => F a q) U)
    (hmeas : ∀ m ≤ ℓ, ∀ a ∈ U, AEStronglyMeasurable (fun q => iteratedFDerivWithin ℝ m (fun a => F a q) U a) ν)
    {g : Ω → ℝ} (hg : Integrable g ν)
    (hb : ∀ m ≤ ℓ, ∀ q, ∀ a ∈ U, ‖iteratedFDerivWithin ℝ m (fun a => F a q) U a‖ ≤ g q) {m : ℕ} (hm : m ≤ ℓ)
    {a : E} (ha : a ∈ U) :
    iteratedFDerivWithin ℝ m (fun a => ∫ q, F a q ∂ν) U a =
      ∫ q, iteratedFDerivWithin ℝ m (fun a => F a q) U a ∂ν :=
  ((hasFTaylorSeriesUpToOn_integral hU hF hmeas hg hb).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (by exact_mod_cast hm) hU.uniqueDiffOn ha).symm

/-- **The derivative bound of a dominated integral**: `‖D^m ∫ F‖ ≤ ∫ g`. -/
theorem norm_iteratedFDerivWithin_integral_le {U : Set E} (hU : IsOpen U) {ℓ : ℕ} {F : E → Ω → G}
    (hF : ∀ q, ContDiffOn ℝ ℓ (fun a => F a q) U)
    (hmeas : ∀ m ≤ ℓ, ∀ a ∈ U, AEStronglyMeasurable (fun q => iteratedFDerivWithin ℝ m (fun a => F a q) U a) ν)
    {g : Ω → ℝ} (hg : Integrable g ν)
    (hb : ∀ m ≤ ℓ, ∀ q, ∀ a ∈ U, ‖iteratedFDerivWithin ℝ m (fun a => F a q) U a‖ ≤ g q) {m : ℕ} (hm : m ≤ ℓ)
    {a : E} (ha : a ∈ U) :
    ‖iteratedFDerivWithin ℝ m (fun a => ∫ q, F a q ∂ν) U a‖ ≤ ∫ q, g q ∂ν := by
  rw [iteratedFDerivWithin_integral_of_dominated hU hF hmeas hg hb hm ha]
  exact norm_integral_le_of_norm_le hg (Eventually.of_forall fun q => hb m hm q a ha)

end Lightlike
