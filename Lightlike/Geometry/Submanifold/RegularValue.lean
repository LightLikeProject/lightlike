import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Regular values: the submersion normal form

The local step of the regular value theorem, for maps between finite-dimensional real normed spaces.
If `g : E → W` is smooth on an open set `U` and its derivative at `a ∈ U` is surjective, choose a
continuous projection `P` of `E` onto `K = ker (g' a)`. Then `x ↦ (g x, P (x - a))` restricts to a
smooth chart near `a` with smooth inverse, in which `g` is the first coordinate. Each level set of `g`
near `a` is then a slice `{w} × K` of the chart.
-/

open scoped ContDiff
open Set

namespace Lightlike.Geometry.Submanifold

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Submersion normal form.** A map smooth on an open set with surjective derivative at `a` is the
first coordinate of a smooth chart near `a` with smooth inverse, whose second coordinate is a
continuous projection onto the kernel of the derivative at `a`. -/
theorem exists_submersionChart {g : E → W} {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    {a : E} (ha : a ∈ U) (hsurj : Function.Surjective (fderiv ℝ g a)) :
    ∃ (P : E →L[ℝ] (fderiv ℝ g a).ker)
      (φ : OpenPartialHomeomorph E (W × (fderiv ℝ g a).ker)),
      (∀ k : (fderiv ℝ g a).ker, P (k : E) = k) ∧
      a ∈ φ.source ∧ φ.source ⊆ U ∧ (∀ x ∈ φ.source, φ x = (g x, P (x - a))) ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set g' := fderiv ℝ g a with hg'
  set K := g'.ker
  obtain ⟨P, hP⟩ := g'.ker_closedComplemented_of_finiteDimensional_range
  let Φ : E → W × K := fun x => (g x, P x - P a)
  have hΦc : ContDiffOn ℝ ∞ Φ U := hg.prodMk (P.contDiff.sub contDiff_const).contDiffOn
  have hΦd : ∀ x ∈ U, HasFDerivAt Φ ((fderiv ℝ g x).prod P) x := fun x hx =>
    (((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).prodMk
      (P.hasFDerivAt.sub_const (P a))
  -- the derivative at `a` is invertible
  set L : E →L[ℝ] W × K := g'.prod P with hL
  have hinj : Function.Injective L := by
    intro v w hvw
    rw [← sub_eq_zero]
    have h0 : L (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    simp only [hL, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at h0
    have hk : v - w ∈ K := h0.1
    have := hP ⟨v - w, hk⟩
    rw [h0.2] at this
    exact congrArg Subtype.val this.symm
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (W × K) := by
    rw [Module.finrank_prod]
    have hr := LinearMap.finrank_range_add_finrank_ker (g' : E →ₗ[ℝ] W)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hr
    exact hr.symm
  let Le : E ≃L[ℝ] W × K :=
    (LinearMap.linearEquivOfInjective (L : E →ₗ[ℝ] W × K) hinj hdim).toContinuousLinearEquiv
  have hLe : (Le : E →L[ℝ] W × K) = L := by ext1 v; rfl
  have hΦa : HasFDerivAt Φ (Le : E →L[ℝ] W × K) a := by rw [hLe]; exact hΦd a ha
  set φ₀ := (hΦc.contDiffAt (hU.mem_nhds ha)).toOpenPartialHomeomorph Φ hΦa (by simp)
  -- restrict to the open set where the derivative stays invertible
  set S := U ∩ fderiv ℝ Φ ⁻¹' range ((↑) : (E ≃L[ℝ] W × K) → E →L[ℝ] W × K)
  have hS : IsOpen S :=
    (hΦc.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  refine ⟨P, φ₀.restrOpen S hS, fun k => hP k, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    refine ⟨(hΦc.contDiffAt (hU.mem_nhds ha)).mem_toOpenPartialHomeomorph_source hΦa (by simp), ha, ?_⟩
    exact ⟨Le, by rw [(hΦd a ha).fderiv, hLe]⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact fun x hx => hx.2.1
  · intro x _
    simp [φ₀, Φ, map_sub]
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact hΦc.mono fun x hx => hx.2.1
  · intro b hb
    have hs := (φ₀.restrOpen S hS).map_target hb
    rw [OpenPartialHomeomorph.restrOpen_source] at hs
    obtain ⟨e, he⟩ := hs.2.2
    have hx : (φ₀.restrOpen S hS).symm b ∈ U := hs.2.1
    refine ((φ₀.restrOpen S hS).contDiffAt_symm hb (f₀' := e) ?_ ?_).contDiffWithinAt
    · rw [he]
      exact ((hΦc.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    · exact hΦc.contDiffAt (hU.mem_nhds hx)

end Lightlike.Geometry.Submanifold
