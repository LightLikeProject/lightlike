import Mathlib
import Lightlike.Geometry.Riemannian.HeatTrace
import Lightlike.Geometry.Riemannian.HeatTraceDimZero

/-!
# The heat trace expansion of every compact Riemannian manifold

`heatTrace_hasHeatExpansion_general`: for a compact, Hausdorff, second-countable smooth manifold `M` without boundary,
modelled on `ℝⁿ` (any `n`, `M` possibly empty), and a smooth Riemannian metric `g`, `L²(M, vol_g)` has an orthonormal
basis of Laplace–Beltrami eigenfunctions `(b_k)_{k ∈ ι}`, `ι` countable, with smooth representatives `φ_k`
(`Δ_g φ_k = λ_k φ_k`). The heat trace `Θ(t) = ∑_k e^{-tλ_k}` converges for `t > 0`, and
`Θ(t) = ∑_{k<K} a_k t^{k - n/2} + O(t^{K - n/2})` as `t → 0⁺` for every `K`, with `a₀ = (4π)^{-n/2} vol_g(M)` and
`a₁ = (4π)^{-n/2} ∫_M R/6 dvol_g`.

* For `M` non-empty and `n > 0` this is `heatTrace_hasHeatExpansion` (there `ι = ℕ`, and the eigenvalues form a
  sequence `0 = λ₀ ≤ λ₁ ≤ … → ∞`, which needs both hypotheses).
* For `M = ∅`: `L²(M) = 0`, the basis is empty, `Θ = 0`, and every `a_k = 0` (`vol_g(M) = 0`).
* For `n = 0`: `M` is finite, `vol_g` is the counting measure and `Δ_g = 0`, so the points give the eigenbasis with
  `λ = 0`, `Θ(t) = #M` exactly, `a₀ = #M`, and `a_k = 0` for `k ≥ 1` (in particular `a₁ = 0`: `R = 0`).
-/

open Set Filter MeasureTheory Manifold Topology Asymptotics
open scoped ContDiff

noncomputable section

namespace Lightlike.Riemannian

open Geometry.HeatTraceExpansion

/-- The `L²` space of a measure on an empty space is trivial. -/
lemma subsingleton_Lp_of_isEmpty {X : Type} [MeasurableSpace X] [IsEmpty X] (μ : Measure X) :
    Subsingleton (Lp ℂ 2 μ) :=
  ⟨fun _ _ => Lp.ext (Filter.Eventually.of_forall (f := ae μ) fun x => isEmptyElim x)⟩

/-- An empty family is a Hilbert basis of the `L²` space of an empty space. -/
lemma exists_hilbertBasis_empty {X : Type} [MeasurableSpace X] [IsEmpty X] (μ : Measure X) :
    Nonempty (HilbertBasis Empty ℂ (Lp ℂ 2 μ)) := by
  have := subsingleton_Lp_of_isEmpty μ
  have hv : Orthonormal ℂ (fun i : Empty => (i.elim : Lp ℂ 2 μ)) := by
    rw [orthonormal_iff_ite]; intro i; exact i.elim
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hv (Submodule.eq_bot_of_subsingleton)⟩

/-- **The heat trace expansion of a compact Riemannian manifold, for every dimension and every such manifold**: an
orthonormal eigenbasis of the Laplace–Beltrami operator on `L²(M, vol_g)` indexed by a countable type, the
convergence of the heat trace, and its small-time expansion with `a₀ = (4π)^{-n/2} vol_g(M)` and
`a₁ = (4π)^{-n/2} ∫_M R/6`. -/
theorem heatTrace_hasHeatExpansion_general {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M]
    (hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)) :
    ∃ (ι : Type) (_ : Countable ι) (ev : ι → ℝ)
      (b : HilbertBasis ι ℂ (Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure)) (φ : ι → C(M, ℂ)),
      (∀ k, (b k : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] φ k ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (fun x => (φ k x).re) ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (fun x => (φ k x).im) ∧
        ∀ x, (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => (φ k x).re) x = ev k * (φ k x).re ∧
          (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => (φ k x).im) x = ev k * (φ k x).im) ∧
      (∀ t > 0, Summable fun k => Real.exp (-t * ev k)) ∧
      ∃ a : ℕ → ℝ,
        a 0 = (4 * Real.pi) ^ (-(n : ℝ) / 2) * (NondegMetric.ofRiemannian hR).volumeMeasure.real univ ∧
        a 1 = (4 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, (leviCivita (NondegMetric.ofRiemannian hR)).scalarCurvatureAt
          (NondegMetric.ofRiemannian hR) x / 6 ∂(NondegMetric.ofRiemannian hR).volumeMeasure ∧
        ∀ K, HasHeatExpansion (heatTrace ev fun _ => 1) n a K := by
  have : IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M := IsManifold.of_le (n := ∞) (by norm_num)
  rcases isEmpty_or_nonempty M with hM | hM
  · -- the empty manifold
    obtain ⟨b⟩ := exists_hilbertBasis_empty (NondegMetric.ofRiemannian hR).volumeMeasure
    have hμ : (NondegMetric.ofRiemannian hR).volumeMeasure = 0 := Measure.eq_zero_of_isEmpty _
    refine ⟨Empty, inferInstance, Empty.elim, b, Empty.elim, fun k => k.elim, fun _ _ => summable_empty, 0,
      ?_, ?_, fun K => ?_⟩
    · simp [hμ]
    · simp [hμ]
    · unfold HasHeatExpansion heatTrace
      simp only [tsum_empty, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
      exact isBigO_zero _ _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- dimension zero
    classical
    have := finite_dimZero (M := M)
    have hcount := volumeMeasure_eq_count (NondegMetric.ofRiemannian hR)
    have h1 : ∀ x, (NondegMetric.ofRiemannian hR).volumeMeasure {x} = 1 := fun x => by
      rw [hcount, Measure.count_singleton]
    obtain ⟨b, hb⟩ := exists_hilbertBasis_points (NondegMetric.ofRiemannian hR).volumeMeasure h1
    let φ : M → C(M, ℂ) := fun x => ⟨fun y => if y = x then 1 else 0, continuous_of_discreteTopology⟩
    refine ⟨M, inferInstance, fun _ => 0, b, φ, fun x => ⟨?_, contMDiff_dimZero _, contMDiff_dimZero _, fun y =>
      ⟨by simp [laplaceBeltrami_dimZero], by simp [laplaceBeltrami_dimZero]⟩⟩, fun _ _ => Summable.of_finite,
      fun k => if k = 0 then (Nat.card M : ℝ) else 0, ?_, ?_, fun K => ?_⟩
    · convert hb x using 1
    · simp [hcount, measureReal_def, Measure.count_univ]
    · simp [scalarCurvatureAt_dimZero]
    · unfold HasHeatExpansion heatTrace
      simp only [mul_zero, Real.exp_zero, Nat.cast_one, mul_one, tsum_const, nsmul_eq_mul,
        CharP.cast_eq_zero, zero_div, sub_zero]
      rcases K with _ | K
      · simp only [Finset.range_zero, Finset.sum_empty, sub_zero, CharP.cast_eq_zero, Real.rpow_zero]
        exact isBigO_const_const _ one_ne_zero _
      · simp only [Finset.sum_range_succ', Nat.succ_ne_zero, ite_false, zero_mul, Finset.sum_const_zero, ite_true, Nat.cast_zero,
          Real.rpow_zero, mul_one, zero_add, sub_self]
        exact isBigO_zero _ _
  · -- non-empty, positive dimension
    obtain ⟨ev, b, φ, -, -, -, hφ, hsum, -, a, ha0, ha1, -, hexp⟩ := heatTrace_hasHeatExpansion hn hR
    exact ⟨ℕ, inferInstance, ev, b, φ, hφ, hsum, a, ha0, ha1, hexp⟩

end Lightlike.Riemannian
