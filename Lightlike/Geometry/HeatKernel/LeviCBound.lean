import Mathlib
import Lightlike.Geometry.HeatKernel.LeviRegularity

/-!
# The Volterra series as a `C^ℓ` function on the manifold

A function on `M` which is `C^ℓ` on every open atlas chart ball of radius `ρ_i`, with chart derivatives of order
`≤ ℓ` bounded by `C` there, is `C^ℓ` on `M` and has the `C^ℓ` bound `C` on the closed chart balls
(`Lightlike.ParametrixAtlas.contMDiff_isCBound_of_ball`). For `N ≥ n/2 + ℓ` the Volterra series `x ↦ Φ(t, x, y)` of
the heat error is therefore `C^ℓ` on `M` with a `C^ℓ` bound uniform in `t ∈ (0, 1]` and `y`
(`Lightlike.ParametrixAtlas.levi_series_isCBound`): the input of the operator bound
`Lightlike.ParametrixAtlas.kernelOp_isCBound` in Duhamel's formula.
-/

open Set Filter Metric MeasureTheory Manifold
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)

omit [T2Space M] in
/-- **From bounds on the open chart balls to a `C^ℓ` function with a `C^ℓ` bound.** -/
theorem contMDiff_isCBound_of_ball {ℓ : ℕ} {f : M → ℝ} {C : ℝ}
    (hs : ∀ i : A.ι, ContDiffOn ℝ ℓ (f ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm)
      (ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i)))
    (hb : ∀ i : A.ι, ∀ m ≤ ℓ, ∀ a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
      ‖iteratedFDeriv ℝ m (f ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).symm) a‖ ≤ C) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ f ∧ A.IsCBound ℓ f C := by
  have hsm : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ f := by
    intro x
    obtain ⟨i, hxi, hxb⟩ := A.exists_mem_ball x
    have hxs : x ∈ (chartAt (Fin n → ℝ) (A.z i)).source := by rwa [← extChartAt_source 𝓘(ℝ, Fin n → ℝ)]
    have : IsManifold 𝓘(ℝ, Fin n → ℝ) ℓ M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
    rw [contMDiffAt_iff_source_of_mem_source hxs]
    exact contMDiffWithinAt_iff_contDiffWithinAt.2
      (((hs i).contDiffAt (isOpen_ball.mem_nhds hxb)).contDiffWithinAt)
  refine ⟨hsm, fun i m hm p hp => ?_⟩
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  have hBt : closedBall (κ (A.z i)) (A.ρ i) ⊆ κ.target := fun p hp => A.mem_target_of_lt i (by
    rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_lt_r i])
  have hcd := contDiffOn_comp_chart_symm (k := (ℓ : ℕ∞)) hsm (A.z i)
  have hc : ContinuousOn (fun q => ‖iteratedFDeriv ℝ m (f ∘ κ.symm) q‖) κ.target :=
    ((hcd.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) (isOpen_extChartAt_target _).uniqueDiffOn).congr
      fun q hq => (iteratedFDerivWithin_of_isOpen m (isOpen_extChartAt_target _) hq).symm).norm
  have hcl : closure (ball (κ (A.z i)) (A.ρ i)) = closedBall (κ (A.z i)) (A.ρ i) :=
    closure_ball _ (A.ρ_pos i).ne'
  have := le_on_closure (s := ball (κ (A.z i)) (A.ρ i)) (f := fun q => ‖iteratedFDeriv ℝ m (f ∘ κ.symm) q‖)
    (g := fun _ => C) (fun q hq => hb i m hm q hq) (hcl ▸ hc.mono hBt) continuousOn_const (hcl ▸ hp)
  exact this

variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]

/-- **The Volterra series is `C^ℓ` on `M` with a uniform `C^ℓ` bound**, for `N ≥ n/2 + ℓ`. -/
theorem levi_series_isCBound [CompactSpace M] (ℓ : ℕ) (hN : (n : ℝ) / 2 + ℓ ≤ N) :
    ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y : M,
      ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ
        (fun x => levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr t x y) ∧
      A.IsCBound ℓ (fun x => levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr t x y) C := by
  obtain ⟨C, hC⟩ := A.levi_series_regular ℓ hN
  exact ⟨C, fun t ht y => A.contMDiff_isCBound_of_ball (fun i => (hC t ht y i).1) fun i => (hC t ht y i).2⟩

end ParametrixAtlas

end Lightlike
