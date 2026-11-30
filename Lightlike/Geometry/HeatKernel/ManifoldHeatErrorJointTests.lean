import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldHeatErrorJoint
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: joint smoothness of the heat error on the flat torus

Non-vacuity of `Lightlike.ParametrixAtlas.contDiffOn_heatErr_chart` and `contMDiff_heatErr_fst` on the flat torus
`(ℝ/ℤ)²` at every order `N`.
-/

open Set Manifold
open scoped ContDiff
noncomputable section
namespace Lightlike.ManifoldHeatErrorJointTests

open Lightlike.FlatTorus

example (N : ℕ) : ∃ A : ParametrixAtlas (flatRiemannian 2) N, ∀ i i' : A.ι,
    ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      A.heatErr q.1 ((extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i)).symm q.2.1)
        ((extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i')).symm q.2.2))
      (Ioi 0 ×ˢ ((extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i)).target ×ˢ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) (A.z i')).target)) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) N
  exact ⟨A, A.contDiffOn_heatErr_chart⟩

example (N : ℕ) (y : FlatTorus 2) : ∃ A : ParametrixAtlas (flatRiemannian 2) N,
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) ∞ (fun x => A.heatErr 1 x y) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) N
  exact ⟨A, A.contMDiff_heatErr_fst one_pos y⟩

end Lightlike.ManifoldHeatErrorJointTests
