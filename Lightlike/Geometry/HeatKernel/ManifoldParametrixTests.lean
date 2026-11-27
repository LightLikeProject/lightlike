import Mathlib
import Lightlike.Geometry.HeatKernel.ManifoldParametrix
import Lightlike.Geometry.FlatTorusRiemannian

/-!
# Tests: the parametrix on a compact Riemannian manifold

Non-vacuity of `Lightlike.ParametrixAtlas.contMDiffOn_kernel` on the flat torus `(ℝ/ℤ)²`, at every order: the
parametrix glued from an atlas exists and is jointly smooth on `(0, ∞) × T² × T²`.
-/

open Set Manifold
open scoped ContDiff
noncomputable section
namespace Lightlike.ManifoldParametrixTests

open Lightlike.FlatTorus

example (N : ℕ) : ∃ A : ParametrixAtlas (flatRiemannian 2) N,
    ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, Fin 2 → ℝ))) 𝓘(ℝ) ∞
      (fun P : ℝ × FlatTorus 2 × FlatTorus 2 => A.kernel P.1 P.2.1 P.2.2) (Ioi 0 ×ˢ univ) := by
  obtain ⟨A⟩ := exists_parametrixAtlas (flatRiemannian 2) N
  exact ⟨A, A.contMDiffOn_kernel⟩

end Lightlike.ManifoldParametrixTests
