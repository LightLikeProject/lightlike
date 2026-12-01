import Mathlib
import Lightlike.Geometry.HeatKernel.LaplacianSecondJetDiag
import Lightlike.Geometry.HeatKernel.WorldFunctionPair
import Lightlike.Geometry.HeatKernel.GaussianAnsatzTests

/-!
# Tests: the second jet of `Δs` at the diagonal

`Lightlike.sum_laplacian_pd_pd_eq_scalarCurvature` on the flat line `g = 1` with the world function `s(y) = y²` at
`p = 0`. The eikonal equation is `Lightlike.GaussianAnsatzTests.eikonal_σLine`, and `∂s(0) = 0`, `∂²s(0) = 2` come from
`Lightlike.IsCoordMetric.worldFunction_jet_two` with `V = id`.
-/

open Set
noncomputable section
namespace Lightlike.LaplacianSecondJetDiagTests

open Lightlike.GaussianAnsatzTests Lightlike.LaplaceBeltramiTests

example : ∑ a, ∑ b, (gLine 0)⁻¹ a b * pd a (pd b (coordLaplacian gLine σLine)) 0 = 4 / 3 * scalarCurvature gLine 0 := by
  obtain ⟨h1, h2⟩ := isCoordMetric_gLine.worldFunction_jet_two (V := id) (s := σLine) isOpen_univ (mem_univ 0)
    (mem_univ 0) contDiffOn_id rfl (hasFDerivAt_id 0) (fun y _ => by
      simp [Geodesic.pairing, σLine, gLine])
  exact sum_laplacian_pd_pd_eq_scalarCurvature isCoordMetric_gLine isOpen_univ (subset_univ _)
    ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).mul (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)).contDiffOn
    (fun z _ => congrFun eikonal_σLine z) (mem_univ 0) h1 h2

end Lightlike.LaplacianSecondJetDiagTests
