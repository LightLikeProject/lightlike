import Mathlib
import Lightlike.Geometry.HeatKernel.WorldFunctionPair
import Lightlike.Geodesic.Tests

/-!
# Tests: the first two jets of the world function at the diagonal

`Lightlike.IsCoordMetric.worldFunction_jet_two` for the flat metric on `ℝ²` and `V(y) = y - p`, so
`s(y) = |y - p|²`: the gradient vanishes at `p` and the Hessian is `2 δ_{ij}`.
-/

open Set
noncomputable section
namespace Lightlike.WorldFunctionPairTests

example (p : Fin 2 → ℝ) :
    (∀ i, pd i (fun y => Geodesic.pairing (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) p (y - p) (y - p)) p = 0) ∧
    ∀ i j, pd i (pd j (fun y => Geodesic.pairing (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) p (y - p) (y - p))) p =
      2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j :=
  (Geodesic.Tests.isCoordMetric_flat 2).worldFunction_jet_two (V := fun y => y - p) isOpen_univ (mem_univ p)
    (mem_univ p)
    (by fun_prop) (sub_self p) ((hasFDerivAt_id p).sub_const p) (fun _ _ => rfl)

end Lightlike.WorldFunctionPairTests
