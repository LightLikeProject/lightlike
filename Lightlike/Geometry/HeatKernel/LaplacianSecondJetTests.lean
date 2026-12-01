import Mathlib
import Lightlike.Geometry.HeatKernel.LaplacianSecondJet

/-!
# Tests: the contracted second jet of `Δs` in the jet invariants

`Lightlike.sum_xjetY` on the one-dimensional jet `H = 1`, `D = 1`, `E = 1`, `T = 3`, with `S4 = 7/2` chosen so that the
fourth-jet hypothesis `T4 = 4 A₁ - ½ Q` holds. The conclusion evaluates to `0 = R`, as it must on a line.
-/

open Finset
namespace Lightlike.LaplacianSecondJetTests

example : ∑ a : Fin 1, ∑ b : Fin 1, (fun _ _ => (1 : ℝ)) a b *
    xjetY (fun _ _ => 1) (fun _ _ _ => 1) (fun _ _ _ _ => 1) (fun _ _ _ => 3) (fun _ _ _ _ => 7 / 2) a b = 0 := by
  rw [sum_xjetY _ _ _ _ _ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => by norm_num) (by simp [jetA1, jetA2, jetQ1, jetQ2, jetQ3, jetQ4, jetQ5]; norm_num)]
  simp [jetA1, jetA2, jetQ1, jetQ2, jetQ3, jetQ4, jetQ5]
  norm_num

end Lightlike.LaplacianSecondJetTests
