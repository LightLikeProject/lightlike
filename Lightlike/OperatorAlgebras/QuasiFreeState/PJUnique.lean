import Lightlike.OperatorAlgebras.QuasiFreeState.PauliJordan
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The absolute value `H = |iD|` of a Pauli-Jordan datum is determined by `D`

A real matrix `H` with `H.PosSemidef` and `H * H = -(D * D)` is the positive semidefinite square root of `-(D * D)`,
which is unique. Hence two `PJData D H` and `PJData D H'` have `H = H'`.
-/

open scoped Matrix MatrixOrder

universe u

namespace Lightlike.OperatorAlgebras.QuasiFreeState

open Matrix

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Uniqueness of the positive semidefinite square root of a real matrix: two positive semidefinite matrices with the
same square are equal. -/
theorem posSemidef_sq_unique {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : A * A = B * B) : A = B := by
  have hA' : 0 ≤ A := hA.nonneg
  have hB' : 0 ≤ B := hB.nonneg
  exact (CFC.mul_self_eq_mul_self_iff A B hA' hB').1 h

variable {D H H' : Matrix ι ι ℝ}

namespace PJData

/-- The positive semidefinite square root of `-(D * D)` in the matrix order: if `H` is positive semidefinite with
`H * H = -(D * D)`, then `H` is the continuous-functional-calculus square root of `-(D * D)`. -/
theorem eq_sqrt (h : PJData D H) : H = CFC.sqrt (-(D * D)) :=
  (CFC.sqrt_unique h.sq h.psd.nonneg).symm

/-- A Pauli-Jordan datum `H` is determined by `D`: two positive semidefinite matrices `H`, `H'` with
`H * H = -(D * D) = H' * H'` are equal. -/
theorem unique (h : PJData D H) (h' : PJData D H') : H = H' :=
  posSemidef_sq_unique h.psd h'.psd (h.sq.trans h'.sq.symm)

end PJData

end Lightlike.OperatorAlgebras.QuasiFreeState
