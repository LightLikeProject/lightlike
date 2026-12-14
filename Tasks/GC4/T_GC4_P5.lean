import Lightlike.Gauge.Reduction.Basic
import Lightlike.Gauge.ConstraintCount
import Lightlike.Tests.Constraints
import Lightlike.Gauge.Reduction.Circle

/-!
# Task T-GC4-P5

The particle on a circle: the constraint surface |q|² = 1, ⟨p, q⟩ = 0 in T*ℝ² is a 2-dimensional
submanifold on which the symplectic form is nondegenerate.

The statement is `Lightlike.Gauge.Reduction.circle_reducedSpace`, at the end of this file. Replace
its `sorry` by a proof and change nothing else in the file: the proof-task check rejects any other
change (CONTRIBUTING.md).

Hint. T-GC4-P2 for the constraint map (φ₀, φ₁) : ℝ² × ℝ² → ℝ², regular on the surface
(`circle_bracketMatrix`: the gradients are independent); nondegeneracy from `circle_bracketMatrix`
(the bracket {φ₀, φ₁} = 2|q|² ≠ 0) and `tangentSub_orthogonal`.

## What the statement uses

Definitions the statement names (without the `Lightlike.` prefix), by file:

* `Lightlike/Tests/Constraints.lean`: `Plane`, `circleConstraints`

Everything they depend on, and the further lemmas about them, in one block:

    scripts/context-pack Lightlike.Gauge.Reduction.circle_reducedSpace

## References

Milestone GC4 (Constrained Hamiltonian systems), ROADMAP section "Gauge theory and constrained
systems".
Source: M. Henneaux and C. Teitelboim, Quantization of Gauge Systems, Princeton University Press
(1992), Chapter: CHAPTER ONE. CONSTRAINED HAMILTONIAN SYSTEMS; A. Cannas da Silva, Lectures on
Symplectic Geometry, Lecture Notes in Math. 1764, Springer (2001), Chapter: The
Marsden-Weinstein-Meyer Theorem (`henneaux-teitelboim-1992`, `cannas-da-silva-2001` in
docs/tasks/sources.yaml).
Lock and dependencies: `docs/tasks/tasks.yaml`. This header is written by `scripts/tasks.py deps`
from the plan, the sources and the library.
-/

open scoped Manifold ContDiff
open Manifold

namespace Lightlike.Gauge.Reduction

noncomputable section

/-- **GC4/t1.** The particle on a circle: the constraint surface `{|q|² = 1, ⟨p, q⟩ = 0}` in
`T^*ℝ² = ℝ² × ℝ²` is an embedded submanifold of dimension 2 on which the restriction of the symplectic
form `gradForm` is nondegenerate: the reduced phase space of these second-class constraints, of
dimension 2. -/
theorem circle_reducedSpace :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (_ : ChartedSpace F (constraintSet circleConstraints)),
      Module.finrank ℝ F = 2 ∧
      IsManifold 𝓘(ℝ, F) ∞ (constraintSet circleConstraints) ∧
      IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, Plane × Plane) ∞
        (Subtype.val : constraintSet circleConstraints → Plane × Plane) ∧
      ∀ (z : constraintSet circleConstraints) (u : F),
        (∀ v : F, gradForm
            (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, Plane × Plane) (Subtype.val : constraintSet circleConstraints → _) z u)
            (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, Plane × Plane) (Subtype.val : constraintSet circleConstraints → _) z v)
            = 0) → u = 0 := by
  exact circle_reducedSpace_isSymplectic

end

end Lightlike.Gauge.Reduction
