import Lightlike.Gauge.Reduction.Basic
import Lightlike.Gauge.ConstraintCount
import Lightlike.Tests.Constraints
import Lightlike.Gauge.Reduction.Circle

/-!
# Task T-GC4-P9

The particle on a circle: the constraint map (φ₀, φ₁) : ℝ² × ℝ² → ℝ² is smooth, its zero set is the
constraint surface, and 0 is a regular value.

The statement is `Lightlike.Gauge.Reduction.circle_constraintMap_regular`, at the end of this file. Replace
its `sorry` by a proof and change nothing else in the file: the proof-task check rejects any other
change (CONTRIBUTING.md).

Hint. Each φₐ is a polynomial in the coordinates, so the map is smooth; at a point of the surface
the differential sends a tangent vector v to (⟨grad φ₀, v⟩, ⟨grad φ₁, v⟩), and the two gradients are
linearly independent there (`circle_bracketMatrix`: their bracket 2|q|² is nonzero), so it is onto
ℝ² by a dimension count.

## What the statement uses

Definitions the statement names (without the `Lightlike.` prefix), by file:

* `Lightlike/Tests/Constraints.lean`: `Plane`, `circleConstraints`

Everything they depend on, and the further lemmas about them, in one block:

    scripts/context-pack Lightlike.Gauge.Reduction.circle_constraintMap_regular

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

/-- **GC4/t1, regularity.** The particle on a circle: the constraint map
`x = (p, q) ↦ (|q|² - 1, ⟨p, q⟩) : ℝ² × ℝ² → ℝ²` is smooth, its zero set is the constraint surface, and
`0` is a regular value of it: at every point of the surface its differential is onto. These are the
hypotheses of the regular value theorem (T-GC4-P2) for the surface. -/
theorem circle_constraintMap_regular :
    ContMDiff 𝓘(ℝ, Plane × Plane) 𝓘(ℝ, Fin 2 → ℝ) ∞
        (fun x : Plane × Plane => fun a => circleConstraints a x.1 x.2) ∧
      (fun x : Plane × Plane => fun a => circleConstraints a x.1 x.2) ⁻¹' {0} =
        constraintSet circleConstraints ∧
      ∀ x : Plane × Plane, (fun a => circleConstraints a x.1 x.2) = 0 →
        Function.Surjective (mfderiv 𝓘(ℝ, Plane × Plane) 𝓘(ℝ, Fin 2 → ℝ)
          (fun x : Plane × Plane => fun a => circleConstraints a x.1 x.2) x) := by
  exact circle_constraintMap_isRegular

end

end Lightlike.Gauge.Reduction
