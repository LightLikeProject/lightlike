import Lightlike.Gauge.Reduction.Basic
import Lightlike.Gauge.ConstraintCount
import Lightlike.Tests.Constraints

/-!
# Task T-GC4-P6

Counting the circle's second-class constraints as first class gives 2 − 2 = 0 degrees of freedom
instead of 2.

The statement is `Lightlike.Gauge.Reduction.circle_firstClass_wrongCount`, at the end of this file.
Replace its `sorry` by a proof and change nothing else in the file: the proof-task check rejects any
other change (CONTRIBUTING.md).

Hint. `finrank_tangentSub`, `finrank_hamSpan` (independent gradients, `circle_bracketMatrix`) and
`tangentSub_inf_hamSpan` with the nonzero bracket; `reducedDimAllFirstClass 2 2 = 0` by `decide`.

## What the statement uses

Definitions the statement names (without the `Lightlike.` prefix), by file:

* `Lightlike/Gauge/KernelSpan.lean`: `hamSpan`, `tangentSub`
* `Lightlike/Tests/Constraints.lean`: `Plane`, `circleConstraints`

Everything they depend on, and the further lemmas about them, in one block:

    scripts/context-pack Lightlike.Gauge.Reduction.circle_firstClass_wrongCount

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

/-- **GC4/t2.** At each point of the circle's constraint surface the Hamiltonian vector fields of the two
constraints span a plane meeting the 2-dimensional tangent space only in `0`: they are not gauge
directions. Counting them as first class (subtracting them from the tangent space) gives
`2 - 2 = 0 = reducedDimAllFirstClass 2 2`, not the dimension 2 of the reduced space of t1. -/
theorem circle_firstClass_wrongCount (p q : Plane) (h : (p, q) ∈ constraintSet circleConstraints) :
    Module.finrank ℝ (tangentSub circleConstraints p q) = 2 ∧
    Module.finrank ℝ (hamSpan circleConstraints p q) = 2 ∧
    hamSpan circleConstraints p q ⊓ tangentSub circleConstraints p q = ⊥ ∧
    Module.finrank ℝ (tangentSub circleConstraints p q) - Module.finrank ℝ (hamSpan circleConstraints p q)
      = reducedDimAllFirstClass 2 2 ∧
    reducedDimAllFirstClass 2 2 ≠ 2 := by
  have hker : LinearMap.ker (bracketMatrix circleConstraints p q).mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr
      (Matrix.mulVec_injective_of_det_ne_zero (circle_isSecondClass (p, q) h))
  -- A vanishing combination is tangent, so its coefficients lie in the bracket kernel.
  have hind : LinearIndependent ℝ (fun a => phaseGrad (circleConstraints a) p q) := by
    apply LinearIndependent.of_comp quarterTurn
    rw [linearIndependent_iff_injective_fintypeLinearCombination]
    change Function.Injective (hamComb circleConstraints p q)
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hc' : c ∈ LinearMap.ker (bracketMatrix circleConstraints p q).mulVecLin :=
      (hamComb_mem_tangentSub_iff circleConstraints p q c).mp (by rw [hc]; exact Submodule.zero_mem _)
    simpa [hker] using hc'
  have ht : Module.finrank ℝ (tangentSub circleConstraints p q) = 2 := by
    have hd := finrank_tangentSub circleConstraints p q hind
    rw [finrank_euclideanSpace_fin] at hd
    omega
  have hh := finrank_hamSpan circleConstraints p q hind
  refine ⟨ht, hh, ?_, ?_, by decide⟩
  · rw [inf_comm, tangentSub_inf_hamSpan, hker, Submodule.map_bot]
  · rw [ht, hh]
    decide

end

end Lightlike.Gauge.Reduction
