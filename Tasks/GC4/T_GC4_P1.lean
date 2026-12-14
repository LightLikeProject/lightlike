import Lightlike.Gauge.Reduction.Basic

/-!
# Task T-GC4-P1

The quotient of a manifold by a free proper smooth Lie group action is a manifold of dimension dim M
− dim G, and the projection is a principal bundle.

The statement is `Lightlike.Gauge.Reduction.quotient_isPrincipalBundle`, at the end of this file.
Replace its `sorry` by a proof and change nothing else in the file: the proof-task check rejects any
other change (CONTRIBUTING.md).

Hint. Slice theorem: for each p, the orbit map g ↦ g • p is an injective immersion (freeness),
proper (properness), hence an embedding; a transverse slice S through p gives the chart G × S → M;
properness makes the quotient Hausdorff (Cannas da Silva, proof of Theorem 23.4, with properness in
place of compactness).

Partial results, as helper lemmas in separate pull requests, are welcome.

## What the statement uses

Definitions the statement names (without the `Lightlike.` prefix), by file:

* `Lightlike/Gauge/Reduction/Basic.lean`: `Gauge.Reduction.IsPrincipalBundle`

Everything they depend on, and the further lemmas about them, in one block:

    scripts/context-pack Lightlike.Gauge.Reduction.quotient_isPrincipalBundle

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace V G]

/-- **GC4/p1.** The quotient of a smooth manifold by a free proper smooth action of a Lie group is a smooth
manifold, of dimension `dim M - dim G` when `M` is nonempty, and the projection is a smooth principal `G`-bundle. -/
theorem quotient_isPrincipalBundle [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [T2Space M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [LieGroup 𝓘(ℝ, V) ∞ G] [MulAction G M] [ProperSMul G M]
    (hsmooth : ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : G × M => p.1 • p.2))
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (_ : ChartedSpace F (Quotient (MulAction.orbitRel G M))),
      FiniteDimensional ℝ F ∧ (Nonempty M → Module.finrank ℝ F + Module.finrank ℝ V = Module.finrank ℝ E) ∧
      IsManifold 𝓘(ℝ, F) ∞ (Quotient (MulAction.orbitRel G M)) ∧
      IsPrincipalBundle (V := V) (G := G) (F₁ := E) (F₂ := F) (Quotient.mk (MulAction.orbitRel G M)) := by
  sorry

end

end Lightlike.Gauge.Reduction
