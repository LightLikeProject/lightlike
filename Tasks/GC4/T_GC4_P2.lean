import Lightlike.Gauge.Reduction.Basic
import Lightlike.Gauge.Reduction.LevelSet

/-!
# Task T-GC4-P2

A level set of a regular value of a smooth map is a closed embedded submanifold whose tangent space
is the kernel of the differential.

The statement is `Lightlike.Gauge.Reduction.levelSet_isSubmanifold`, at the end of this file.
Replace its `sorry` by a proof and change nothing else in the file: the proof-task check rejects any
other change (CONTRIBUTING.md).

Hint. Near a point of the level set, compose f with the chart of N at c: on the open preimage of the
chart's source the level set is the level set of a map into the model space EN. The submersion normal
form (`Lightlike.Geometry.Submanifold.exists_submersionChart`, from the C^∞ inverse function theorem)
straightens that map near each point; the straightening charts form an atlas of f⁻¹{c} modelled on
ker df_x.

## What the statement uses

Definitions the statement names (without the `Lightlike.` prefix), by file:

* `Lightlike/Gauge/Reduction/Basic.lean`: `Gauge.Reduction.dmap`

Everything they depend on, and the further lemmas about them, in one block:

    scripts/context-pack Lightlike.Gauge.Reduction.levelSet_isSubmanifold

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

/-- **GC4/p2, first half** (Robbin–Salamon, Theorem 1.36, with Theorem 1.40 (ii)). A level set of a regular
value of a smooth map between manifolds is a closed embedded submanifold, of codimension `dim N` when it is nonempty, with tangent
space the kernel of the differential. -/
theorem levelSet_isSubmanifold [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    {EN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
    {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]
    (f : M → N) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ f) (c : N)
    (hreg : ∀ x : M, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) f x)) :
    IsClosed (f ⁻¹' {c}) ∧
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : ChartedSpace F (f ⁻¹' {c})),
      FiniteDimensional ℝ F ∧ ((f ⁻¹' {c}).Nonempty → Module.finrank ℝ F + Module.finrank ℝ EN = Module.finrank ℝ E) ∧
      IsManifold 𝓘(ℝ, F) ∞ (f ⁻¹' {c}) ∧
      IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (Subtype.val : f ⁻¹' {c} → M) ∧
      ∀ z : f ⁻¹' {c},
        LinearMap.range (dmap (F := F) (W := E) (Subtype.val : f ⁻¹' {c} → M) z).toLinearMap =
          LinearMap.ker (dmap (F := E) (W := EN) f z).toLinearMap := by
  exact regularLevelSet_isSubmanifold f hf c hreg

end

end Lightlike.Gauge.Reduction
