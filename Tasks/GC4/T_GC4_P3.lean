import Lightlike.Gauge.Reduction.Basic

/-!
# Task T-GC4-P3

The kernel of the differential of a moment map is the symplectic orthogonal of the tangent space of
the orbit.

The statement is `Lightlike.Gauge.Reduction.ker_mfderiv_moment`, at the end of this file. Replace
its `sorry` by a proof and change nothing else in the file: the proof-task check rejects any other
change (CONTRIBUTING.md).

Hint. dμ_x(v)(X) = d⟨μ, X⟩_x(v) = Ω_x(X#_x, v) (the `hamiltonian` field of `IsMomentMap`, with the
derivative of evaluation at X), so dμ_x(v) = 0 iff Ω_x(X#_x, v) = 0 for every X.

## What the statement uses

Definitions the statement names (without the `Lightlike.` prefix), by file:

* `Lightlike/Gauge/Reduction/Basic.lean`: `Gauge.Reduction.Form₂`, `Gauge.Reduction.dmap`,
  `Gauge.Reduction.infAction`, `Gauge.Reduction.IsMomentMap`

Everything they depend on, and the further lemmas about them, in one block:

    scripts/context-pack Lightlike.Gauge.Reduction.ker_mfderiv_moment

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

/-- **GC4/p2, second half** (Cannas da Silva, §23.2, ingredient 1). For a moment map, `ker dμ_x` is the
`ω_x`-orthogonal of the tangent space of the orbit, `{X#_x | X ∈ 𝔤}`. -/
theorem ker_mfderiv_moment [IsManifold 𝓘(ℝ, E) ∞ M] [MulAction G M] {Ω : Form₂ E M}
    {μ : M → V →L[ℝ] ℝ} (hμ : IsMomentMap (G := G) (E := E) Ω μ) (x : M) :
    (LinearMap.ker (dmap (F := E) (W := V →L[ℝ] ℝ) μ x).toLinearMap : Set E) =
      {v : E | ∀ w ∈ LinearMap.range (infAction (G := G) (E := E) (M := M) (V := V) x).toLinearMap,
        Ω x w v = 0} := by
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) μ x := hμ.smooth.mdifferentiable (by simp) x
  have key : ∀ (X : V) (v : E), dmap (F := E) (W := V →L[ℝ] ℝ) μ x v X =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y : M => μ y X) x v := by
    intro X v
    have hL : MDifferentiableAt 𝓘(ℝ, V →L[ℝ] ℝ) 𝓘(ℝ, ℝ) (ContinuousLinearMap.apply ℝ ℝ X) (μ x) :=
      (ContinuousLinearMap.apply ℝ ℝ X).mdifferentiableAt
    have hc := mfderiv_comp_apply x hL hd v
    rw [ContinuousLinearMap.mfderiv_eq] at hc
    exact hc.symm
  ext v
  simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range,
    Set.mem_setOf_eq]
  constructor
  · rintro h w ⟨X, rfl⟩
    rw [← hμ.hamiltonian, ← key, h]
    rfl
  · intro h
    ext X
    rw [key, hμ.hamiltonian]
    exact h _ ⟨X, rfl⟩

end

end Lightlike.Gauge.Reduction
