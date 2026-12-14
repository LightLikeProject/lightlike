import Lightlike.Gauge.Reduction.Basic

/-!
# Task T-GC4-P4

Marsden–Weinstein reduction at 0: μ⁻¹(0)/G is a manifold of dimension dim M − 2 dim G with a unique
symplectic form pulling back to i*Ω.

The statement is `Lightlike.Gauge.Reduction.marsden_weinstein_zero`, at the end of this file.
Replace its `sorry` by a proof and change nothing else in the file: the proof-task check rejects any
other change (CONTRIBUTING.md).

Hint. T-GC4-P2 for μ⁻¹(0), T-GC4-P1 for the free proper action on it, T-GC4-P3 with the linear
reduction `reducedForm` (Lightlike/Gauge/ReducedForm.lean) at each point for the form on T_[p] = T_p
μ⁻¹(0) / T_p O_p; smoothness and closedness through local sections of the principal bundle (Cannas
da Silva, §23.3).

Partial results, as helper lemmas in separate pull requests, are welcome.

## What the statement uses

Definitions the statement names (without the `Lightlike.` prefix), by file:

* `Lightlike/Gauge/Reduction/Basic.lean`: `Gauge.Reduction.Form₂`,
  `Gauge.Reduction.IsSymplecticForm₂`, `Gauge.Reduction.IsSymplecticAction`,
  `Gauge.Reduction.IsMomentMap`, `Gauge.Reduction.IsRegularZero`, `Gauge.Reduction.levelSet`,
  `Gauge.Reduction.levelAction`, `Gauge.Reduction.IsPrincipalBundle`

Everything they depend on, and the further lemmas about them, in one block:

    scripts/context-pack Lightlike.Gauge.Reduction.marsden_weinstein_zero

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

/-- **Marsden–Weinstein reduction at `0`** (Cannas da Silva, Theorem 23.1, with free and proper in place of
compact and free; GC4/m1 at the value `0`, where the stabilizer is all of `G`). For a symplectic action of a Lie group `G` on a symplectic manifold
`(M, ω)` with moment map `μ`, `0` a regular value, and `G` acting freely and properly on `μ⁻¹(0)`:
`μ⁻¹(0)` is an embedded submanifold, `M_red = μ⁻¹(0)/G` is a manifold of dimension `dim M - 2 dim G` (both dimension counts when `μ⁻¹(0)` is nonempty),
`π : μ⁻¹(0) → M_red` is a principal `G`-bundle, and there is a unique 2-form `ω_red` on `M_red` with
`π^* ω_red = i^* ω`; it is symplectic. -/
theorem marsden_weinstein_zero [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [T2Space M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [LieGroup 𝓘(ℝ, V) ∞ G] [MulAction G M] {Ω : Form₂ E M}
    (hΩ : IsSymplecticForm₂ Ω) (hact : IsSymplecticAction (G := G) (V := V) (E := E) Ω)
    {μ : M → V →L[ℝ] ℝ} (hμ : IsMomentMap (G := G) (E := E) Ω μ) (hreg : IsRegularZero (E := E) μ)
    (hfree : ∀ (g : G) (x : M), μ x = 0 → g • x = x → g = 1)
    (hproper : letI := levelAction hμ; ProperSMul G (levelSet μ)) :
    letI := levelAction hμ
    ∃ (FZ : Type) (_ : NormedAddCommGroup FZ) (_ : NormedSpace ℝ FZ) (_ : ChartedSpace FZ (levelSet μ)),
      ((levelSet μ).Nonempty → Module.finrank ℝ FZ + Module.finrank ℝ V = Module.finrank ℝ E) ∧
      IsManifold 𝓘(ℝ, FZ) ∞ (levelSet μ) ∧
      IsSmoothEmbedding 𝓘(ℝ, FZ) 𝓘(ℝ, E) ∞ (Subtype.val : levelSet μ → M) ∧
      ∃ (FQ : Type) (_ : NormedAddCommGroup FQ) (_ : NormedSpace ℝ FQ)
        (_ : ChartedSpace FQ (Quotient (MulAction.orbitRel G (levelSet μ)))),
        ((levelSet μ).Nonempty → Module.finrank ℝ FQ + 2 * Module.finrank ℝ V = Module.finrank ℝ E) ∧
        IsManifold 𝓘(ℝ, FQ) ∞ (Quotient (MulAction.orbitRel G (levelSet μ))) ∧
        IsPrincipalBundle (V := V) (G := G) (F₁ := FZ) (F₂ := FQ)
          (Quotient.mk (MulAction.orbitRel G (levelSet μ))) ∧
        ∃ Ωred : Form₂ FQ (Quotient (MulAction.orbitRel G (levelSet μ))),
          IsSymplecticForm₂ Ωred ∧
          ∀ σ : Form₂ FQ (Quotient (MulAction.orbitRel G (levelSet μ))),
            (∀ (z : levelSet μ) (u v : FZ),
              σ (Quotient.mk _ z)
                  (mfderiv 𝓘(ℝ, FZ) 𝓘(ℝ, FQ) (Quotient.mk (MulAction.orbitRel G (levelSet μ))) z u)
                  (mfderiv 𝓘(ℝ, FZ) 𝓘(ℝ, FQ) (Quotient.mk (MulAction.orbitRel G (levelSet μ))) z v) =
                Ω z (mfderiv 𝓘(ℝ, FZ) 𝓘(ℝ, E) (Subtype.val : levelSet μ → M) z u)
                  (mfderiv 𝓘(ℝ, FZ) 𝓘(ℝ, E) (Subtype.val : levelSet μ → M) z v)) ↔ σ = Ωred := by
  sorry

end

end Lightlike.Gauge.Reduction
