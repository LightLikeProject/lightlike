import Lightlike.Gauge.Reduction.Basic

/-!
# Task T-GC4-P8

Souriau: a moment of a symplectic action on a connected manifold is equivariant for an affine action
with linear part Ad*, and the stabilizer of a nonempty level set is the isotropy group of its value.

The statement is `Lightlike.Gauge.Reduction.levelStabilizer_eq_affineIsotropy`, at the end of this
file. Replace its `sorry` by a proof and change nothing else in the file: the proof-task check
rejects any other change (CONTRIBUTING.md).

Hint. For fixed g, x ↦ ⟨μ(g•x), X⟩ − ⟨μ(x), Ad_{g⁻¹}X⟩ has zero differential (the moment property,
Ω-invariance of the action, and g_*(Ad_{g⁻¹}X)# = X#), so it is constant on the connected M; call
the constant σ(g). For the isotropy, take x₀ ∈ μ⁻¹(ν): g•x₀ ∈ μ⁻¹(ν) gives one direction, and the
relation at g⁻¹ the other.

## What the statement uses

Definitions the statement names (without the `Lightlike.` prefix), by file:

* `Lightlike/Gauge/Reduction/Basic.lean`: `Gauge.Reduction.Form₂`, `Gauge.Reduction.coadjoint`,
  `Gauge.Reduction.IsSymplecticAction`, `Gauge.Reduction.IsMoment`,
  `Gauge.Reduction.levelStabilizer`

Everything they depend on, and the further lemmas about them, in one block:

    scripts/context-pack Lightlike.Gauge.Reduction.levelStabilizer_eq_affineIsotropy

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

open scoped Manifold ContDiff Pointwise
open Manifold

namespace Lightlike.Gauge.Reduction

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace V G]

/-- **Souriau's affine action, and `G_ν`** (Marsden–Weinstein 1974, §2, after Souriau). For a moment `μ` of a
symplectic action of a Lie group `G` on a connected manifold `(M, Ω)`, there is `σ : G → 𝔤*` with
`μ(g • x) = Ad*_g μ(x) + σ(g)` for all `g` and `x`: `μ` is equivariant for the affine action
`g · ν = Ad*_g ν + σ(g)`, whose linear part is the coadjoint action. If the level set `μ⁻¹(ν)` is nonempty,
the subgroup of `G` mapping it onto itself (`levelStabilizer μ ν`) is the isotropy group of `ν` under this
affine action, Marsden–Weinstein's `G_ν`. -/
theorem levelStabilizer_eq_affineIsotropy [ConnectedSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [LieGroup 𝓘(ℝ, V) ∞ G] [MulAction G M] {Ω : Form₂ E M}
    (hact : IsSymplecticAction (G := G) (V := V) (E := E) Ω)
    {μ : M → V →L[ℝ] ℝ} (hμ : IsMoment (G := G) (E := E) Ω μ) :
    ∃ σ : G → V →L[ℝ] ℝ,
      (∀ (g : G) (x : M), μ (g • x) = coadjoint (V := V) g (μ x) + σ g) ∧
      ∀ ν : V →L[ℝ] ℝ, (∃ x : M, μ x = ν) →
        ∀ g : G, g ∈ levelStabilizer (G := G) μ ν ↔ coadjoint (V := V) g ν + σ g = ν := by
  exact affineEquivariance_levelStabilizer hact hμ

end

end Lightlike.Gauge.Reduction
