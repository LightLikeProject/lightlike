import Lightlike.Gauge.Reduction.Basic

/-!
# Task T-GC4-P7

Marsden–Weinstein reduction: for a moment of a symplectic action on a connected manifold and a
weakly regular value ν with G_ν acting freely and properly on μ⁻¹(ν), μ⁻¹(ν)/G_ν carries a unique
symplectic form pulling back to i*Ω.

The statement is `Lightlike.Gauge.Reduction.marsden_weinstein`, at the end of this file. Replace its
`sorry` by a proof and change nothing else in the file: the proof-task check rejects any other
change (CONTRIBUTING.md).

Hint. As T-GC4-P4 at a general value (Marsden–Weinstein 1974, proof of Theorem 1): T-GC4-P1 for G_ν
on μ⁻¹(ν); T-GC4-P8 for G_ν as the affine isotropy group, whence T_p(G_ν·p) = T_p(G·p) ∩ T_p μ⁻¹(ν);
T-GC4-P3 (ker dμ is the Ω-orthogonal of the orbit) and finite-dimensional double orthogonality for
the well-defined nondegenerate Ω_ν; closedness from π^*dΩ_ν = 0 and dπ onto.

Partial results, as helper lemmas in separate pull requests, are welcome.

## What the statement uses

Definitions the statement names (without the `Lightlike.` prefix), by file:

* `Lightlike/Gauge/Reduction/Basic.lean`: `Gauge.Reduction.Form₂`, `Gauge.Reduction.dmap`,
  `Gauge.Reduction.IsSymplecticForm₂`, `Gauge.Reduction.IsSymplecticAction`,
  `Gauge.Reduction.levelSetAt`, `Gauge.Reduction.IsMoment`, `Gauge.Reduction.levelStabilizer`,
  `Gauge.Reduction.levelStabAction`

Everything they depend on, and the further lemmas about them, in one block:

    scripts/context-pack Lightlike.Gauge.Reduction.marsden_weinstein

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


/-- **Marsden–Weinstein reduction** (Marsden–Weinstein 1974, Theorem 1). Let `G` act symplectically on a
connected symplectic manifold `(M, Ω)` with a moment `μ` (`IsMoment`: `d⟨μ, X⟩ = ι_{X#} Ω`, no equivariance
asked), and let `ν ∈ 𝔤*` be a weakly regular value: `μ⁻¹(ν)` is an embedded submanifold (the instances and
`hemb`) whose tangent space at each point is the kernel of `dμ` (`htan`). Let `G_ν` be the subgroup mapping
`μ⁻¹(ν)` onto itself (`levelStabilizer`; when `μ⁻¹(ν)` is nonempty this is the isotropy group of `ν` under
Souriau's affine action, Marsden–Weinstein's `G_ν`). If `G_ν` acts freely and properly on `μ⁻¹(ν)`, then
`P_ν = μ⁻¹(ν)/G_ν` is a manifold, `π : μ⁻¹(ν) → P_ν` is a smooth submersion, and there is a unique 2-form
`Ω_ν` on `P_ν` with `π^* Ω_ν = i^* Ω`; it is symplectic.

One restriction against Marsden–Weinstein's Theorem 1: `M` and `G` are finite-dimensional, where
Marsden–Weinstein (§2) allow infinite-dimensional manifolds and groups with a weakly nondegenerate form. -/
theorem marsden_weinstein [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [T2Space M]
    [ConnectedSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] [LieGroup 𝓘(ℝ, V) ∞ G] [MulAction G M] {Ω : Form₂ E M}
    (hΩ : IsSymplecticForm₂ Ω) (hact : IsSymplecticAction (G := G) (V := V) (E := E) Ω)
    {μ : M → V →L[ℝ] ℝ} (hμ : IsMoment (G := G) (E := E) Ω μ) (ν : V →L[ℝ] ℝ)
    {FZ : Type} [NormedAddCommGroup FZ] [NormedSpace ℝ FZ] [ChartedSpace FZ (levelSetAt μ ν)]
    [IsManifold 𝓘(ℝ, FZ) ∞ (levelSetAt μ ν)]
    (hemb : IsSmoothEmbedding 𝓘(ℝ, FZ) 𝓘(ℝ, E) ∞ (Subtype.val : levelSetAt μ ν → M))
    (htan : ∀ z : levelSetAt μ ν, LinearMap.range (dmap (F := FZ) (W := E) (Subtype.val : levelSetAt μ ν → M)
      z).toLinearMap = LinearMap.ker (dmap (F := E) (W := V →L[ℝ] ℝ) μ z).toLinearMap)
    (hfree : ∀ g ∈ levelStabilizer (G := G) μ ν, ∀ x : M, μ x = ν → g • x = x → g = 1)
    (hproper : letI := levelStabAction (G := G) μ ν; ProperSMul (levelStabilizer (G := G) μ ν) (levelSetAt μ ν)) :
    letI := levelStabAction (G := G) μ ν
    ∃ (FQ : Type) (_ : NormedAddCommGroup FQ) (_ : NormedSpace ℝ FQ)
      (_ : ChartedSpace FQ (Quotient (MulAction.orbitRel (levelStabilizer (G := G) μ ν) (levelSetAt μ ν)))),
      IsManifold 𝓘(ℝ, FQ) ∞ (Quotient (MulAction.orbitRel (levelStabilizer (G := G) μ ν) (levelSetAt μ ν))) ∧
      ContMDiff 𝓘(ℝ, FZ) 𝓘(ℝ, FQ) ∞
        (Quotient.mk (MulAction.orbitRel (levelStabilizer (G := G) μ ν) (levelSetAt μ ν))) ∧
      (∀ z : levelSetAt μ ν, Function.Surjective (dmap (F := FZ) (W := FQ)
        (Quotient.mk (MulAction.orbitRel (levelStabilizer (G := G) μ ν) (levelSetAt μ ν))) z)) ∧
      ∃ Ων : Form₂ FQ (Quotient (MulAction.orbitRel (levelStabilizer (G := G) μ ν) (levelSetAt μ ν))),
        IsSymplecticForm₂ Ων ∧
        ∀ σ : Form₂ FQ (Quotient (MulAction.orbitRel (levelStabilizer (G := G) μ ν) (levelSetAt μ ν))),
          (∀ (z : levelSetAt μ ν) (u v : FZ),
            σ (Quotient.mk _ z)
                (dmap (F := FZ) (W := FQ)
                  (Quotient.mk (MulAction.orbitRel (levelStabilizer (G := G) μ ν) (levelSetAt μ ν))) z u)
                (dmap (F := FZ) (W := FQ)
                  (Quotient.mk (MulAction.orbitRel (levelStabilizer (G := G) μ ν) (levelSetAt μ ν))) z v) =
              Ω z (dmap (F := FZ) (W := E) (Subtype.val : levelSetAt μ ν → M) z u)
                (dmap (F := FZ) (W := E) (Subtype.val : levelSetAt μ ν → M) z v)) ↔ σ = Ων := by
  sorry

end

end Lightlike.Gauge.Reduction
