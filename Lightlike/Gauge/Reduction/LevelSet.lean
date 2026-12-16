import Lightlike.Gauge.Reduction.Basic
import Lightlike.Geometry.Submanifold.RegularValue

/-!
# Regular level sets

The regular value theorem (Robbin–Salamon, *Introduction to Differential Geometry*, notes of 18 March 2013,
Theorem 1.36 with Theorem 1.40 (ii)), for maps between finite-dimensional manifolds without boundary: a level
set of a regular value is a closed embedded submanifold, of codimension `dim N` when it is nonempty, with tangent
space the kernel of the differential. The construction (slice charts from the submersion normal form) is in
`Lightlike/Geometry/Submanifold/RegularValue.lean`; here it is stated with `dmap`, as in the reduction files,
and specialised to a vector-space target.
-/

open scoped Manifold ContDiff
open Manifold Set

namespace Lightlike.Gauge.Reduction

noncomputable section

open Lightlike.Geometry.Submanifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

/-- **The regular value theorem** (Robbin–Salamon, Theorem 1.36, with Theorem 1.40 (ii)). A level set of a
regular value of a smooth map between manifolds is a closed embedded submanifold, of codimension `dim N` when
it is nonempty, with tangent space the kernel of the differential. -/
theorem regularLevelSet_isSubmanifold [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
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
          LinearMap.ker (dmap (F := E) (W := EN) f z).toLinearMap :=
  ⟨isClosed_singleton.preimage hf.continuous, LevelModel E EN, inferInstance, inferInstance,
    levelChartedSpace hf hreg, inferInstance, fun ⟨z, hz⟩ => finrank_levelModel_add hf hreg ⟨z, hz⟩,
    levelSet_isManifold hf hreg, levelSet_isSmoothEmbedding hf hreg, range_mfderiv_val_eq_ker hf hreg⟩

/-- The regular value theorem for a map into a finite-dimensional normed space. -/
theorem regularLevelSet_isSubmanifold_vector [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (f : M → W) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ f) (c : W)
    (hreg : ∀ x : M, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) f x)) :
    IsClosed (f ⁻¹' {c}) ∧
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : ChartedSpace F (f ⁻¹' {c})),
      FiniteDimensional ℝ F ∧ ((f ⁻¹' {c}).Nonempty → Module.finrank ℝ F + Module.finrank ℝ W = Module.finrank ℝ E) ∧
      IsManifold 𝓘(ℝ, F) ∞ (f ⁻¹' {c}) ∧
      IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (Subtype.val : f ⁻¹' {c} → M) ∧
      ∀ z : f ⁻¹' {c},
        LinearMap.range (dmap (F := F) (W := E) (Subtype.val : f ⁻¹' {c} → M) z).toLinearMap =
          LinearMap.ker (dmap (F := E) (W := W) f z).toLinearMap :=
  regularLevelSet_isSubmanifold f hf c hreg

end

end Lightlike.Gauge.Reduction
