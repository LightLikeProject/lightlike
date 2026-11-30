import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddOppComplement

/-!
# The decomposition of an odd opposite-sign block

The orthogonal complement of the images of the odd opposite-sign block `(1/2 + s, -(1/2 + l))` is the discrete span
(`orthogonal_range_blockE_eq`), so the closure of the images, the domain of the block isometry `oppBlockIso`, is the orthogonal
complement of the discrete span (`closure_range_blockE`), and every vector of `L²(0, ∞)` splits orthogonally into its
continuous part, mapped isometrically by `oppBlockIso`, and its discrete part (`norm_sq_eq_cont_add_disc_odd`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz.SL2RPlancherel

theorem discSpanO_le_orthogonal_range (s l : ℕ) :
    discSpanO l s ≤ (LinearMap.range (blockE (good_oppProf l s)))ᗮ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨ν, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro u hu
  obtain ⟨G, rfl⟩ := hu
  rw [← inner_conj_symm, inner_psiVecO_blockE, map_zero]

/-- **The complement of the odd opposite-sign images is exactly the discrete span.** -/
theorem orthogonal_range_blockE_eq (s l : ℕ) :
    (LinearMap.range (blockE (good_oppProf l s)))ᗮ = discSpanO l s :=
  le_antisymm (orthogonal_range_blockE_le s l) (discSpanO_le_orthogonal_range s l)

/-- **The closure of the odd opposite-sign images is the orthogonal complement of the discrete span.** -/
theorem closure_range_blockE (s l : ℕ) :
    (LinearMap.range (blockE (good_oppProf l s))).topologicalClosure = (discSpanO l s)ᗮ := by
  rw [← orthogonal_range_blockE_eq, Submodule.orthogonal_orthogonal_eq_closure]

instance (s l : ℕ) : CompleteSpace (LinearMap.range (blockE (good_oppProf l s))).topologicalClosure :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- **The decomposition of an odd opposite-sign block**: every `H ∈ L²(0, ∞)` splits orthogonally into its continuous part
(in the closure of the images, mapped isometrically by `oppBlockIso`) and its discrete part (in the span of the profiles of the
odd discrete series): `‖H‖² = ‖oppBlockIso (P_cont H)‖² + ‖P_disc H‖²`. -/
theorem norm_sq_eq_cont_add_disc_odd (s l : ℕ) (H : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ‖H‖ ^ 2 = ‖oppBlockIso s l
        ((LinearMap.range (blockE (good_oppProf l s))).topologicalClosure.orthogonalProjectionOnto H)‖ ^ 2 +
      ‖(discSpanO l s).orthogonalProjectionOnto H‖ ^ 2 := by
  rw [LinearIsometry.norm_map, Submodule.norm_sq_eq_add_norm_sq_projection H (discSpanO l s), add_comm]
  congr 2
  have key : ∀ (K' : Submodule ℂ (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))) [K'.HasOrthogonalProjection],
      (LinearMap.range (blockE (good_oppProf l s))).topologicalClosure = K' →
      ‖(LinearMap.range (blockE (good_oppProf l s))).topologicalClosure.orthogonalProjectionOnto H‖ =
        ‖K'.orthogonalProjectionOnto H‖ := by
    rintro K' _ rfl
    rfl
  exact (key _ (closure_range_blockE s l)).symm

end Lightlike.Lorentz.SL2ROddPlancherel
