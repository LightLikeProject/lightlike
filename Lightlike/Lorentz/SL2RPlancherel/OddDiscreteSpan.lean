import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.OddDiscreteOrth

/-!
# The discrete part of an odd opposite-sign block

The discrete part of the odd block `(l + 1/2, -(s + 1/2))` is the span `discSpanO s l` of the `min(l, s)` orthogonal profiles
`psiVecO s l ν` of the series `D_{2ν+1}⁻`. The squared norm of the orthogonal projection onto it is the `ℓ²`-sum of the
normalised inner products (`norm_sq_starProjection_discSpanO`), and a vector orthogonal to every profile lies in its
orthogonal complement (`mem_orthogonal_discSpanO`).
-/

open MeasureTheory Set Filter Topology Real Lightlike.Lorentz.SL2R Lightlike.Lorentz
open scoped ContDiff InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

/-- **The discrete part of the odd opposite-sign block**: the span of the profiles of the series `D_{2ν+1}⁻`, `1 ≤ ν ≤ min(l, s)`. -/
def discSpanO (s l : ℕ) : Submodule ℂ (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :=
  Submodule.span ℂ (Set.range (psiVecO s l))

theorem psiVecO_mem_discSpanO (s l : ℕ) (ν : OppIdx s l) : psiVecO s l ν ∈ discSpanO s l :=
  Submodule.subset_span ⟨ν, rfl⟩

instance discSpanO_hasOrthogonalProjection (s l : ℕ) : (discSpanO s l).HasOrthogonalProjection := by
  have : FiniteDimensional ℂ (discSpanO s l) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

theorem span_psiUnitO_eq (s l : ℕ) : Submodule.span ℂ (Set.range (psiUnitO s l)) = discSpanO s l := by
  unfold discSpanO
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have hne : ‖psiVecO s l i‖ ≠ 0 := norm_ne_zero_iff.2 (psiVecO_ne_zero s l i)
    have : psiVecO s l i = ((‖psiVecO s l i‖ : ℝ) : ℂ) • psiUnitO s l i := by
      simp only [psiUnitO, smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one, one_smul]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **The odd discrete part of a block as an `ℓ²` sum**: `‖P_{disc} H‖² = Σ_ν |⟨ψ_ν, H⟩|² / ‖ψ_ν‖²`. -/
theorem norm_sq_starProjection_discSpanO (s l : ℕ) (H : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ‖(discSpanO s l).starProjection H‖ ^ 2 =
      ∑ ν : OppIdx s l, ‖inner ℂ (psiVecO s l ν) H‖ ^ 2 / ‖psiVecO s l ν‖ ^ 2 := by
  have h := norm_sq_starProjection_span_finite (psiUnitO s l) (psiUnitO_orthonormal s l) H (discSpanO s l)
    (span_psiUnitO_eq s l)
  rw [h, tsum_fintype]
  refine Finset.sum_congr rfl (fun ν _ => ?_)
  simp only [psiUnitO, inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, abs_norm]
  have hne : ‖psiVecO s l ν‖ ≠ 0 := norm_ne_zero_iff.2 (psiVecO_ne_zero s l ν)
  field_simp

/-- **A vector orthogonal to every odd profile lies in the orthogonal complement of the discrete part.** -/
theorem mem_orthogonal_discSpanO (s l : ℕ) {f : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))}
    (h : ∀ ν : OppIdx s l, inner ℂ (psiVecO s l ν) f = 0) : f ∈ (discSpanO s l)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hle : discSpanO s l ≤ (ℂ ∙ f)ᗮ := Submodule.span_le.2 (by
    rintro _ ⟨ν, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, ← inner_conj_symm, h ν]
    simp)
  have := hle hu
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
  rw [← inner_conj_symm, this]
  simp

end Lightlike.Lorentz.SL2RPlancherel
