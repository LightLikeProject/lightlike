import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.DiscretePlancherelTotal

/-!
# The discrete part of `L²(SL(2,ℝ))` is `ℓ²` of the discrete-series matrix coefficients

The normalised matrix coefficients `discFam` of all holomorphic and antiholomorphic discrete series `D_n^±`, `n ≥ 2`, are an
orthonormal system of `L²(SL(2,ℝ))` (`discFam_orthonormal`) whose closed span is the discrete part `discreteAll`.  They are
therefore a Hilbert basis of `discreteAll` (`discreteBasis`): the coefficient map `F ↦ (⟨u_i, F⟩)_i` is a unitary
equivalence of `discreteAll` onto `ℓ²` (`discreteBasis.repr`, with `discreteBasis_repr_apply`), and every square-summable
family of coefficients is attained by an element of the discrete part (`exists_mem_discreteAll_inner_eq`).  This is the
discrete half of the surjectivity of the Plancherel transform of `SL(2,ℝ)`.
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

instance discreteAll_completeSpace : CompleteSpace discreteAll :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The coefficients as vectors of the discrete part. -/
def discVec (i : Bool × ℕ × (ℕ × ℕ)) : discreteAll :=
  ⟨discFam i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩

lemma discVec_orthonormal : Orthonormal ℂ discVec := by
  have h := discFam_orthonormal
  rw [orthonormal_iff_ite] at h ⊢
  intro i j
  rw [Submodule.coe_inner]
  exact h i j

lemma span_discVec_orthogonal : (Submodule.span ℂ (Set.range discVec))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hperp : ∀ i, ⟪discFam i, (x : Lp ℂ 2 (haarR : Measure SL2R))⟫_ℂ = 0 := fun i => by
    have := (Submodule.mem_orthogonal' _ x).1 hx (discVec i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [inner_eq_zero_symm, Submodule.coe_inner] at this
    exact this
  have hS : (x : Lp ℂ 2 (haarR : Measure SL2R)) ∈ (Submodule.span ℂ (Set.range discFam))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    refine Submodule.span_induction (p := fun u _ => ⟪(x : Lp ℂ 2 (haarR : Measure SL2R)), u⟫_ℂ = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩; rw [inner_eq_zero_symm]; exact hperp i
    · exact inner_zero_right _
    · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]
  have hS' : (x : Lp ℂ 2 (haarR : Measure SL2R)) ∈ discreteAllᗮ := by
    have : discreteAllᗮ = (Submodule.span ℂ (Set.range discFam))ᗮ := Submodule.orthogonal_closure _
    rw [this]; exact hS
  have h0 := Submodule.inner_right_of_mem_orthogonal x.2 hS'
  rw [inner_self_eq_zero] at h0
  exact Subtype.ext h0

/-- **The Hilbert basis of the discrete part** given by the matrix coefficients of the discrete series. -/
def discreteBasis : HilbertBasis (Bool × ℕ × (ℕ × ℕ)) ℂ discreteAll :=
  HilbertBasis.mkOfOrthogonalEqBot discVec_orthonormal span_discVec_orthogonal

lemma coe_discreteBasis : ⇑discreteBasis = discVec :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- The coordinates of the discrete part are the inner products with the matrix coefficients. -/
theorem discreteBasis_repr_apply (x : discreteAll) (i : Bool × ℕ × (ℕ × ℕ)) :
    discreteBasis.repr x i = ⟪discFam i, (x : Lp ℂ 2 (haarR : Measure SL2R))⟫_ℂ := by
  rw [discreteBasis.repr_apply_apply, coe_discreteBasis, Submodule.coe_inner]
  rfl

/-- **Every square-summable family of discrete coefficients is attained** by an element of the discrete part. -/
theorem exists_mem_discreteAll_inner_eq (y : lp (fun _ : Bool × ℕ × (ℕ × ℕ) => ℂ) 2) :
    ∃ F ∈ discreteAll, ∀ i, ⟪discFam i, F⟫_ℂ = y i := by
  refine ⟨(discreteBasis.repr.symm y : discreteAll), (discreteBasis.repr.symm y).2, fun i => ?_⟩
  rw [← discreteBasis_repr_apply, LinearIsometryEquiv.apply_symm_apply]

end Lightlike.Lorentz.SL2RPlancherel
