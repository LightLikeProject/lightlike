import Lightlike.FieldTheory.RootedTrees.Birkhoff
import Mathlib.Algebra.Polynomial.Coeff

/-!
# An idempotent that is not Rota–Baxter breaks the Birkhoff decomposition

On `ℚ[X]` the projection `T p = (coefficient of X in p) · X` onto the line `ℚ · X` is idempotent (`projX_idem`), but
its image is not closed under products. For the character `φ` sending every tree to `X`, the counterterm recursion gives
`φ₋(t₁) = −X`, so `φ₋(t₁²) = X²`, which is not in `T(ℚ[X])` although `ε(t₁²) = 0` (`counterChar_projX_not_mem`): the
step `φ₋(ker ε) ⊆ T(A)` of `birkhoff_decomposition` fails. Hence no Rota–Baxter projection has this `T`
(`projX_not_rotaBaxter`).
-/

namespace Lightlike.FieldTheory.RootedTrees

open Polynomial

/-- The projection of `ℚ[X]` onto `ℚ · X`. -/
noncomputable def projX : ℚ[X] →ₗ[ℚ] ℚ[X] := LinearMap.smulRight (Polynomial.lcoeff ℚ 1) X

theorem projX_apply (p : ℚ[X]) : projX p = p.coeff 1 • X := rfl

theorem projX_idem (p : ℚ[X]) : projX (projX p) = projX p := by
  simp [projX_apply, Polynomial.coeff_smul, Polynomial.coeff_X_one]

/-- The character sending every tree to `X`. -/
noncomputable def charX : Forests →ₐ[ℚ] ℚ[X] := MvPolynomial.aeval fun _ => X

/-- The one-vertex tree `t₁` in the algebra of forests. -/
noncomputable abbrev leafF : Forests := MvPolynomial.X (RTree.mk (PTree.node []))

theorem prepT_projX_leaf : prepT projX charX (PTree.node []) = X := by
  have hg : graftB 1 = leafF := by simpa using graftB_prod_X []
  simp [prepT, charX, Algebra.TensorProduct.one_def, hg]

theorem counterChar_projX_leaf : counterChar projX charX leafF = -X := by
  rw [counterChar_X_mk, prepT_projX_leaf, projX_apply]
  simp [Polynomial.coeff_X_one]

/-- **The counterterm leaves the image of the projection**: `φ₋(t₁²) = X² ∉ ℚ · X`, with `ε(t₁²) = 0`. -/
theorem counterChar_projX_not_mem :
    counit (leafF * leafF) = 0 ∧ counterChar projX charX (leafF * leafF) ∉ LinearMap.range projX := by
  refine ⟨by simp, ?_⟩
  rw [map_mul, counterChar_projX_leaf]
  rintro ⟨p, hp⟩
  have := congrArg (fun q : ℚ[X] => q.coeff 2) hp
  simp [projX_apply, Polynomial.coeff_smul, Polynomial.coeff_X, ← pow_two, Polynomial.coeff_X_pow] at this

/-- **This projection is idempotent but not Rota–Baxter.** -/
theorem projX_not_rotaBaxter (R : RotaBaxterProj ℚ[X]) : R.T ≠ projX := by
  intro h
  have hm := counterChar_sub_mem R charX (leafF * leafF)
  rw [h, (counterChar_projX_not_mem).1, map_zero, sub_zero] at hm
  exact (counterChar_projX_not_mem).2 hm

end Lightlike.FieldTheory.RootedTrees
