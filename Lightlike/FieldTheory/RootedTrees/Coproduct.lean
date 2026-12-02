import Lightlike.FieldTheory.RootedTrees.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The Connes–Kreimer coproduct of rooted forests

The coproduct of a tree `t = B₊(t₁ ⋯ tₙ)` is `Δ t = t ⊗ 1 + (id ⊗ B₊)(Δ t₁ ⋯ Δ tₙ)`, extended multiplicatively to
forests. On a planar tree this is `deltaT`; it does not change when children are reordered (`deltaT_eq_of_mk_eq`), so it
defines the algebra map `comul : Forests →ₐ[ℚ] Forests ⊗ Forests` with `comul t = deltaT t` (`comul_X_mk`). It
satisfies the cocycle identity `Δ ∘ B₊ = B₊ ⊗ 1 + (id ⊗ B₊) ∘ Δ` (`comul_graftB`).

## References

* A. Connes, D. Kreimer, *Hopf algebras, renormalization and noncommutative geometry*, arXiv:hep-th/9808042, §2,
  eqs. (48)–(50): `Δ(e) = e ⊗ e`, `Δ(t₁ ⋯ tₙ) = Δ(t₁) ⋯ Δ(tₙ)`, `Δ(t) = t ⊗ e + (id ⊗ B₊)[Δ(B₋(t))]`.
-/

namespace Lightlike.FieldTheory.RootedTrees

open PTree RTree MvPolynomial TensorProduct

mutual
/-- The coproduct of a planar tree: `Δ(node cs) = node cs ⊗ 1 + (id ⊗ B₊)(∏_{c ∈ cs} Δ c)`. -/
noncomputable def deltaT : PTree → Forests ⊗[ℚ] Forests
  | node cs => (X (mk (node cs)) : Forests) ⊗ₜ[ℚ] (1 : Forests) + LinearMap.lTensor Forests graftB (deltaL cs)
/-- The product of the coproducts of a list of planar trees. -/
noncomputable def deltaL : List PTree → Forests ⊗[ℚ] Forests
  | [] => 1
  | c :: cs => deltaT c * deltaL cs
end

theorem deltaL_eq (cs : List PTree) : deltaL cs = (cs.map deltaT).prod := by
  induction cs with
  | nil => rw [deltaL]; rfl
  | cons c cs ih => rw [deltaL, ih]; rfl

theorem deltaT_node (cs : List PTree) :
    deltaT (node cs) = (X (mk (node cs)) : Forests) ⊗ₜ[ℚ] (1 : Forests) +
      LinearMap.lTensor Forests graftB (cs.map deltaT).prod := by
  rw [deltaT, deltaL_eq]

/-- One reordering step does not change the coproduct. -/
theorem deltaT_step {t t' : PTree} (h : Step t t') : deltaT t = deltaT t' := by
  induction h with
  | perm hp =>
    rw [deltaT_node, deltaT_node, mk_node_perm hp, (hp.map deltaT).prod_eq]
  | @child l₁ l₂ t t' hs ih =>
    have hm : mk (node (l₁ ++ t :: l₂)) = mk (node (l₁ ++ t' :: l₂)) := Quot.sound (Step.child hs)
    rw [deltaT_node, deltaT_node, hm]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, ih]

/-- The coproduct of a planar tree depends only on its rooted tree. -/
theorem deltaT_eq_of_mk_eq {t t' : PTree} (h : mk t = mk t') : deltaT t = deltaT t' := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel a b hab => exact deltaT_step hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The Connes–Kreimer coproduct** on the algebra of rooted forests, an algebra map. -/
noncomputable def comul : Forests →ₐ[ℚ] Forests ⊗[ℚ] Forests :=
  aeval fun τ => deltaT (Quot.out τ)

theorem comul_X_mk (t : PTree) : comul (X (mk t)) = deltaT t := by
  rw [comul, aeval_X]
  exact deltaT_eq_of_mk_eq (mk_out (mk t))

theorem comul_prod_X (cs : List PTree) :
    comul (cs.map fun c => (X (mk c) : Forests)).prod = (cs.map deltaT).prod := by
  rw [map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun c _ => comul_X_mk c

/-- **The cocycle identity** `Δ ∘ B₊ = B₊ ⊗ 1 + (id ⊗ B₊) ∘ Δ`. -/
theorem comul_graftB (x : Forests) :
    comul (graftB x) = graftB x ⊗ₜ[ℚ] (1 : Forests) + LinearMap.lTensor Forests graftB (comul x) := by
  have hlin : (comul.toLinearMap ∘ₗ graftB) =
      (TensorProduct.mk ℚ Forests Forests).flip 1 ∘ₗ graftB +
        LinearMap.lTensor Forests graftB ∘ₗ comul.toLinearMap := by
    refine (MvPolynomial.basisMonomials RTree ℚ).ext fun s => ?_
    obtain ⟨cs, rfl⟩ := exists_list_monomial s
    simp only [MvPolynomial.coe_basisMonomials, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
      AlgHom.toLinearMap_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [← prod_X_mk, graftB_prod_X, comul_X_mk, deltaT_node, comul_prod_X]
  exact congrArg (fun f => f x) hlin

end Lightlike.FieldTheory.RootedTrees
