import Lightlike.FieldTheory.RootedTrees.Bialgebra

/-!
# A wrong coproduct fails coassociativity

Dropping the grafting from the defining recursion, `Δ'(t) = t ⊗ 1 + Δ'(B₋ t)` (the products of the coproducts of the
children, not grafted back onto a root), gives an algebra map that is not coassociative (`wrongComul_not_coassoc`):
on the one-vertex tree `•`, `(Δ' ⊗ id) Δ' • = • ⊗ 1 ⊗ 1 + 2 · 1 ⊗ 1 ⊗ 1` while `(id ⊗ Δ') Δ' • = • ⊗ 1 ⊗ 1 + 1 ⊗ 1 ⊗ 1`,
seen by applying `ε ⊗ ε ⊗ ε` (values `2` and `1`). So the twist `id ⊗ B₊` in `comul` is what makes the
coassociativity of `comul_coassoc` hold, and no coalgebra structure on the forests has `Δ'` as its
comultiplication (`not_coalgebra_wrongComul`).
-/

namespace Lightlike.FieldTheory.RootedTrees

open PTree RTree MvPolynomial TensorProduct

mutual
/-- The recursion of the coproduct without the grafting `id ⊗ B₊`. -/
noncomputable def wrongT : PTree → Forests ⊗[ℚ] Forests
  | node cs => (X (mk (node cs)) : Forests) ⊗ₜ[ℚ] (1 : Forests) + wrongL cs
/-- The product of `wrongT` over a list. -/
noncomputable def wrongL : List PTree → Forests ⊗[ℚ] Forests
  | [] => 1
  | c :: cs => wrongT c * wrongL cs
end

theorem wrongL_eq (cs : List PTree) : wrongL cs = (cs.map wrongT).prod := by
  induction cs with
  | nil => rw [wrongL]; rfl
  | cons c cs ih => rw [wrongL, ih]; rfl

theorem wrongT_node (cs : List PTree) :
    wrongT (node cs) = (X (mk (node cs)) : Forests) ⊗ₜ[ℚ] (1 : Forests) + (cs.map wrongT).prod := by
  rw [wrongT, wrongL_eq]

theorem wrongT_step {t t' : PTree} (h : Step t t') : wrongT t = wrongT t' := by
  induction h with
  | perm hp => rw [wrongT_node, wrongT_node, mk_node_perm hp, (hp.map wrongT).prod_eq]
  | @child l₁ l₂ t t' hs ih =>
    have hm : mk (node (l₁ ++ t :: l₂)) = mk (node (l₁ ++ t' :: l₂)) := Quot.sound (Step.child hs)
    rw [wrongT_node, wrongT_node, hm]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, ih]

theorem wrongT_eq_of_mk_eq {t t' : PTree} (h : mk t = mk t') : wrongT t = wrongT t' := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel a b hab => exact wrongT_step hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The algebra map of the recursion without grafting. -/
noncomputable def wrongComul : Forests →ₐ[ℚ] Forests ⊗[ℚ] Forests := aeval fun τ => wrongT (Quot.out τ)

theorem wrongComul_leaf :
    wrongComul (X (mk (node []))) = (X (mk (node [])) : Forests) ⊗ₜ[ℚ] (1 : Forests) + 1 := by
  rw [wrongComul, aeval_X, wrongT_eq_of_mk_eq (mk_out (mk (node []))), wrongT_node]
  simp

/-- **The coproduct without the twist `id ⊗ B₊` is not coassociative.** -/
theorem wrongComul_not_coassoc :
    (Algebra.TensorProduct.assoc ℚ ℚ ℚ Forests Forests Forests).toAlgHom.comp
      ((Algebra.TensorProduct.map wrongComul (AlgHom.id ℚ Forests)).comp wrongComul) ≠
      (Algebra.TensorProduct.map (AlgHom.id ℚ Forests) wrongComul).comp wrongComul := by
  intro h
  have := congrArg (fun f : Forests →ₐ[ℚ] Forests ⊗[ℚ] (Forests ⊗[ℚ] Forests) =>
    Algebra.TensorProduct.lid ℚ ℚ (Algebra.TensorProduct.lid ℚ (ℚ ⊗[ℚ] ℚ)
      (Algebra.TensorProduct.map counit (Algebra.TensorProduct.map counit counit) (f (X (mk (node []))))))) h
  simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_algHom, wrongComul_leaf, map_add,
    Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one, Algebra.TensorProduct.one_def, add_tmul,
    Algebra.TensorProduct.assoc_tmul, counit_X, Algebra.TensorProduct.lid_tmul, zero_smul, zero_add,
    smul_eq_mul, mul_one] at this
  norm_num at this

/-- **The coproduct without the twist fails the Hopf axioms**: no coalgebra structure on the forests (so no bialgebra
and no Hopf algebra) has `wrongComul` as its comultiplication, since it violates coassociativity on `•`. -/
theorem not_coalgebra_wrongComul (C : Coalgebra ℚ Forests) :
    C.toCoalgebraStruct.comul ≠ wrongComul.toLinearMap := by
  intro h
  have hc := C.coassoc
  rw [h] at hc
  have := congrArg (fun f : Forests →ₗ[ℚ] Forests ⊗[ℚ] (Forests ⊗[ℚ] Forests) =>
    Algebra.TensorProduct.lid ℚ ℚ (Algebra.TensorProduct.lid ℚ (ℚ ⊗[ℚ] ℚ)
      (Algebra.TensorProduct.map counit (Algebra.TensorProduct.map counit counit) (f (X (mk (node []))))))) hc
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, wrongComul_leaf, map_add,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, Algebra.TensorProduct.one_def, add_tmul, tmul_add,
    TensorProduct.assoc_tmul, Algebra.TensorProduct.map_tmul, map_one, counit_X,
    Algebra.TensorProduct.lid_tmul, zero_smul, zero_add, smul_eq_mul, mul_one] at this
  norm_num at this

end Lightlike.FieldTheory.RootedTrees
