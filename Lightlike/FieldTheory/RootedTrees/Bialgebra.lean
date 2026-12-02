import Lightlike.FieldTheory.RootedTrees.Cuts
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# The bialgebra of rooted forests

The Connes–Kreimer coproduct `comul` is coassociative (`comul_coassoc`), and with the counit `ε(t) = 0` on every tree
(`counit`) the algebra of rooted forests is a bialgebra over `ℚ` (`instBialgebraForests`). Every identity is checked on
the generators, the trees, by induction: a tree is `B₊(t₁ ⋯ tₙ)`, and the cocycle identity
`Δ ∘ B₊ = B₊ ⊗ 1 + (id ⊗ B₊) ∘ Δ` (`comul_graftB`) reduces the identity for the tree to the one for the forest
`t₁ ⋯ tₙ`, which holds because both sides are algebra maps.

## References

* A. Connes, D. Kreimer, arXiv:hep-th/9808042, §2: the counit `ε(X) = 0` for `X ≠ e`, `ε(e) = 1`, and "One checks
  coassociativity of Δ".
-/

namespace Lightlike.FieldTheory.RootedTrees

open PTree RTree MvPolynomial TensorProduct

/-- **The counit**: `ε(e) = 1` and `ε(t) = 0` on every tree. -/
noncomputable def counit : Forests →ₐ[ℚ] ℚ := aeval fun _ => 0

@[simp] theorem counit_X (τ : RTree) : counit (X τ) = 0 := by simp [counit]

theorem counit_graftB (x : Forests) : counit (graftB x) = 0 := by
  have : (counit.toLinearMap ∘ₗ graftB) = 0 := by
    refine (MvPolynomial.basisMonomials RTree ℚ).ext fun s => ?_
    simp [MvPolynomial.coe_basisMonomials, graftB_monomial]
  exact congrArg (fun f => f x) this

/-- The forest of the children of a planar tree. -/
noncomputable def childForest (cs : List PTree) : Forests := (cs.map fun c => (X (mk c) : Forests)).prod

theorem X_mk_node (cs : List PTree) : (X (mk (node cs)) : Forests) = graftB (childForest cs) :=
  (graftB_prod_X cs).symm

/-- Two algebra maps that agree on the trees `mk c` of a list agree on their product. -/
theorem algHom_childForest {B : Type*} [Semiring B] [Algebra ℚ B] (f g : Forests →ₐ[ℚ] B) (cs : List PTree)
    (h : ∀ c ∈ cs, f (X (mk c)) = g (X (mk c))) : f (childForest cs) = g (childForest cs) := by
  rw [childForest, map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun c hc => h c hc

/-- Two algebra maps out of the forests that agree on every tree `mk t` are equal. -/
theorem algHom_ext_trees {B : Type*} [CommSemiring B] [Algebra ℚ B] {f g : Forests →ₐ[ℚ] B}
    (h : ∀ t : PTree, f (X (mk t)) = g (X (mk t))) : f = g :=
  MvPolynomial.algHom_ext fun τ => by rw [← mk_out τ]; exact h _

/-! ## Coassociativity -/

/-- `assoc ∘ (Δ ⊗ id) ∘ (id ⊗ B₊) = (id ⊗ (id ⊗ B₊)) ∘ assoc ∘ (Δ ⊗ id)`. -/
theorem assoc_map_lTensor_graftB (y : Forests ⊗[ℚ] Forests) :
    Algebra.TensorProduct.assoc ℚ ℚ ℚ Forests Forests Forests
        (Algebra.TensorProduct.map comul (AlgHom.id ℚ Forests) (LinearMap.lTensor Forests graftB y)) =
      LinearMap.lTensor Forests (LinearMap.lTensor Forests graftB)
        (Algebra.TensorProduct.assoc ℚ ℚ ℚ Forests Forests Forests
          (Algebra.TensorProduct.map comul (AlgHom.id ℚ Forests) y)) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u v =>
    simp only [LinearMap.lTensor_tmul, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
    induction comul u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
    | tmul a b => simp [Algebra.TensorProduct.assoc_tmul]

/-- `assoc ((id ⊗ B₊) y ⊗ 1) = (id ⊗ (B₊ ⊗ 1)) y`. -/
theorem assoc_lTensor_graftB_tmul_one (y : Forests ⊗[ℚ] Forests) :
    Algebra.TensorProduct.assoc ℚ ℚ ℚ Forests Forests Forests (LinearMap.lTensor Forests graftB y ⊗ₜ[ℚ] 1) =
      LinearMap.lTensor Forests ((TensorProduct.mk ℚ Forests Forests).flip 1 ∘ₗ graftB) y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_tmul, ha, hb]
  | tmul u v => simp [Algebra.TensorProduct.assoc_tmul]

/-- `(id ⊗ Δ) ∘ (id ⊗ B₊) = (id ⊗ (B₊ ⊗ 1)) + (id ⊗ (id ⊗ B₊)) ∘ (id ⊗ Δ)`, from the cocycle identity. -/
theorem map_comul_lTensor_graftB (y : Forests ⊗[ℚ] Forests) :
    Algebra.TensorProduct.map (AlgHom.id ℚ Forests) comul (LinearMap.lTensor Forests graftB y) =
      LinearMap.lTensor Forests ((TensorProduct.mk ℚ Forests Forests).flip 1 ∘ₗ graftB) y +
        LinearMap.lTensor Forests (LinearMap.lTensor Forests graftB)
          (Algebra.TensorProduct.map (AlgHom.id ℚ Forests) comul y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | tmul u v =>
    simp only [LinearMap.lTensor_tmul, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, comul_graftB,
      tmul_add, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]

/-- **Coassociativity of the Connes–Kreimer coproduct.** -/
theorem comul_coassoc :
    (Algebra.TensorProduct.assoc ℚ ℚ ℚ Forests Forests Forests).toAlgHom.comp
      ((Algebra.TensorProduct.map comul (AlgHom.id ℚ Forests)).comp comul) =
      (Algebra.TensorProduct.map (AlgHom.id ℚ Forests) comul).comp comul := by
  refine algHom_ext_trees (B := Forests ⊗[ℚ] (Forests ⊗[ℚ] Forests)) (PTree.ind fun cs ih => ?_)
  have hx := algHom_childForest
      ((Algebra.TensorProduct.assoc ℚ ℚ ℚ Forests Forests Forests).toAlgHom.comp
        ((Algebra.TensorProduct.map comul (AlgHom.id ℚ Forests)).comp comul))
      ((Algebra.TensorProduct.map (AlgHom.id ℚ Forests) comul).comp comul) cs ih
  simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, AlgEquiv.coe_algHom] at hx ⊢
  rw [X_mk_node, comul_graftB, map_add, map_add, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, comul_graftB, add_tmul, map_add]
  simp only [AlgHom.coe_id, id_eq, map_one]
  rw [assoc_lTensor_graftB_tmul_one, assoc_map_lTensor_graftB, hx, map_comul_lTensor_graftB,
    Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.one_def, add_assoc]

/-! ## The counit -/

theorem map_counit_id_lTensor_graftB (y : Forests ⊗[ℚ] Forests) :
    Algebra.TensorProduct.map counit (AlgHom.id ℚ Forests) (LinearMap.lTensor Forests graftB y) =
      LinearMap.lTensor ℚ graftB (Algebra.TensorProduct.map counit (AlgHom.id ℚ Forests) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u v => simp

theorem map_id_counit_lTensor_graftB (y : Forests ⊗[ℚ] Forests) :
    Algebra.TensorProduct.map (AlgHom.id ℚ Forests) counit (LinearMap.lTensor Forests graftB y) = 0 := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | tmul u v => simp [counit_graftB]

theorem rTensor_counit_comul :
    (Algebra.TensorProduct.map counit (AlgHom.id ℚ Forests)).comp comul =
      (Algebra.TensorProduct.lid ℚ Forests).symm := by
  refine algHom_ext_trees (B := ℚ ⊗[ℚ] Forests) (PTree.ind fun cs ih => ?_)
  have hx := algHom_childForest ((Algebra.TensorProduct.map counit (AlgHom.id ℚ Forests)).comp comul)
      ((Algebra.TensorProduct.lid ℚ Forests).symm : Forests →ₐ[ℚ] ℚ ⊗[ℚ] Forests) cs ih
  simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, AlgEquiv.coe_algHom] at hx ⊢
  rw [X_mk_node, comul_graftB, map_add, Algebra.TensorProduct.map_tmul, counit_graftB,
      map_counit_id_lTensor_graftB, hx]
  simp

theorem lTensor_counit_comul :
    (Algebra.TensorProduct.map (AlgHom.id ℚ Forests) counit).comp comul =
      (Algebra.TensorProduct.rid ℚ ℚ Forests).symm := by
  refine algHom_ext_trees (B := Forests ⊗[ℚ] ℚ) fun t => ?_
  cases t with
  | node cs =>
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, AlgEquiv.coe_algHom]
    rw [X_mk_node, comul_graftB, map_add, Algebra.TensorProduct.map_tmul, map_id_counit_lTensor_graftB]
    simp

/-- **The bialgebra of rooted forests** (Connes–Kreimer): the coproduct by admissible cuts and the counit. -/
noncomputable instance instBialgebraForests : Bialgebra ℚ Forests :=
  Bialgebra.ofAlgHom comul counit comul_coassoc rTensor_counit_comul lTensor_counit_comul

theorem coalgebra_comul_eq : (Coalgebra.comul : Forests →ₗ[ℚ] Forests ⊗[ℚ] Forests) = comul.toLinearMap := rfl

theorem coalgebra_counit_eq : (Coalgebra.counit : Forests →ₗ[ℚ] ℚ) = counit.toLinearMap := rfl

end Lightlike.FieldTheory.RootedTrees
