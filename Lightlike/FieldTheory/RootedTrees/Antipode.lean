import Lightlike.FieldTheory.RootedTrees.Bialgebra
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The antipode of the Connes–Kreimer Hopf algebra

The antipode is the algebra map `S` with `S(t) = −μ((S ⊗ B₊) Δ(B₋ t))` on every tree, the recursion that solves
`μ (S ⊗ id) Δ = η ε` (`antipode_X_mk`). To make the recursion structural, `S` is defined together with
`Λ(t) = (S ⊗ id) Δ(t)` (`lamT`, `lamT_eq`). Both antipode identities hold on the trees (`mul_map_antipode_id_comul_X`,
`mul_map_id_antipode_comul_X`), and the algebra of rooted forests is a Hopf algebra over `ℚ` (`instHopfAlgebraForests`).
The right identity `μ (id ⊗ S) Δ = η ε` is proved with the coassociativity of `Δ`.

* `antipode_X_mk_eq_cuts`: the recursion by admissible cuts, `S(t) = −t − Σ_{C ≠ ∅, total} S(P^C(t)) R^C(t)`.

## References

* A. Connes, D. Kreimer, arXiv:hep-th/9808042, §2.
-/

namespace Lightlike.FieldTheory.RootedTrees

open PTree RTree MvPolynomial TensorProduct

local notation "μ" => Algebra.TensorProduct.lmul' (S := Forests) ℚ

mutual
/-- `Λ(t) = (S ⊗ id) Δ(t)`, computed together with the antipode: `Λ(t) = S(t) ⊗ 1 + (id ⊗ B₊)(∏_c Λ(c))` with
`S(t) = −μ((id ⊗ B₊)(∏_c Λ(c)))`. -/
noncomputable def lamT : PTree → Forests ⊗[ℚ] Forests
  | node cs => (-(μ (LinearMap.lTensor Forests graftB (lamL cs)))) ⊗ₜ[ℚ] (1 : Forests) +
      LinearMap.lTensor Forests graftB (lamL cs)
/-- The product of `Λ` over a list. -/
noncomputable def lamL : List PTree → Forests ⊗[ℚ] Forests
  | [] => 1
  | c :: cs => lamT c * lamL cs
end

theorem lamL_eq (cs : List PTree) : lamL cs = (cs.map lamT).prod := by
  induction cs with
  | nil => rw [lamL]; rfl
  | cons c cs ih => rw [lamL, ih]; rfl

/-- The antipode of a planar tree. -/
noncomputable def antiT : PTree → Forests
  | node cs => -(μ (LinearMap.lTensor Forests graftB ((cs.map lamT).prod)))

theorem lamT_node (cs : List PTree) :
    lamT (node cs) = antiT (node cs) ⊗ₜ[ℚ] (1 : Forests) + LinearMap.lTensor Forests graftB (cs.map lamT).prod := by
  rw [lamT, lamL_eq, antiT]

theorem lamT_antiT_step {t t' : PTree} (h : Step t t') : lamT t = lamT t' ∧ antiT t = antiT t' := by
  induction h with
  | perm hp =>
    have e := (hp.map lamT).prod_eq
    exact ⟨by rw [lamT_node, lamT_node, antiT, antiT, e], by rw [antiT, antiT, e]⟩
  | @child l₁ l₂ t t' hs ih =>
    have e : ((l₁ ++ t :: l₂).map lamT).prod = ((l₁ ++ t' :: l₂).map lamT).prod := by
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, ih.1]
    exact ⟨by rw [lamT_node, lamT_node, antiT, antiT, e], by rw [antiT, antiT, e]⟩

theorem lamT_antiT_eq_of_mk_eq {t t' : PTree} (h : mk t = mk t') : lamT t = lamT t' ∧ antiT t = antiT t' := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel a b hab => exact lamT_antiT_step hab
  | refl => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩

/-- **The antipode** of the algebra of rooted forests, an algebra map. -/
noncomputable def antipode : Forests →ₐ[ℚ] Forests := aeval fun τ => antiT (Quot.out τ)

theorem antipode_X_mk (t : PTree) : antipode (X (mk t)) = antiT t := by
  rw [antipode, aeval_X]
  exact (lamT_antiT_eq_of_mk_eq (mk_out (mk t))).2

/-- `(S ⊗ id) ∘ (id ⊗ B₊) = (id ⊗ B₊) ∘ (S ⊗ id)`. -/
theorem map_antipode_id_lTensor_graftB (y : Forests ⊗[ℚ] Forests) :
    Algebra.TensorProduct.map antipode (AlgHom.id ℚ Forests) (LinearMap.lTensor Forests graftB y) =
      LinearMap.lTensor Forests graftB (Algebra.TensorProduct.map antipode (AlgHom.id ℚ Forests) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u v => simp

/-- `Λ(t) = (S ⊗ id) Δ(t)`. -/
theorem lamT_eq (t : PTree) :
    lamT t = Algebra.TensorProduct.map antipode (AlgHom.id ℚ Forests) (comul (X (mk t))) := by
  induction t using PTree.ind with
  | h cs ih =>
    have hx : Algebra.TensorProduct.map antipode (AlgHom.id ℚ Forests) (comul (childForest cs)) =
        (cs.map lamT).prod := by
      rw [childForest, map_list_prod, map_list_prod, List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun c hc => (ih c hc).symm
    rw [lamT_node, X_mk_node, comul_graftB, map_add, Algebra.TensorProduct.map_tmul, ← X_mk_node, antipode_X_mk,
      map_antipode_id_lTensor_graftB, hx]
    simp

theorem map_antipode_comul_childForest (cs : List PTree) :
    Algebra.TensorProduct.map antipode (AlgHom.id ℚ Forests) (comul (childForest cs)) = (cs.map lamT).prod := by
  rw [childForest, map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun c _ => (lamT_eq c).symm

/-- **The antipode recursion**: `S(t) = −μ((S ⊗ B₊) Δ(B₋ t))`. -/
theorem antipode_X_mk_node (cs : List PTree) :
    antipode (X (mk (node cs))) =
      -μ (LinearMap.lTensor Forests graftB
        (Algebra.TensorProduct.map antipode (AlgHom.id ℚ Forests) (comul (childForest cs)))) := by
  rw [antipode_X_mk, antiT, map_antipode_comul_childForest]

/-- **The left antipode identity** on the trees: `μ (S ⊗ id) Δ t = 0 = ε(t)`. -/
theorem mul_map_antipode_id_comul_X (t : PTree) :
    μ (Algebra.TensorProduct.map antipode (AlgHom.id ℚ Forests) (comul (X (mk t)))) = 0 := by
  rw [← lamT_eq]
  cases t with
  | node cs =>
    rw [lamT_node, map_add, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, antiT, neg_add_cancel]

/-! ## The right antipode identity -/

/-- The linear map `b ⊗ c ↦ S(b) · B₊(c)`. -/
noncomputable def antiGraft : Forests ⊗[ℚ] Forests →ₗ[ℚ] Forests :=
  (μ).toLinearMap ∘ₗ LinearMap.lTensor Forests graftB ∘ₗ
    (Algebra.TensorProduct.map antipode (AlgHom.id ℚ Forests)).toLinearMap

theorem antiGraft_tmul (b c : Forests) : antiGraft (b ⊗ₜ[ℚ] c) = antipode b * graftB c := by
  simp [antiGraft]

/-- **The antipode recursion on all forests**: `S(B₊ y) = −μ((S ⊗ B₊) Δ y)`. -/
theorem antipode_graftB (y : Forests) : antipode (graftB y) = -antiGraft (comul y) := by
  have : (antipode.toLinearMap ∘ₗ graftB) = -(antiGraft ∘ₗ comul.toLinearMap) := by
    refine (MvPolynomial.basisMonomials RTree ℚ).ext fun s => ?_
    obtain ⟨cs, rfl⟩ := exists_list_monomial s
    simp only [MvPolynomial.coe_basisMonomials, LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply,
      AlgHom.toLinearMap_apply]
    rw [← prod_X_mk, graftB_prod_X, antipode_X_mk_node]
    rfl
  exact congrArg (fun f => f y) this

/-- The algebra map `μ ∘ (id ⊗ S) ∘ Δ`. -/
noncomputable def rightConv : Forests →ₐ[ℚ] Forests :=
  (μ).comp ((Algebra.TensorProduct.map (AlgHom.id ℚ Forests) antipode).comp comul)

/-- The trilinear map `a ⊗ (b ⊗ c) ↦ a · S(b) · B₊(c)`. -/
noncomputable def triMap : Forests ⊗[ℚ] (Forests ⊗[ℚ] Forests) →ₗ[ℚ] Forests :=
  (μ).toLinearMap ∘ₗ LinearMap.lTensor Forests antiGraft

theorem mul_map_id_antipode_lTensor_graftB (y : Forests ⊗[ℚ] Forests) :
    μ (Algebra.TensorProduct.map (AlgHom.id ℚ Forests) antipode (LinearMap.lTensor Forests graftB y)) =
      -triMap (Algebra.TensorProduct.map (AlgHom.id ℚ Forests) comul y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, neg_add]
  | tmul u v => simp [triMap, antipode_graftB]

theorem rightConv_mul_graftB (w : Forests ⊗[ℚ] Forests) (v : Forests) :
    μ (Algebra.TensorProduct.map (AlgHom.id ℚ Forests) antipode w) * graftB v =
      triMap (Algebra.TensorProduct.assoc ℚ ℚ ℚ Forests Forests Forests (w ⊗ₜ[ℚ] v)) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, ha, hb, add_tmul]
  | tmul a b => simp [triMap, antiGraft_tmul, mul_assoc]

theorem mul_lTensor_graftB_map_rightConv (y : Forests ⊗[ℚ] Forests) :
    μ (LinearMap.lTensor Forests graftB (Algebra.TensorProduct.map rightConv (AlgHom.id ℚ Forests) y)) =
      triMap (Algebra.TensorProduct.assoc ℚ ℚ ℚ Forests Forests Forests
        (Algebra.TensorProduct.map comul (AlgHom.id ℚ Forests) y)) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u v =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, LinearMap.lTensor_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul]
    exact rightConv_mul_graftB (comul u) v

theorem prod_one_tmul (l : List PTree) :
    (l.map fun c => (1 : Forests) ⊗ₜ[ℚ] (X (mk c) : Forests)).prod =
      (1 : Forests) ⊗ₜ[ℚ] (l.map fun c => (X (mk c) : Forests)).prod := by
  induction l with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons c l ih => rw [List.map_cons, List.prod_cons, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul]; simp

/-- **The right antipode identity** on the trees, together with `(R ⊗ id) Δ t = 1 ⊗ t` for `R = μ (id ⊗ S) Δ`. -/
theorem rightConv_X_mk (t : PTree) :
    rightConv (X (mk t)) = 0 ∧
      Algebra.TensorProduct.map rightConv (AlgHom.id ℚ Forests) (comul (X (mk t))) = 1 ⊗ₜ[ℚ] X (mk t) := by
  induction t using PTree.ind with
  | h cs ih =>
    have hx : Algebra.TensorProduct.map rightConv (AlgHom.id ℚ Forests) (comul (childForest cs)) =
        1 ⊗ₜ[ℚ] childForest cs := by
      rw [childForest, map_list_prod, map_list_prod, List.map_map, List.map_map]
      have : (cs.map fun c => (Algebra.TensorProduct.map rightConv (AlgHom.id ℚ Forests)) (comul (X (mk c)))) =
          cs.map fun c => (1 : Forests) ⊗ₜ[ℚ] (X (mk c) : Forests) :=
        List.map_congr_left fun c hc => (ih c hc).2
      simp only [Function.comp_def, this]
      exact prod_one_tmul cs
    have hcoassoc := congrArg (fun f => f (childForest cs)) comul_coassoc
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_algHom] at hcoassoc
    have hR : rightConv (X (mk (node cs))) = 0 := by
      rw [rightConv, AlgHom.comp_apply, AlgHom.comp_apply, X_mk_node, comul_graftB, map_add,
        Algebra.TensorProduct.map_tmul, map_add, map_one, Algebra.TensorProduct.lmul'_apply_tmul, mul_one,
        AlgHom.coe_id, id_eq, mul_map_id_antipode_lTensor_graftB, ← hcoassoc,
        ← mul_lTensor_graftB_map_rightConv, hx]
      simp
    refine ⟨hR, ?_⟩
    rw [X_mk_node, comul_graftB, map_add, Algebra.TensorProduct.map_tmul, ← X_mk_node, hR]
    have hl : ∀ y : Forests ⊗[ℚ] Forests,
        Algebra.TensorProduct.map rightConv (AlgHom.id ℚ Forests) (LinearMap.lTensor Forests graftB y) =
          LinearMap.lTensor Forests graftB (Algebra.TensorProduct.map rightConv (AlgHom.id ℚ Forests) y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul u v => simp
    rw [hl, hx]
    simp [X_mk_node]

/-! ## The Hopf algebra -/

theorem mul_map_id_antipode_comul_X (t : PTree) :
    μ (Algebra.TensorProduct.map (AlgHom.id ℚ Forests) antipode (comul (X (mk t)))) = 0 :=
  (rightConv_X_mk t).1

/-- **The antipode by admissible cuts**: `S(t) = −Σ_C S(P^C(t)) R^C(t)` over the admissible cuts other than the
total one; the empty cut contributes `S(1) t = t`, so this is `S(t) = −t − Σ_{C ≠ ∅, total} S(P^C(t)) R^C(t)`. -/
theorem antipode_X_mk_eq_cuts (cs : List PTree) :
    antipode (X (mk (node cs))) =
      -(((cutsT (node cs)).tail.map fun p => antipode p.1 * trunkVal p.2).sum) := by
  have h := mul_map_antipode_id_comul_X (node cs)
  rw [comul_X_mk_eq_sum_cuts, map_list_sum, map_list_sum, List.map_map, List.map_map] at h
  have hc : cutsT (node cs) = ((X (mk (node cs)) : Forests), (none : Option PTree)) :: (cutsT (node cs)).tail := by
    rw [cutsT]; rfl
  rw [hc, List.map_cons, List.sum_cons] at h
  simp only [Function.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
    Algebra.TensorProduct.lmul'_apply_tmul, trunkVal, mul_one] at h
  rw [eq_neg_iff_add_eq_zero, ← h]
  congr 2

/-- `μ ∘ (f ⊗ id)` as linear maps agrees with the algebra-map form. -/
theorem mul'_rTensor_eq (f : Forests →ₐ[ℚ] Forests) (y : Forests ⊗[ℚ] Forests) :
    LinearMap.mul' ℚ Forests (LinearMap.rTensor Forests f.toLinearMap y) =
      μ (Algebra.TensorProduct.map f (AlgHom.id ℚ Forests) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u v => simp

theorem mul'_lTensor_eq (f : Forests →ₐ[ℚ] Forests) (y : Forests ⊗[ℚ] Forests) :
    LinearMap.mul' ℚ Forests (LinearMap.lTensor Forests f.toLinearMap y) =
      μ (Algebra.TensorProduct.map (AlgHom.id ℚ Forests) f y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u v => simp

theorem unop_antipodeOp :
    (↑(MulOpposite.opLinearEquiv ℚ (M := Forests)).symm ∘ₗ
      ((AlgEquiv.toOpposite ℚ Forests).toAlgHom.comp antipode).toLinearMap) = antipode.toLinearMap := by
  ext a
  simp [AlgEquiv.toOpposite]

/-- **The Connes–Kreimer Hopf algebra of rooted forests** over `ℚ`, with the antipode `antipode`. -/
noncomputable instance instHopfAlgebraForests : HopfAlgebra ℚ Forests :=
  HopfAlgebra.ofAntipodeOfAdjoin ((AlgEquiv.toOpposite ℚ Forests).toAlgHom.comp antipode)
    (MvPolynomial.adjoin_range_X (R := ℚ) (σ := RTree))
    (by
      rintro _ ⟨τ, rfl⟩
      rw [unop_antipodeOp, ← mk_out τ]
      change LinearMap.mul' ℚ Forests (LinearMap.rTensor Forests antipode.toLinearMap (comul (X (mk (Quot.out τ))))) =
        Algebra.linearMap ℚ Forests (counit (X (mk (Quot.out τ))))
      rw [mul'_rTensor_eq, mul_map_antipode_id_comul_X, counit_X, map_zero])
    (by
      rintro _ ⟨τ, rfl⟩
      rw [unop_antipodeOp, ← mk_out τ]
      change LinearMap.mul' ℚ Forests (LinearMap.lTensor Forests antipode.toLinearMap (comul (X (mk (Quot.out τ))))) =
        Algebra.linearMap ℚ Forests (counit (X (mk (Quot.out τ))))
      rw [mul'_lTensor_eq, mul_map_id_antipode_comul_X, counit_X, map_zero])

theorem hopf_antipode_eq : (HopfAlgebra.antipode ℚ : Forests →ₗ[ℚ] Forests) = antipode.toLinearMap := by
  rw [← unop_antipodeOp]; rfl

end Lightlike.FieldTheory.RootedTrees
