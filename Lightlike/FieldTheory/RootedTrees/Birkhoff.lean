import Lightlike.FieldTheory.RootedTrees.Antipode
import Mathlib.Tactic.LinearCombination

/-!
# Rota–Baxter projections and the twisted antipode

A **Rota–Baxter projection** on a commutative `ℚ`-algebra `A` is a linear map `T` with `T ∘ T = T` and
`T(xy) + T(x) T(y) = T(T(x) y + x T(y))` (`RotaBaxterProj`); its image and the image of `1 − T` are closed under
multiplication (`RotaBaxterProj.mul_mem_range`, `RotaBaxterProj.mul_mem_range_compl`).

For a character `φ : Forests →ₐ[ℚ] A` the **twisted antipode** `φ₋` (`counterChar`) is the algebra map with
`φ₋(t) = −T(φ̄(t))` on every tree, where `φ̄(t) = φ(t) + Σ_C φ₋(P^C(t)) φ(R^C(t))` over the proper admissible cuts is
the Bogoliubov preparation; `φ₊ = φ₋ * φ` (`renormChar`) is their convolution, and `φ̄ = φ₊ − φ₋`
(`prepMap_X_mk`). As for the antipode, `φ₋` is computed together with `(φ₋ ⊗ id) Δ` to make the recursion structural.

## References

* A. Connes, D. Kreimer, *Renormalization in quantum field theory and the Riemann–Hilbert problem I*,
  arXiv:hep-th/9912092, eqs. (21)–(29) and (48).
-/

namespace Lightlike.FieldTheory.RootedTrees

open PTree RTree MvPolynomial TensorProduct

/-- **A Rota–Baxter projection** (of weight `−1`): `T ∘ T = T` and `T(xy) + T(x) T(y) = T(T(x) y + x T(y))`. -/
structure RotaBaxterProj (A : Type*) [CommRing A] [Algebra ℚ A] where
  /-- The projection. -/
  T : A →ₗ[ℚ] A
  idem : ∀ a, T (T a) = T a
  rb : ∀ x y, T (x * y) + T x * T y = T (T x * y + x * T y)

namespace RotaBaxterProj

variable {A : Type*} [CommRing A] [Algebra ℚ A] (R : RotaBaxterProj A)

/-- The image of `T` is closed under multiplication. -/
theorem mul_mem_range {a b : A} (ha : a ∈ LinearMap.range R.T) (hb : b ∈ LinearMap.range R.T) :
    a * b ∈ LinearMap.range R.T := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  refine ⟨R.T x * y + x * R.T y - x * y, ?_⟩
  rw [map_sub, ← R.rb x y]
  ring

/-- The image of `1 − T` is closed under multiplication. -/
theorem mul_mem_range_compl {a b : A} (ha : a ∈ LinearMap.range (LinearMap.id - R.T))
    (hb : b ∈ LinearMap.range (LinearMap.id - R.T)) : a * b ∈ LinearMap.range (LinearMap.id - R.T) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  refine ⟨x * y - R.T x * y - x * R.T y, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  have := R.rb x y
  rw [map_add] at this
  linear_combination (-1 : A) * this

theorem T_mem_range (a : A) : R.T a ∈ LinearMap.range R.T := ⟨a, rfl⟩

/-- `T` is the identity on its image. -/
theorem T_of_mem_range {a : A} (ha : a ∈ LinearMap.range R.T) : R.T a = a := by
  obtain ⟨x, rfl⟩ := ha; exact R.idem x

/-- `T` vanishes on the image of `1 − T`. -/
theorem T_of_mem_range_compl {a : A} (ha : a ∈ LinearMap.range (LinearMap.id - R.T)) : R.T a = 0 := by
  obtain ⟨x, rfl⟩ := ha
  simp [R.idem]

end RotaBaxterProj

variable {A : Type*} [CommRing A] [Algebra ℚ A]

section Recursion

variable (T : A →ₗ[ℚ] A) (φ : Forests →ₐ[ℚ] A)

/-- `μ_A ∘ (id ⊗ φ) : A ⊗ Forests → A`. -/
noncomputable abbrev evalR : A ⊗[ℚ] Forests →ₐ[ℚ] A := Algebra.TensorProduct.productMap (AlgHom.id ℚ A) φ

mutual
/-- `Λ(t) = (φ₋ ⊗ id) Δ(t) = φ₋(t) ⊗ 1 + (id ⊗ B₊)(∏_c Λ(c))`, with `φ₋(t) = −T(μ (id ⊗ φ B₊)(∏_c Λ(c)))`. -/
noncomputable def lamC : PTree → A ⊗[ℚ] Forests
  | node cs => (-T (evalR φ (LinearMap.lTensor A graftB (lamCL cs)))) ⊗ₜ[ℚ] (1 : Forests) +
      LinearMap.lTensor A graftB (lamCL cs)
/-- The product of `Λ` over a list. -/
noncomputable def lamCL : List PTree → A ⊗[ℚ] Forests
  | [] => 1
  | c :: cs => lamC c * lamCL cs
end

theorem lamCL_eq (cs : List PTree) : lamCL T φ cs = (cs.map (lamC T φ)).prod := by
  induction cs with
  | nil => rw [lamCL]; rfl
  | cons c cs ih => rw [lamCL, ih]; rfl

/-- The Bogoliubov preparation of a planar tree, `φ̄(t) = μ (id ⊗ φ B₊)(∏_c (φ₋ ⊗ id) Δ c)`. -/
noncomputable def prepT : PTree → A
  | node cs => evalR φ (LinearMap.lTensor A graftB ((cs.map (lamC T φ)).prod))

theorem lamC_node (cs : List PTree) :
    lamC T φ (node cs) = (-T (prepT T φ (node cs))) ⊗ₜ[ℚ] (1 : Forests) +
      LinearMap.lTensor A graftB ((cs.map (lamC T φ)).prod) := by
  rw [lamC, lamCL_eq, prepT]

theorem lamC_prepT_step {t t' : PTree} (h : Step t t') :
    lamC T φ t = lamC T φ t' ∧ prepT T φ t = prepT T φ t' := by
  induction h with
  | perm hp =>
    have e := (hp.map (lamC T φ)).prod_eq
    exact ⟨by rw [lamC_node, lamC_node, prepT, prepT, e], by rw [prepT, prepT, e]⟩
  | @child l₁ l₂ t t' hs ih =>
    have e : ((l₁ ++ t :: l₂).map (lamC T φ)).prod = ((l₁ ++ t' :: l₂).map (lamC T φ)).prod := by
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, ih.1]
    exact ⟨by rw [lamC_node, lamC_node, prepT, prepT, e], by rw [prepT, prepT, e]⟩

theorem lamC_prepT_eq_of_mk_eq {t t' : PTree} (h : mk t = mk t') :
    lamC T φ t = lamC T φ t' ∧ prepT T φ t = prepT T φ t' := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel a b hab => exact lamC_prepT_step T φ hab
  | refl => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩

/-- **The twisted antipode** `φ₋` (the counterterm character): the algebra map with `φ₋(t) = −T(φ̄(t))` on trees. -/
noncomputable def counterChar : Forests →ₐ[ℚ] A := aeval fun τ => -T (prepT T φ (Quot.out τ))

theorem counterChar_X_mk (t : PTree) : counterChar T φ (X (mk t)) = -T (prepT T φ t) := by
  rw [counterChar, aeval_X, (lamC_prepT_eq_of_mk_eq T φ (mk_out (mk t))).2]

/-- `(φ₋ ⊗ id) ∘ (id ⊗ B₊) = (id ⊗ B₊) ∘ (φ₋ ⊗ id)`. -/
theorem map_counter_id_lTensor_graftB (y : Forests ⊗[ℚ] Forests) :
    Algebra.TensorProduct.map (counterChar T φ) (AlgHom.id ℚ Forests) (LinearMap.lTensor Forests graftB y) =
      LinearMap.lTensor A graftB (Algebra.TensorProduct.map (counterChar T φ) (AlgHom.id ℚ Forests) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u v => simp

/-- `Λ(t) = (φ₋ ⊗ id) Δ(t)`. -/
theorem lamC_eq (t : PTree) :
    lamC T φ t = Algebra.TensorProduct.map (counterChar T φ) (AlgHom.id ℚ Forests) (comul (X (mk t))) := by
  induction t using PTree.ind with
  | h cs ih =>
    have hx : Algebra.TensorProduct.map (counterChar T φ) (AlgHom.id ℚ Forests) (comul (childForest cs)) =
        (cs.map (lamC T φ)).prod := by
      rw [childForest, map_list_prod, map_list_prod, List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun c hc => (ih c hc).symm
    rw [lamC_node, X_mk_node, comul_graftB, map_add, Algebra.TensorProduct.map_tmul, ← X_mk_node,
      counterChar_X_mk, map_counter_id_lTensor_graftB, hx]
    simp

/-- **The renormalized character** `φ₊ = φ₋ * φ = μ_A ∘ (φ₋ ⊗ φ) ∘ Δ`. -/
noncomputable def renormChar : Forests →ₐ[ℚ] A :=
  (Algebra.TensorProduct.productMap (counterChar T φ) φ).comp comul

/-- **The Bogoliubov preparation** `φ̄ = φ₊ − φ₋`. -/
noncomputable def prepMap : Forests →ₗ[ℚ] A := (renormChar T φ).toLinearMap - (counterChar T φ).toLinearMap

theorem productMap_eq_evalR_map (y : Forests ⊗[ℚ] Forests) :
    Algebra.TensorProduct.productMap (counterChar T φ) φ y =
      evalR φ (Algebra.TensorProduct.map (counterChar T φ) (AlgHom.id ℚ Forests) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u v => simp

/-- On a tree, the preparation is the recursion: `φ̄(t) = prepT t`. -/
theorem prepMap_X_mk (t : PTree) : prepMap T φ (X (mk t)) = prepT T φ t := by
  cases t with
  | node cs =>
    simp only [prepMap, LinearMap.sub_apply, AlgHom.toLinearMap_apply, renormChar, AlgHom.coe_comp,
      Function.comp_apply, productMap_eq_evalR_map, ← lamC_eq, lamC_node, map_add, counterChar_X_mk]
    simp [prepT]

/-- **The counterterm on trees**: `φ₋(t) = −T(φ̄(t))`. -/
theorem counterChar_X_mk_eq (t : PTree) : counterChar T φ (X (mk t)) = -T (prepMap T φ (X (mk t))) := by
  rw [counterChar_X_mk, prepMap_X_mk]

/-- **The Bogoliubov preparation by admissible cuts**: `φ̄(t) = Σ_C φ₋(P^C(t)) φ(R^C(t))` over the admissible cuts
other than the total one; the empty cut gives `φ(t)`, so this is `φ̄(t) = φ(t) + Σ_{C ≠ ∅, total} φ₋(P^C) φ(R^C)`. -/
theorem prepMap_X_mk_eq_cuts (cs : List PTree) :
    prepMap T φ (X (mk (node cs))) =
      ((cutsT (node cs)).tail.map fun p => counterChar T φ p.1 * φ (trunkVal p.2)).sum := by
  have hc : cutsT (node cs) = ((X (mk (node cs)) : Forests), (none : Option PTree)) :: (cutsT (node cs)).tail := by
    rw [cutsT]; rfl
  simp only [prepMap, LinearMap.sub_apply, AlgHom.toLinearMap_apply, renormChar, AlgHom.coe_comp,
    Function.comp_apply, comul_X_mk_eq_sum_cuts, map_list_sum, List.map_map]
  rw [hc, List.map_cons, List.sum_cons]
  simp only [Function.comp_apply, Algebra.TensorProduct.productMap_apply_tmul, trunkVal, map_one, mul_one,
    add_sub_cancel_left]
  congr 1

end Recursion

/-! ## The algebraic Birkhoff decomposition -/

section Birkhoff

open WithConv

variable (R : RotaBaxterProj A) (φ : Forests →ₐ[ℚ] A)

/-- An algebra map out of the forests whose values on trees lie in a multiplicatively closed submodule `M` sends every
`x` to `ε(x) · 1 + M`. -/
theorem sub_counit_mem_of_trees (f : Forests →ₐ[ℚ] A) (M : Submodule ℚ A)
    (hmul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) (htree : ∀ t : PTree, f (X (mk t)) ∈ M) (x : Forests) :
    f x - algebraMap ℚ A (counit x) ∈ M := by
  induction x using MvPolynomial.induction_on with
  | C a => simp [counit, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    have := M.add_mem hp hq
    simpa [map_add, add_sub_add_comm] using this
  | mul_X p τ hp =>
    have hτ : f (X τ) ∈ M := by rw [← mk_out τ]; exact htree _
    have e : f (p * X τ) - algebraMap ℚ A (counit (p * X τ)) =
        (f p - algebraMap ℚ A (counit p)) * f (X τ) + counit p • f (X τ) := by
      rw [map_mul, map_mul, counit_X, mul_zero, map_zero, sub_zero, Algebra.smul_def]
      ring
    rw [e]
    exact M.add_mem (hmul _ hp _ hτ) (M.smul_mem _ hτ)

theorem counterChar_X_mk_mem (t : PTree) : counterChar R.T φ (X (mk t)) ∈ LinearMap.range R.T := by
  rw [counterChar_X_mk]
  exact (LinearMap.range R.T).neg_mem (R.T_mem_range _)

theorem renormChar_X_mk_eq (t : PTree) :
    renormChar R.T φ (X (mk t)) = prepMap R.T φ (X (mk t)) - R.T (prepMap R.T φ (X (mk t))) := by
  have h : renormChar R.T φ (X (mk t)) = prepMap R.T φ (X (mk t)) + counterChar R.T φ (X (mk t)) := by
    simp [prepMap]
  rw [h, counterChar_X_mk_eq, sub_eq_add_neg]

/-- **`φ₋` takes values in `T(A)`** on `ker ε` (and `ε(x) + T(A)` in general). -/
theorem counterChar_sub_mem (x : Forests) :
    counterChar R.T φ x - algebraMap ℚ A (counit x) ∈ LinearMap.range R.T :=
  sub_counit_mem_of_trees _ _ (fun _ ha _ hb => R.mul_mem_range ha hb) (counterChar_X_mk_mem R φ) x

/-- **`φ₊` takes values in `(1 − T)(A)`** on `ker ε` (and `ε(x) + (1 − T)(A)` in general). -/
theorem renormChar_sub_mem (x : Forests) :
    renormChar R.T φ x - algebraMap ℚ A (counit x) ∈ LinearMap.range (LinearMap.id - R.T) :=
  sub_counit_mem_of_trees _ _ (fun _ ha _ hb => R.mul_mem_range_compl ha hb)
    (fun t => ⟨prepMap R.T φ (X (mk t)), by rw [renormChar_X_mk_eq]; rfl⟩) x

/-- **The counterterm on all of `ker ε`**: `φ₋(x) = −T(φ̄(x))`, and `φ₊(x) = (1 − T)(φ̄(x))`. -/
theorem counterChar_eq_neg_T_prep {x : Forests} (hx : counit x = 0) :
    counterChar R.T φ x = -R.T (prepMap R.T φ x) ∧
      renormChar R.T φ x = prepMap R.T φ x - R.T (prepMap R.T φ x) := by
  have hm := counterChar_sub_mem R φ x
  have hp := renormChar_sub_mem R φ x
  rw [hx, map_zero, sub_zero] at hm hp
  have h1 := R.T_of_mem_range hm
  have h2 := R.T_of_mem_range_compl hp
  simp only [prepMap, LinearMap.sub_apply, AlgHom.toLinearMap_apply, map_sub, h1, h2]
  constructor <;> abel

/-- `φ₊ = φ₋ * φ` in the convolution monoid of algebra maps. -/
theorem toConv_renormChar : toConv (renormChar R.T φ) = toConv (counterChar R.T φ) * toConv φ := by
  rw [AlgHom.convMul_def]
  congr 1
  refine AlgHom.ext fun x => ?_
  simp only [renormChar, AlgHom.coe_comp, Function.comp_apply, Bialgebra.comulAlgHom_apply]
  change _ = Algebra.TensorProduct.lmul' ℚ (Algebra.TensorProduct.map (counterChar R.T φ) φ (comul x))
  induction comul x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u v => simp

/-- `μ ∘ (S ⊗ id) ∘ Δ = η ∘ ε` as algebra maps. -/
theorem antipode_convMul_id :
    toConv antipode * toConv (AlgHom.id ℚ Forests) = (1 : WithConv (Forests →ₐ[ℚ] Forests)) := by
  rw [AlgHom.convMul_def, AlgHom.convOne_def]
  congr 1
  refine algHom_ext_trees (B := Forests) fun t => ?_
  simp only [AlgHom.coe_comp, Function.comp_apply, Bialgebra.comulAlgHom_apply, Algebra.ofId_apply,
    Bialgebra.counitAlgHom_apply]
  have := mul_map_antipode_id_comul_X t
  rw [show (Coalgebra.counit (X (mk t)) : ℚ) = counit (X (mk t)) from rfl, counit_X, map_zero]
  exact this

/-- `μ ∘ (id ⊗ S) ∘ Δ = η ∘ ε` as algebra maps. -/
theorem id_convMul_antipode :
    toConv (AlgHom.id ℚ Forests) * toConv antipode = (1 : WithConv (Forests →ₐ[ℚ] Forests)) := by
  rw [AlgHom.convMul_def, AlgHom.convOne_def]
  congr 1
  refine algHom_ext_trees (B := Forests) fun t => ?_
  simp only [AlgHom.coe_comp, Function.comp_apply, Bialgebra.comulAlgHom_apply, Algebra.ofId_apply,
    Bialgebra.counitAlgHom_apply]
  have := mul_map_id_antipode_comul_X t
  rw [show (Coalgebra.counit (X (mk t)) : ℚ) = counit (X (mk t)) from rfl, counit_X, map_zero]
  exact this

/-- A character `ψ` has the convolution inverse `ψ ∘ S`. -/
theorem comp_antipode_convMul (ψ : Forests →ₐ[ℚ] A) :
    toConv (ψ.comp antipode) * toConv ψ = 1 ∧ toConv ψ * toConv (ψ.comp antipode) = 1 := by
  have h1 := AlgHom.comp_convMul_distrib ψ (toConv antipode) (toConv (AlgHom.id ℚ Forests))
  have h2 := AlgHom.comp_convMul_distrib ψ (toConv (AlgHom.id ℚ Forests)) (toConv antipode)
  rw [antipode_convMul_id] at h1
  rw [id_convMul_antipode] at h2
  simp only [ofConv_toConv, AlgHom.comp_id] at h1 h2
  constructor
  · rw [← toConv_ofConv (toConv (ψ.comp antipode) * toConv ψ), ← h1]
    rw [AlgHom.convOne_def]
    congr 1
    ext τ
    simp [AlgHom.convOne_def]
  · rw [← toConv_ofConv (toConv ψ * toConv (ψ.comp antipode)), ← h2]
    rw [AlgHom.convOne_def]
    congr 1
    ext τ
    simp [AlgHom.convOne_def]

/-- **The algebraic Birkhoff decomposition** (Connes–Kreimer): for a Rota–Baxter projection `T` on a commutative
`ℚ`-algebra `A` and every character `φ`, `φ = φ₋^{*−1} * φ₊`, where `φ₋` is the character with `φ₋ = −T(φ̄)` on `ker ε`
(the recursion of the counterterm), `φ₋^{*−1} = φ₋ ∘ S` is its convolution inverse, and `φ₊ = (1 − T)(φ̄)` on `ker ε`;
`φ₋` takes values in `T(A)` and `φ₊` in `(1 − T)(A)` on `ker ε`. -/
theorem birkhoff_decomposition :
    toConv φ = toConv ((counterChar R.T φ).comp antipode) * toConv (renormChar R.T φ) ∧
      toConv ((counterChar R.T φ).comp antipode) * toConv (counterChar R.T φ) = 1 ∧
      toConv (counterChar R.T φ) * toConv ((counterChar R.T φ).comp antipode) = 1 ∧
      (∀ x, counit x = 0 → counterChar R.T φ x = -R.T (prepMap R.T φ x) ∧
        renormChar R.T φ x = prepMap R.T φ x - R.T (prepMap R.T φ x)) ∧
      (∀ x, counit x = 0 → counterChar R.T φ x ∈ LinearMap.range R.T ∧
        renormChar R.T φ x ∈ LinearMap.range (LinearMap.id - R.T)) := by
  obtain ⟨hl, hr⟩ := comp_antipode_convMul (counterChar R.T φ)
  refine ⟨?_, hl, hr, fun x hx => counterChar_eq_neg_T_prep R φ hx, fun x hx => ?_⟩
  · rw [toConv_renormChar, ← mul_assoc, hl, one_mul]
  · have hm := counterChar_sub_mem R φ x
    have hp := renormChar_sub_mem R φ x
    rw [hx, map_zero, sub_zero] at hm hp
    exact ⟨hm, hp⟩

end Birkhoff

end Lightlike.FieldTheory.RootedTrees
