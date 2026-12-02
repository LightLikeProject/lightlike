import Lightlike.FieldTheory.RootedTrees.Antipode
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-!
# The coproduct and the antipode of the rooted trees with at most three vertices

The rooted trees with at most three vertices are `t₁ = •`, `t₂` (a root with one child), `t₃₁` (the ladder: a root, a
child and a grandchild) and `t₃₂` (a root with two children), in the notation of Connes–Kreimer, arXiv:hep-th/9808042,
Fig. 1 (`x_{t31}` is built on `x_{t2}`, `x_{t32}` on `x_{t1} x_{t1}`). Their coproducts and antipodes:

* `Δ t₁ = t₁ ⊗ 1 + 1 ⊗ t₁`, `Δ t₂ = t₂ ⊗ 1 + 1 ⊗ t₂ + t₁ ⊗ t₁`,
  `Δ t₃₁ = t₃₁ ⊗ 1 + 1 ⊗ t₃₁ + t₁ ⊗ t₂ + t₂ ⊗ t₁`, `Δ t₃₂ = t₃₂ ⊗ 1 + 1 ⊗ t₃₂ + 2 t₁ ⊗ t₂ + t₁² ⊗ t₁`;
* `S t₁ = −t₁`, `S t₂ = −t₂ + t₁²`, `S t₃₁ = −t₃₁ + 2 t₁ t₂ − t₁³`, `S t₃₂ = −t₃₂ + 2 t₁ t₂ − t₁³`.

These are the values of Connes–Kreimer, arXiv:hep-th/9808042v1, Fig. 6 (the coproducts of `t₁, t₂, t₃₁, t₃₂`, p. 18)
and Fig. 7 (their antipodes, p. 21), read from the page images; the antipode values also follow from their recursion
(53). The printed check in the text (`comul_delta_three`): with `δ₁ = t₁`, `δ₂ = t₂`, `δ₃ = t₃₁ + t₃₂`, Connes–Kreimer §2 (after Fig. 7,
"in accordance with Eq.(10)") state `Δ(δ₁) = δ₁ ⊗ e + e ⊗ δ₁`, `Δ(δ₂) = δ₂ ⊗ e + e ⊗ δ₂ + δ₁ ⊗ δ₁` and
`Δ(δ₃) = δ₃ ⊗ e + e ⊗ δ₃ + 3 δ₁ ⊗ δ₂ + δ₂ ⊗ δ₁ + δ₁² ⊗ δ₁`, the same as eqs. (9)–(10) of their §1.
-/

namespace Lightlike.FieldTheory.RootedTrees

open PTree RTree MvPolynomial TensorProduct

/-- The one-vertex tree. -/
abbrev p₁ : PTree := node []
/-- The two-vertex tree. -/
abbrev p₂ : PTree := node [p₁]
/-- The ladder with three vertices. -/
abbrev p₃₁ : PTree := node [p₂]
/-- The root with two children. -/
abbrev p₃₂ : PTree := node [p₁, p₁]

/-- `t₁ = •` in the algebra of forests. -/
noncomputable abbrev t₁ : Forests := X (mk p₁)
/-- `t₂`. -/
noncomputable abbrev t₂ : Forests := X (mk p₂)
/-- `t₃₁`, the ladder. -/
noncomputable abbrev t₃₁ : Forests := X (mk p₃₁)
/-- `t₃₂`, the root with two children. -/
noncomputable abbrev t₃₂ : Forests := X (mk p₃₂)

theorem graftB_one : graftB 1 = t₁ := by simpa using graftB_prod_X []
theorem graftB_t₁ : graftB t₁ = t₂ := by simpa using graftB_prod_X [p₁]
theorem graftB_t₂ : graftB t₂ = t₃₁ := by simpa using graftB_prod_X [p₂]
theorem graftB_t₁_sq : graftB (t₁ * t₁) = t₃₂ := by simpa using graftB_prod_X [p₁, p₁]

theorem comul_t₁ : comul t₁ = t₁ ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] t₁ := by
  rw [comul_X_mk, deltaT_node]
  simp [Algebra.TensorProduct.one_def, graftB_one]

theorem comul_t₂ : comul t₂ = t₂ ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] t₂ + t₁ ⊗ₜ[ℚ] t₁ := by
  rw [comul_X_mk, deltaT_node, List.map_singleton, List.prod_singleton, ← comul_X_mk, comul_t₁]
  simp only [map_add, LinearMap.lTensor_tmul, graftB_one, graftB_t₁]
  abel

theorem comul_t₃₁ : comul t₃₁ = t₃₁ ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] t₃₁ + t₁ ⊗ₜ[ℚ] t₂ + t₂ ⊗ₜ[ℚ] t₁ := by
  rw [comul_X_mk, deltaT_node, List.map_singleton, List.prod_singleton, ← comul_X_mk, comul_t₂]
  simp only [map_add, LinearMap.lTensor_tmul, graftB_one, graftB_t₁, graftB_t₂]
  abel

theorem comul_t₃₂ : comul t₃₂ = t₃₂ ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] t₃₂ + t₁ ⊗ₜ[ℚ] t₂ + t₁ ⊗ₜ[ℚ] t₂ + (t₁ * t₁) ⊗ₜ[ℚ] t₁ := by
  rw [comul_X_mk, deltaT_node]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← comul_X_mk, comul_t₁]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, map_add,
    LinearMap.lTensor_tmul, graftB_one, graftB_t₁, graftB_t₁_sq]
  abel

/-- **The published coproduct of `δ₃ = t₃₁ + t₃₂`** (Connes–Kreimer §2, after Fig. 7; §1, eq. (10)). -/
theorem comul_delta_three :
    comul (t₃₁ + t₃₂) = (t₃₁ + t₃₂) ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] (t₃₁ + t₃₂) + (3 : ℚ) • (t₁ ⊗ₜ[ℚ] t₂) +
      t₂ ⊗ₜ[ℚ] t₁ + (t₁ * t₁) ⊗ₜ[ℚ] t₁ := by
  rw [map_add, comul_t₃₁, comul_t₃₂, add_tmul, tmul_add]
  module

theorem antipode_t₁ : antipode t₁ = -t₁ := by
  have h := mul_map_antipode_id_comul_X p₁
  rw [show (X (mk p₁) : Forests) = t₁ from rfl, comul_t₁] at h
  simp only [map_add, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one,
    Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul] at h
  linear_combination h

theorem antipode_t₂ : antipode t₂ = -t₂ + t₁ * t₁ := by
  have h := mul_map_antipode_id_comul_X p₂
  rw [show (X (mk p₂) : Forests) = t₂ from rfl, comul_t₂] at h
  simp only [map_add, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one,
    Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul, antipode_t₁] at h
  linear_combination h

theorem antipode_t₃₁ : antipode t₃₁ = -t₃₁ + 2 * t₁ * t₂ - t₁ * t₁ * t₁ := by
  have h := mul_map_antipode_id_comul_X p₃₁
  rw [show (X (mk p₃₁) : Forests) = t₃₁ from rfl, comul_t₃₁] at h
  simp only [map_add, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one,
    Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul, antipode_t₁, antipode_t₂] at h
  linear_combination h

theorem antipode_t₃₂ : antipode t₃₂ = -t₃₂ + 2 * t₁ * t₂ - t₁ * t₁ * t₁ := by
  have h := mul_map_antipode_id_comul_X p₃₂
  rw [show (X (mk p₃₂) : Forests) = t₃₂ from rfl, comul_t₃₂] at h
  simp only [map_add, map_mul, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one,
    Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul, antipode_t₁] at h
  linear_combination h

end Lightlike.FieldTheory.RootedTrees
