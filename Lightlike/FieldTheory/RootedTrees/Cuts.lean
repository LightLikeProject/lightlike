import Lightlike.FieldTheory.RootedTrees.Coproduct

/-!
# The coproduct by admissible cuts

An admissible cut of a rooted tree `t` is a set of edges, together possibly with the root, such that every path from
the root to a leaf meets it at most once. Cutting removes the pruned part `P^c(t)`, a forest, and leaves the trunk
`R^c(t)`, the part containing the root (empty when the root itself is cut). The cuts of `t = node(t₁, …, tₙ)` are,
recursively: the total cut (`P = t`, no trunk), or one choice for every child `tᵢ`, either the total cut of `tᵢ` (cut
the edge above `tᵢ`) or a cut of `tᵢ` that leaves a trunk; then `P` is the product of the pruned parts and the trunk is
the root with the trunks of the children (`cutsT`, `choices`).

* `comul_X_mk_eq_sum_cuts`: **the coproduct by admissible cuts**,
  `Δ t = Σ_{c admissible} P^c(t) ⊗ R^c(t)`, with `R^c(t) = 1` for the total cut. The sum contains the total cut
  `t ⊗ 1` and the empty cut `1 ⊗ t`.

## References

* A. Connes, D. Kreimer, arXiv:hep-th/9808042, §2: an admissible cut is "any assignment of elementary cuts to a
  rooted tree t such that any path from any vertex of the tree to the root has at most one elementary cut", with
  `R^C(t)` the tree containing the root and `P^C(t)` the monomial of the others (47); and eq. (51),
  `Δ(t) = e ⊗ t + t ⊗ e + Σ_{adm. cuts C of t} P^C(t) ⊗ R^C(t)`. In `cutsT` the two terms `e ⊗ t` and `t ⊗ e` are the
  empty cut and the total cut (`empty_mem_cutsT`, `total_mem_cutsT`).
-/

namespace Lightlike.FieldTheory.RootedTrees

open PTree RTree MvPolynomial TensorProduct

mutual
/-- The admissible cuts of a planar tree, as pairs (pruned forest, trunk); the trunk is `none` for the total cut. -/
noncomputable def cutsT : PTree → List (Forests × Option PTree)
  | node cs => ((X (mk (node cs)) : Forests), none) :: (choices cs).map fun pt => (pt.1, some (node pt.2))
/-- One cut for every tree of a list: the product of the pruned forests and the list of the trunks left. -/
noncomputable def choices : List PTree → List (Forests × List PTree)
  | [] => [(1, [])]
  | c :: cs => (cutsT c).flatMap fun a => (choices cs).map fun b => (a.1 * b.1, a.2.toList ++ b.2)
end

/-- The trunk as an element of the algebra of forests: `1` when there is none. -/
noncomputable def trunkVal : Option PTree → Forests
  | none => 1
  | some t => X (mk t)

theorem trunkVal_mul_prod (o : Option PTree) (ts : List PTree) :
    trunkVal o * (ts.map fun c => (X (mk c) : Forests)).prod =
      ((o.toList ++ ts).map fun c => (X (mk c) : Forests)).prod := by
  cases o <;> simp [trunkVal]

section ListSums

variable {α β γ R : Type*} [Semiring R]

theorem map_flatMap' (l : List α) (f : α → List β) (F : β → γ) :
    (l.flatMap f).map F = l.flatMap fun a => (f a).map F := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem mul_sum_map' (r : R) (m : List β) (g : β → R) :
    r * (m.map g).sum = (m.map fun b => r * g b).sum := by
  induction m with
  | nil => simp
  | cons b m ih => simp [mul_add, ih]

theorem sum_map_mul_sum_map (l : List α) (m : List β) (f : α → R) (g : β → R) :
    (l.map f).sum * (m.map g).sum = (l.flatMap fun a => m.map fun b => f a * g b).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, add_mul, ih, mul_sum_map', List.flatMap_cons, List.sum_append]

end ListSums

theorem prod_deltaT_eq_choices (cs : List PTree)
    (ih : ∀ c ∈ cs, deltaT c = ((cutsT c).map fun p => p.1 ⊗ₜ[ℚ] trunkVal p.2).sum) :
    (cs.map deltaT).prod =
      ((choices cs).map fun p => p.1 ⊗ₜ[ℚ] (p.2.map fun c => (X (mk c) : Forests)).prod).sum := by
  induction cs with
  | nil => simp [choices, Algebra.TensorProduct.one_def]
  | cons c cs ihl =>
    rw [List.map_cons, List.prod_cons, ihl fun d hd => ih d (List.mem_cons_of_mem _ hd), ih c (by simp),
      sum_map_mul_sum_map, choices, map_flatMap']
    congr 1
    refine List.flatMap_congr fun a _ => ?_
    rw [List.map_map]
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp_apply, Algebra.TensorProduct.tmul_mul_tmul, trunkVal_mul_prod]

/-- **The coproduct of a tree by admissible cuts**: `Δ t = Σ_c P^c(t) ⊗ R^c(t)` over the admissible cuts. -/
theorem deltaT_eq_sum_cuts (t : PTree) :
    deltaT t = ((cutsT t).map fun p => p.1 ⊗ₜ[ℚ] trunkVal p.2).sum := by
  induction t using PTree.ind with
  | h cs ih =>
    rw [deltaT_node, cutsT, List.map_cons, List.sum_cons, prod_deltaT_eq_choices cs ih, map_list_sum,
      List.map_map, List.map_map]
    congr 2
    refine List.map_congr_left fun p _ => ?_
    simp [trunkVal, graftB_prod_X]

/-- The total cut: the whole tree is pruned and no trunk is left, the term `t ⊗ 1`. -/
theorem total_mem_cutsT (cs : List PTree) : ((X (mk (node cs)) : Forests), (none : Option PTree)) ∈ cutsT (node cs) := by
  rw [cutsT]; exact List.mem_cons_self

/-- The empty cut: nothing is pruned and the trunk is the whole tree, the term `1 ⊗ t`. -/
theorem empty_mem_cutsT (t : PTree) : ((1 : Forests), some t) ∈ cutsT t := by
  induction t using PTree.ind with
  | h cs ih =>
    have hc : ∀ l : List PTree, (∀ c ∈ l, ((1 : Forests), some c) ∈ cutsT c) → ((1 : Forests), l) ∈ choices l := by
      intro l hl
      induction l with
      | nil => rw [choices]; exact List.mem_singleton_self _
      | cons c l ihl =>
        rw [choices, List.mem_flatMap]
        refine ⟨(1, some c), hl c List.mem_cons_self, List.mem_map.mpr ⟨(1, l), ihl fun d hd => hl d
          (List.mem_cons_of_mem _ hd), ?_⟩⟩
        simp
    rw [cutsT]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(1, cs), hc cs ih, rfl⟩)

/-- **The Connes–Kreimer coproduct of a rooted tree by admissible cuts.** -/
theorem comul_X_mk_eq_sum_cuts (t : PTree) :
    comul (X (mk t)) = ((cutsT t).map fun p => p.1 ⊗ₜ[ℚ] trunkVal p.2).sum := by
  rw [comul_X_mk, deltaT_eq_sum_cuts]

end Lightlike.FieldTheory.RootedTrees
