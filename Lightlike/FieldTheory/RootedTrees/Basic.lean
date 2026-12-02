import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Finsupp.Multiset

/-!
# Rooted trees and the algebra of rooted forests

A rooted tree is a root with a finite unordered family of rooted trees attached to it. We realise it as a planar tree
(`PTree`, the children in a list) taken up to reordering the children at any vertex: `RTree` is the quotient of
`PTree` by the relation `Step` (permute the children of the root, or apply a step inside one child). The algebra of
rooted forests over `ℚ` is the polynomial algebra `MvPolynomial RTree ℚ`: a forest is a monomial, the product of its
trees. Grafting a forest onto a new root, `B₊`, is the linear map `graftB` with `graftB (t₁ ⋯ tₙ) = node(t₁, …, tₙ)`
(`graftB_prod_X`).

## Main definitions

* `PTree`, `Step`, `RTree`, `RTree.mk`: planar trees and rooted (non-planar) trees.
* `Forests`: the algebra of rooted forests, `MvPolynomial RTree ℚ`.
* `graftB`: the grafting operator `B₊`.

## References

* A. Connes, D. Kreimer, *Hopf algebras, renormalization and noncommutative geometry*, Commun. Math. Phys. 199
  (1998) 203, arXiv:hep-th/9808042, §2: "the algebra of polynomials over Q in rooted trees", `B₋` (44) and `B₊` (45).
-/

namespace Lightlike.FieldTheory.RootedTrees

/-- A planar rooted tree: a root with an ordered list of planar rooted trees attached to it. -/
inductive PTree : Type
  | node : List PTree → PTree

namespace PTree

/-- Induction on planar trees, with the hypothesis for every child. -/
theorem ind {P : PTree → Prop} (h : ∀ cs : List PTree, (∀ c ∈ cs, P c) → P (node cs)) : ∀ t, P t
  | node cs => h cs fun c _ => ind h c

end PTree

open PTree

/-- One step of reordering: permute the children of the root, or reorder inside one child. -/
inductive Step : PTree → PTree → Prop
  | perm {l l' : List PTree} (h : l.Perm l') : Step (node l) (node l')
  | child {l₁ l₂ : List PTree} {t t' : PTree} (h : Step t t') :
      Step (node (l₁ ++ t :: l₂)) (node (l₁ ++ t' :: l₂))

/-- **A rooted tree**: a planar tree up to reordering the children at every vertex. -/
abbrev RTree : Type := Quot Step

namespace RTree

/-- The rooted tree of a planar tree. -/
def mk (t : PTree) : RTree := Quot.mk Step t

theorem mk_surjective : Function.Surjective mk := Quot.exists_rep

theorem mk_out (τ : RTree) : mk (Quot.out τ) = τ := Quot.out_eq τ

theorem mk_node_perm {l l' : List PTree} (h : l.Perm l') : mk (node l) = mk (node l') :=
  Quot.sound (Step.perm h)

/-- Reordering inside one child does not change the rooted tree. -/
theorem mk_node_child (l₁ l₂ : List PTree) {t t' : PTree} (h : mk t = mk t') :
    mk (node (l₁ ++ t :: l₂)) = mk (node (l₁ ++ t' :: l₂)) := by
  have h' := Quot.eqvGen_exact h
  apply Quot.eqvGen_sound
  clear h
  induction h' with
  | rel a b hab => exact Relation.EqvGen.rel _ _ (Step.child hab)
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Changing the children after a fixed prefix, each to one with the same rooted tree. -/
theorem mk_node_append_congr (pre : List PTree) {l l' : List PTree}
    (h : List.Forall₂ (fun a b => mk a = mk b) l l') : mk (node (pre ++ l)) = mk (node (pre ++ l')) := by
  induction h generalizing pre with
  | nil => rfl
  | @cons a b l l' hab _ ih =>
    rw [mk_node_child pre l hab]
    simpa using ih (pre ++ [b])

/-- The rooted tree of `node l` depends only on the rooted trees of the children. -/
theorem mk_node_congr {l l' : List PTree} (h : List.Forall₂ (fun a b => mk a = mk b) l l') :
    mk (node l) = mk (node l') := by
  simpa using mk_node_append_congr [] h

end RTree

open RTree MvPolynomial

/-- **The algebra of rooted forests** over `ℚ`: polynomials in the rooted trees; a forest is a monomial. -/
abbrev Forests : Type := MvPolynomial RTree ℚ

/-- The rooted tree obtained by grafting the forest `s` (a multiset of trees) onto a new root. -/
noncomputable def graftTree (s : RTree →₀ ℕ) : RTree :=
  mk (node ((Finsupp.toMultiset s).toList.map Quot.out))

/-- **Grafting** `B₊`: the linear map sending the forest `t₁ ⋯ tₙ` to the tree with root children `t₁, …, tₙ`. -/
noncomputable def graftB : Forests →ₗ[ℚ] Forests :=
  (MvPolynomial.basisMonomials RTree ℚ).constr ℚ fun s => (X (graftTree s) : Forests)

theorem graftB_monomial (s : RTree →₀ ℕ) : graftB (monomial s 1) = X (graftTree s) := by
  have := (MvPolynomial.basisMonomials RTree ℚ).constr_basis ℚ (fun s => (X (graftTree s) : Forests)) s
  simpa [graftB, MvPolynomial.coe_basisMonomials] using this

/-- The product of the trees of a list of planar trees, as a monomial. -/
theorem prod_X_mk (cs : List PTree) :
    (cs.map fun c => (X (mk c) : Forests)).prod = monomial (cs.map fun c => Finsupp.single (mk c) 1).sum 1 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, X, monomial_mul_monomial, one_mul]

theorem graftTree_sum_single (cs : List PTree) :
    graftTree (cs.map fun c => Finsupp.single (mk c) 1).sum = mk (node cs) := by
  unfold graftTree
  have hms : Finsupp.toMultiset (cs.map fun c => Finsupp.single (mk c) 1).sum = (cs.map mk : Multiset RTree) := by
    induction cs with
    | nil => simp
    | cons c cs ih => simp [ih]
  rw [hms]
  have hp : ((cs.map mk : Multiset RTree).toList).Perm (cs.map mk) :=
    Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  rw [mk_node_perm (hp.map Quot.out)]
  simp only [List.map_map]
  apply mk_node_congr
  rw [List.forall₂_map_left_iff]
  exact List.forall₂_same.mpr fun c _ => mk_out (mk c)

/-- **Grafting a list of trees**: `B₊(t₁ ⋯ tₙ) = node(t₁, …, tₙ)`. -/
theorem graftB_prod_X (cs : List PTree) :
    graftB (cs.map fun c => (X (mk c) : Forests)).prod = X (mk (node cs)) := by
  rw [prod_X_mk, graftB_monomial, graftTree_sum_single]

/-- Every forest monomial is the product of the trees of a list of planar trees. -/
theorem exists_list_monomial (s : RTree →₀ ℕ) :
    ∃ cs : List PTree, (cs.map fun c => Finsupp.single (mk c) 1).sum = s := by
  classical
  refine ⟨(Finsupp.toMultiset s).toList.map Quot.out, ?_⟩
  have hf : ((fun c => Finsupp.single (mk c) 1) ∘ Quot.out : RTree → RTree →₀ ℕ) = fun τ => Finsupp.single τ 1 :=
    funext fun τ => by simp [mk_out]
  rw [List.map_map, hf]
  have hl : ∀ l : List RTree, Finsupp.toMultiset (l.map fun τ => Finsupp.single τ 1).sum = (l : Multiset RTree) := by
    intro l
    induction l with
    | nil => simp
    | cons τ l ih => simp [ih]
  have key := hl (Finsupp.toMultiset s).toList
  rw [Multiset.coe_toList] at key
  calc _ = Multiset.toFinsupp (Finsupp.toMultiset _) := (Finsupp.toMultiset_toFinsupp _).symm
    _ = Multiset.toFinsupp (Finsupp.toMultiset s) := congrArg _ key
    _ = s := Finsupp.toMultiset_toFinsupp s

end Lightlike.FieldTheory.RootedTrees
