import Mathlib

/-!
# Components of a graph under the addition of one edge

For a relation `r` on a type and two elements `a, b`, `addEdge r a b` adds the edge `a — b`. Connectivity in the
new graph is connectivity in the old one, or a path through the new edge (`eqvGen_addEdge_iff`). On a finite type
the number of components (`Nat.card (Quot r)`) drops by one when `a` and `b` were in different components
(`natCard_quot_addEdge`) and is unchanged otherwise (`natCard_quot_addEdge_of_eqvGen`).

These are the counting steps behind the loop count of a strand word (`StrandGraph.lean`).

Beyond QU2: a general counting tool for components of graphs given by relations.
-/

namespace Lightlike.TemperleyLieb

open Relation

variable {α : Type*}

/-- The relation `r` with one more edge `a — b`. -/
def addEdge (r : α → α → Prop) (a b : α) : α → α → Prop := fun u v => r u v ∨ (u = a ∧ v = b)

/-- Old connectivity survives the new edge. -/
theorem eqvGen_addEdge_of {r : α → α → Prop} {a b u v : α} (h : EqvGen r u v) : EqvGen (addEdge r a b) u v := by
  induction h with
  | rel x y hxy => exact EqvGen.rel _ _ (Or.inl hxy)
  | refl x => exact EqvGen.refl x
  | symm x y _ ih => exact EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

/-- **Connectivity after adding an edge**: either connected before, or connected through the new edge. -/
theorem eqvGen_addEdge_iff {r : α → α → Prop} {a b u v : α} :
    EqvGen (addEdge r a b) u v ↔
      EqvGen r u v ∨ (EqvGen r u a ∧ EqvGen r b v) ∨ (EqvGen r u b ∧ EqvGen r a v) := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      rcases hxy with hxy | ⟨rfl, rfl⟩
      · exact Or.inl (EqvGen.rel _ _ hxy)
      · exact Or.inr (Or.inl ⟨EqvGen.refl _, EqvGen.refl _⟩)
    | refl x => exact Or.inl (EqvGen.refl x)
    | symm x y _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (EqvGen.symm _ _ h)
      · exact Or.inr (Or.inr ⟨EqvGen.symm _ _ h2, EqvGen.symm _ _ h1⟩)
      · exact Or.inr (Or.inl ⟨EqvGen.symm _ _ h2, EqvGen.symm _ _ h1⟩)
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih2 with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact Or.inl (EqvGen.trans _ _ _ h k)
      · exact Or.inr (Or.inl ⟨EqvGen.trans _ _ _ h k1, k2⟩)
      · exact Or.inr (Or.inr ⟨EqvGen.trans _ _ _ h k1, k2⟩)
      · exact Or.inr (Or.inl ⟨h1, EqvGen.trans _ _ _ h2 k⟩)
      · exact Or.inr (Or.inl ⟨h1, k2⟩)
      · exact Or.inl (EqvGen.trans _ _ _ h1 k2)
      · exact Or.inr (Or.inr ⟨h1, EqvGen.trans _ _ _ h2 k⟩)
      · exact Or.inl (EqvGen.trans _ _ _ h1 k2)
      · exact Or.inr (Or.inr ⟨h1, k2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact eqvGen_addEdge_of h
    · have hab : EqvGen (addEdge r a b) a b := EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
      exact EqvGen.trans _ _ _ (eqvGen_addEdge_of h1)
        (EqvGen.trans _ _ _ hab (eqvGen_addEdge_of h2))
    · have hab : EqvGen (addEdge r a b) b a := EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
      exact EqvGen.trans _ _ _ (eqvGen_addEdge_of h1)
        (EqvGen.trans _ _ _ hab (eqvGen_addEdge_of h2))

/-- An edge inside a component changes no connectivity. -/
theorem eqvGen_addEdge_iff_of_eqvGen {r : α → α → Prop} {a b u v : α} (hab : EqvGen r a b) :
    EqvGen (addEdge r a b) u v ↔ EqvGen r u v := by
  rw [eqvGen_addEdge_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h
    · exact EqvGen.trans _ _ _ h1 (EqvGen.trans _ _ _ hab h2)
    · exact EqvGen.trans _ _ _ h1 (EqvGen.trans _ _ _ (EqvGen.symm _ _ hab) h2)
  · exact Or.inl

/-- Two relations with the same connectivity have equivalent quotients. -/
def quotEquivOfEqvGen {r s : α → α → Prop} (H : ∀ u v, EqvGen r u v ↔ EqvGen s u v) : Quot r ≃ Quot s where
  toFun := Quot.lift (Quot.mk s) fun u v h => Quot.eqvGen_sound ((H u v).1 (EqvGen.rel _ _ h))
  invFun := Quot.lift (Quot.mk r) fun u v h => Quot.eqvGen_sound ((H u v).2 (EqvGen.rel _ _ h))
  left_inv := fun x => Quot.inductionOn x fun _ => rfl
  right_inv := fun x => Quot.inductionOn x fun _ => rfl

/-- An edge inside a component leaves the number of components unchanged. -/
theorem natCard_quot_addEdge_of_eqvGen {r : α → α → Prop} {a b : α} (hab : EqvGen r a b) :
    Nat.card (Quot (addEdge r a b)) = Nat.card (Quot r) :=
  Nat.card_congr (quotEquivOfEqvGen fun _ _ => eqvGen_addEdge_iff_of_eqvGen hab)

/-- The map from the old components to the new ones. -/
def quotAddEdgeMap (r : α → α → Prop) (a b : α) : Quot r → Quot (addEdge r a b) :=
  Quot.lift (Quot.mk _) fun _ _ h => Quot.sound (Or.inl h)

/-- **An edge between two components merges them**: the number of components drops by one. -/
theorem natCard_quot_addEdge [Finite α] {r : α → α → Prop} {a b : α} (hab : ¬ EqvGen r a b) :
    Nat.card (Quot (addEdge r a b)) + 1 = Nat.card (Quot r) := by
  classical
  let φ := quotAddEdgeMap r a b
  have hne : (Quot.mk r a : Quot r) ≠ Quot.mk r b := fun h => hab (Quot.eqvGen_exact h)
  have hbij : Function.Bijective (fun x : {x : Quot r // x ≠ Quot.mk r b} => φ x.1) := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      induction x using Quot.inductionOn with | h u => ?_
      induction y using Quot.inductionOn with | h v => ?_
      simp only [φ, quotAddEdgeMap] at hxy
      rcases eqvGen_addEdge_iff.1 (Quot.eqvGen_exact hxy) with h | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Quot.eqvGen_sound h)
      · exact absurd (Quot.eqvGen_sound (EqvGen.symm _ _ h2)) hy
      · exact absurd (Quot.eqvGen_sound h1) hx
    · intro z
      induction z using Quot.inductionOn with | h u => ?_
      by_cases hu : (Quot.mk r u : Quot r) = Quot.mk r b
      · refine ⟨⟨Quot.mk r a, hne⟩, ?_⟩
        simp only [φ, quotAddEdgeMap]
        refine Quot.eqvGen_sound (eqvGen_addEdge_iff.2 (Or.inr (Or.inl ⟨EqvGen.refl _, ?_⟩)))
        exact EqvGen.symm _ _ (Quot.eqvGen_exact hu)
      · exact ⟨⟨Quot.mk r u, hu⟩, rfl⟩
  have h1 := Nat.card_congr (Equiv.ofBijective _ hbij)
  have : Finite (Quot r) := Quot.finite r
  have h2 : Nat.card {x : Quot r // x ≠ Quot.mk r b} + 1 = Nat.card (Quot r) := by
    have := Fintype.ofFinite (Quot r)
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have : 0 < Fintype.card (Quot r) := Fintype.card_pos_iff.2 ⟨Quot.mk r b⟩
    omega
  rw [← h1]; exact h2

end Lightlike.TemperleyLieb
