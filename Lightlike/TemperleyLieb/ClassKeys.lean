import Mathlib
import Lightlike.TemperleyLieb.MarkedComponents

/-!
# Connectivity of a growing graph tracked by class keys

A graph is grown edge by edge. For a set of watched vertices `R`, a key function `k` describes connectivity among
them: two watched vertices are connected exactly when their keys agree (`KeyRep`). Adding an edge between two
watched vertices merges their classes, which is renaming one key to the other (`KeyRep.addEdge`); a new isolated
vertex with a fresh key can be watched (`KeyRep.insert`); and watching fewer vertices keeps the description
(`KeyRep.mono`). Adding an edge changes the number of components without a marked vertex according to whether
the two merged components had one (`unmarked_addEdge`).

Beyond QU2: a union-find style invariant for any inductive construction of a graph, used here to read the wiring of a
word with boxes from a run over its letters.
-/

namespace Lightlike.TemperleyLieb

open Relation

variable {α κ : Type*}

/-- Among the watched vertices `R`, two are connected exactly when their keys agree. -/
def KeyRep (r : α → α → Prop) (R : α → Prop) (k : α → κ) : Prop :=
  ∀ u v, R u → R v → (EqvGen r u v ↔ k u = k v)

/-- Renaming the key `x` to `y`. -/
def ren [DecidableEq κ] (x y : κ) (z : κ) : κ := if z = x then y else z

/-- Watching fewer vertices, or changing keys off the watched ones, keeps the description. -/
lemma KeyRep.mono {r : α → α → Prop} {R R' : α → Prop} {k k' : α → κ} (h : KeyRep r R k)
    (hR : ∀ u, R' u → R u) (hk : ∀ u, R' u → k' u = k u) : KeyRep r R' k' := fun u v hu hv => by
  rw [hk u hu, hk v hv]; exact h u v (hR u hu) (hR v hv)

/-- The same connectivity gives the same description. -/
lemma KeyRep.congr {r s : α → α → Prop} {R : α → Prop} {k : α → κ} (h : KeyRep r R k)
    (hrs : ∀ u v, EqvGen r u v ↔ EqvGen s u v) : KeyRep s R k := fun u v hu hv => by
  rw [← hrs]; exact h u v hu hv

/-- **An edge between two watched vertices** merges their classes: rename the key of one end to the key of the
other. -/
theorem KeyRep.addEdge [DecidableEq κ] {r : α → α → Prop} {R : α → Prop} {k : α → κ} (h : KeyRep r R k)
    {a b : α} (ha : R a) (hb : R b) :
    KeyRep (Lightlike.TemperleyLieb.addEdge r a b) R (ren (k b) (k a) ∘ k) := by
  intro u v hu hv
  rw [eqvGen_addEdge_iff, h u v hu hv, h u a hu ha, h b v hb hv, h u b hu hb, h a v ha hv]
  simp only [Function.comp, ren]
  by_cases h1 : k u = k b <;> by_cases h2 : k v = k b <;> simp only [h1, h2, ↓reduceIte] <;>
    constructor <;> intro H <;> simp_all <;> tauto

/-- The same, renaming the key of the other end. -/
theorem KeyRep.addEdge' [DecidableEq κ] {r : α → α → Prop} {R : α → Prop} {k : α → κ} (h : KeyRep r R k)
    {a b : α} (ha : R a) (hb : R b) :
    KeyRep (Lightlike.TemperleyLieb.addEdge r a b) R (ren (k a) (k b) ∘ k) := by
  intro u v hu hv
  rw [eqvGen_addEdge_iff, h u v hu hv, h u a hu ha, h b v hb hv, h u b hu hb, h a v ha hv]
  simp only [Function.comp, ren]
  by_cases h1 : k u = k a <;> by_cases h2 : k v = k a <;> simp only [h1, h2, ↓reduceIte] <;>
    constructor <;> intro H <;> simp_all <;> tauto

/-- **A new isolated vertex with a fresh key** can be watched. -/
theorem KeyRep.insert [DecidableEq α] {r : α → α → Prop} {R : α → Prop} {k : α → κ} (h : KeyRep r R k) {x : α}
    (hx : ∀ y, EqvGen r x y → y = x) {c : κ} (hc : ∀ u, R u → u ≠ x → k u ≠ c) :
    KeyRep r (fun u => R u ∨ u = x) (Function.update k x c) := by
  have hx' : ∀ y, EqvGen r y x → y = x := fun y hy => hx y (EqvGen.symm _ _ hy)
  intro u v hu hv
  by_cases hux : u = x <;> by_cases hvx : v = x
  · subst hux; subst hvx; simp [EqvGen.refl]
  · subst hux
    rcases hv with hv | hv
    · simp only [Function.update_self, Function.update_of_ne hvx]
      exact ⟨fun H => absurd (hx v H) hvx, fun H => absurd H.symm (hc v hv hvx)⟩
    · exact absurd hv hvx
  · subst hvx
    rcases hu with hu | hu
    · simp only [Function.update_self, Function.update_of_ne hux]
      exact ⟨fun H => absurd (hx' u H) hux, fun H => absurd H (hc u hu hux)⟩
    · exact absurd hu hux
  · simp only [Function.update_of_ne hux, Function.update_of_ne hvx]
    exact h u v (hu.resolve_right hux) (hv.resolve_right hvx)

/-- The number of components without a marked vertex. -/
noncomputable def unmarked (r : α → α → Prop) (P : α → Prop) : ℕ :=
  Nat.card {c : Quot r // ∀ x, P x → Quot.mk r x ≠ c}

/-- The component of `a` has a marked vertex. -/
def HasMark (r : α → α → Prop) (P : α → Prop) (a : α) : Prop := ∃ x, P x ∧ EqvGen r x a

/-- An edge inside a component changes nothing. -/
lemma unmarked_addEdge_of_eqvGen {r : α → α → Prop} {P : α → Prop} {a b : α} (hab : EqvGen r a b) :
    unmarked (Lightlike.TemperleyLieb.addEdge r a b) P = unmarked r P := by
  unfold unmarked
  have H := fun u v => eqvGen_addEdge_iff_of_eqvGen (u := u) (v := v) hab
  refine Nat.card_congr (Equiv.subtypeEquiv (quotEquivOfEqvGen H) fun c => ?_)
  induction c using Quot.inductionOn with | h z => ?_
  refine forall_congr' fun x => imp_congr_right fun _ => not_congr ?_
  exact ⟨fun h => congrArg (quotEquivOfEqvGen H) h, fun h => (quotEquivOfEqvGen H).injective h⟩

/-- **An edge between two components**: when one of them has no marked vertex, the components without a marked
vertex drop by one (the merged one counts once, or not at all); when both have one, their number is unchanged. -/
theorem unmarked_addEdge [Finite α] {r : α → α → Prop} {P : α → Prop} {a b : α} (hab : ¬ EqvGen r a b) :
    (¬ (HasMark r P a ∧ HasMark r P b) → unmarked (Lightlike.TemperleyLieb.addEdge r a b) P + 1 = unmarked r P) ∧
      (HasMark r P a → HasMark r P b → unmarked (Lightlike.TemperleyLieb.addEdge r a b) P = unmarked r P) := by
  classical
  set r' := Lightlike.TemperleyLieb.addEdge r a b
  have hc : Nat.card (Quot r') + 1 = Nat.card (Quot r) := natCard_quot_addEdge hab
  have e1 := natCard_quot_eq_marked_add_unmarked r P
  have e2 := natCard_quot_eq_marked_add_unmarked r' P
  unfold unmarked
  have eqv : ∀ (s : α → α → Prop) (u v : {x // P x}),
      EqvGen (fun u v : {x // P x} => EqvGen s u.1 v.1) u v ↔ EqvGen s u.1 v.1 := fun s u v =>
    (Equivalence.eqvGen_iff ⟨fun x => EqvGen.refl _, fun h => EqvGen.symm _ _ h,
      fun h1 h2 => EqvGen.trans _ _ _ h1 h2⟩)
  refine ⟨fun hn => ?_, fun ha hb => ?_⟩
  · have hsame : Nat.card (Quot fun u v : {x // P x} => EqvGen r' u.1 v.1) =
        Nat.card (Quot fun u v : {x // P x} => EqvGen r u.1 v.1) := by
      refine Nat.card_congr (Quot.congr (Equiv.refl _) fun u v => ?_)
      simp only [Equiv.refl_apply, r']
      rw [eqvGen_addEdge_iff]
      constructor
      · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h
        · exact absurd ⟨⟨u.1, u.2, h1⟩, ⟨v.1, v.2, EqvGen.symm _ _ h2⟩⟩ hn
        · exact absurd ⟨⟨v.1, v.2, EqvGen.symm _ _ h2⟩, ⟨u.1, u.2, h1⟩⟩ hn
      · exact Or.inl
    omega
  · obtain ⟨a', ha', haa⟩ := ha
    obtain ⟨b', hb', hbb⟩ := hb
    let R := fun u v : {x // P x} => EqvGen r u.1 v.1
    have hR : ¬ EqvGen R ⟨a', ha'⟩ ⟨b', hb'⟩ := fun h => hab
      (EqvGen.trans _ _ _ (EqvGen.symm _ _ haa) (EqvGen.trans _ _ _ ((eqv r _ _).1 h) hbb))
    have H : ∀ u v, EqvGen (fun u v : {x // P x} => EqvGen r' u.1 v.1) u v ↔
        EqvGen (Lightlike.TemperleyLieb.addEdge R ⟨a', ha'⟩ ⟨b', hb'⟩) u v := by
      intro u v
      rw [eqv, eqvGen_addEdge_iff, eqvGen_addEdge_iff, eqv, eqv, eqv, eqv, eqv]
      constructor
      · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨EqvGen.trans _ _ _ h1 (EqvGen.symm _ _ haa), EqvGen.trans _ _ _ hbb h2⟩)
        · exact Or.inr (Or.inr ⟨EqvGen.trans _ _ _ h1 (EqvGen.symm _ _ hbb), EqvGen.trans _ _ _ haa h2⟩)
      · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨EqvGen.trans _ _ _ h1 haa, EqvGen.trans _ _ _ (EqvGen.symm _ _ hbb) h2⟩)
        · exact Or.inr (Or.inr ⟨EqvGen.trans _ _ _ h1 hbb, EqvGen.trans _ _ _ (EqvGen.symm _ _ haa) h2⟩)
    have hm := natCard_quot_addEdge (r := R) hR
    rw [← Nat.card_congr (quotEquivOfEqvGen H)] at hm
    have hq : Nat.card (Quot fun u v : {x // P x} => EqvGen (fun u v : {x // P x} => EqvGen r' u.1 v.1) u v) =
        Nat.card (Quot fun u v : {x // P x} => EqvGen r' u.1 v.1) :=
      Nat.card_congr (Quot.congr (Equiv.refl _) fun u v => by simp only [Equiv.refl_apply]; exact eqv r' u v)
    have hq' : Nat.card (Quot R) = Nat.card (Quot fun u v : {x // P x} => EqvGen r u.1 v.1) := rfl
    omega

end Lightlike.TemperleyLieb
