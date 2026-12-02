import Lightlike.FieldTheory.ZeroDim.GraphAlgebra
import Mathlib.Data.Fintype.Inv

/-!
# Legs and source vertices

A labelled graph may carry its external lines in two ways: as **legs**, the fixed points of the involution
(`LGraph`, Borinsky's convention), or as **source vertices**, one-valent vertices of weight `J`, as in the Feynman rules
of `GraphRules`. This file is the bridge between the two at the level of labelled graphs, for all `n`, `k`, `l`.

* `LegGraph n k l`: a graph on `n` half-edges and `k` vertices whose legs are listed, in order, by an injective
  `e : Fin l → Fin n`.
* `IsSourceForm`: a graph on `n + l` half-edges and `k + l` vertices in which the last `l` vertices are the sources,
  each carrying exactly its own one of the last `l` half-edges, which is paired with one of the first `n`; no legs.
* `attach`, `detach`, `legSourceEquiv`: **the bijection** between them (the leg `e j` is joined to the source `j`).
* `attach_relabel`: it commutes with relabelling the first `n` half-edges and the first `k` vertices (and the leg
  list), the sources fixed.

Numerical check of the class sums (exact rationals, all labelled graphs with `k ≤ 3` vertices of degree at least `2`
and `l ≤ 2` external lines, with vertex weights `w(d) = 1` and `w(d) = 1/(d + 3)²`): the sum over the classes of
graphs with `l` legs of `∏_v w(deg v)/|Aut|` **equals** the sum over the classes of leg-free graphs with `l` one-valent
source vertices, none joined to another, of `∏_{v internal} w(deg v)/|Aut|`; the factor between them is exactly `1`
(fifteen cases). The class-sum identity itself is not proved here.
-/

open Function

namespace Lightlike.FieldTheory.GraphAlg

variable {n k l : ℕ}

/-- A graph with its `l` legs listed in order by an injective map `e : Fin l → Fin n`. -/
structure LegGraph (n k l : ℕ) where
  /-- The graph. -/
  Γ : LGraph n k
  /-- The legs, in order. -/
  e : Fin l → Fin n
  inj : Injective e
  legs : ∀ i, Γ.inv i = i ↔ i ∈ Set.range e

lemma LegGraph.ext' {L L' : LegGraph n k l} (hΓ : L.Γ = L'.Γ) (he : L.e = L'.e) : L = L' := by
  cases L; cases L'; simp_all

/-- The half-edges of `n + l` as `Fin n ⊕ Fin l`. -/
abbrev hsplit : Fin (n + l) ≃ Fin n ⊕ Fin l := finSumFinEquiv.symm

/-- The vertices of `k + l` as `Fin k ⊕ Fin l`. -/
abbrev vsplit : Fin (k + l) ≃ Fin k ⊕ Fin l := finSumFinEquiv.symm

/-- The attachment map read on the split types. -/
def attS (Γ : LGraph (n + l) (k + l)) (x : Fin n ⊕ Fin l) : Fin k ⊕ Fin l := vsplit (Γ.att (hsplit.symm x))

/-- The involution read on the split half-edges. -/
def invS (Γ : LGraph (n + l) (k + l)) (x : Fin n ⊕ Fin l) : Fin n ⊕ Fin l := hsplit (Γ.inv (hsplit.symm x))

lemma invS_invS (Γ : LGraph (n + l) (k + l)) (x : Fin n ⊕ Fin l) : invS Γ (invS Γ x) = x := by
  simp [invS, Γ.invol _]

lemma invS_eq_iff {Γ : LGraph (n + l) (k + l)} {x y : Fin n ⊕ Fin l} : invS Γ x = y ↔ invS Γ y = x :=
  ⟨fun h => by rw [← h, invS_invS], fun h => by rw [← h, invS_invS]⟩

/-- **Source form**: the last `l` vertices are the sources, each carrying exactly its own one of the last `l`
half-edges, which is paired with one of the first `n`; there are no legs. -/
structure IsSourceForm (Γ : LGraph (n + l) (k + l)) : Prop where
  att_src : ∀ j : Fin l, attS Γ (Sum.inr j) = Sum.inr j
  att_orig : ∀ i : Fin n, (attS Γ (Sum.inl i)).isLeft
  inv_src : ∀ j : Fin l, (invS Γ (Sum.inr j)).isLeft
  legless : ∀ x, invS Γ x ≠ x

/-! ### Attaching sources -/

/-- The involution of the attached graph on `Fin n ⊕ Fin l`: a leg `e j` goes to the source half-edge `j`, the other
half-edges follow the graph, and the source half-edge `j` goes back to `e j`. -/
noncomputable def attachInvS (L : LegGraph n k l) : Fin n ⊕ Fin l → Fin n ⊕ Fin l :=
  Sum.elim (fun i => if h : i ∈ Set.range L.e then Sum.inr (L.inj.invOfMemRange ⟨i, h⟩) else Sum.inl (L.Γ.inv i))
    (fun j => Sum.inl (L.e j))

lemma attachInvS_leg (L : LegGraph n k l) (j : Fin l) : attachInvS L (Sum.inl (L.e j)) = Sum.inr j := by
  simp only [attachInvS, Sum.elim_inl, Set.mem_range_self, ↓reduceDIte]
  rw [L.inj.right_inv_of_invOfMemRange]

lemma attachInvS_nonleg (L : LegGraph n k l) {i : Fin n} (h : i ∉ Set.range L.e) :
    attachInvS L (Sum.inl i) = Sum.inl (L.Γ.inv i) := by
  simp only [attachInvS, Sum.elim_inl, h, ↓reduceDIte]

lemma attachInvS_src (L : LegGraph n k l) (j : Fin l) : attachInvS L (Sum.inr j) = Sum.inl (L.e j) := rfl

lemma inv_nonleg (L : LegGraph n k l) {i : Fin n} (h : i ∉ Set.range L.e) : L.Γ.inv i ∉ Set.range L.e := fun hm => by
  have h2 : L.Γ.inv (L.Γ.inv i) = L.Γ.inv i := (L.legs _).mpr hm
  rw [L.Γ.invol i] at h2
  exact h ((L.legs i).mp h2.symm)

lemma attachInvS_involutive (L : LegGraph n k l) : Involutive (attachInvS L) := by
  rintro (i | j)
  · by_cases h : i ∈ Set.range L.e
    · obtain ⟨j, rfl⟩ := h
      rw [attachInvS_leg, attachInvS_src]
    · rw [attachInvS_nonleg L h, attachInvS_nonleg L (inv_nonleg L h), L.Γ.invol i]
  · rw [attachInvS_src, attachInvS_leg]

/-- **Attaching a source vertex to each leg**: the leg `e j` is joined to the half-edge `n + j` at the new vertex
`k + j`. -/
noncomputable def attach (L : LegGraph n k l) : LGraph (n + l) (k + l) where
  att h := vsplit.symm (Sum.elim (fun i => Sum.inl (L.Γ.att i)) (fun j => Sum.inr j) (hsplit h))
  inv h := hsplit.symm (attachInvS L (hsplit h))
  invol h := by simp [attachInvS_involutive L (hsplit h)]

lemma attS_attach (L : LegGraph n k l) :
    attS (attach L) = Sum.elim (fun i => Sum.inl (L.Γ.att i)) (fun j => Sum.inr j) := by
  funext x; simp [attS, attach]

lemma invS_attach (L : LegGraph n k l) : invS (attach L) = attachInvS L := by
  funext x; simp [invS, attach]

theorem isSourceForm_attach (L : LegGraph n k l) : IsSourceForm (attach L) where
  att_src j := by rw [attS_attach]; rfl
  att_orig i := by rw [attS_attach]; rfl
  inv_src j := by rw [invS_attach, attachInvS_src]; rfl
  legless x := by
    rw [invS_attach]
    rcases x with i | j
    · by_cases h : i ∈ Set.range L.e
      · obtain ⟨j, rfl⟩ := h
        rw [attachInvS_leg]
        exact Sum.inr_ne_inl
      · rw [attachInvS_nonleg L h]
        intro he
        exact h ((L.legs i).mp (Sum.inl_injective he))
    · rw [attachInvS_src]
      exact Sum.inl_ne_inr

/-! ### Detaching sources -/

/-- The left component of a sum known to be on the left. -/
def leftOf {α β : Type*} : (s : α ⊕ β) → s.isLeft → α
  | Sum.inl a, _ => a
  | Sum.inr _, h => absurd h (by simp)

lemma inl_leftOf {α β : Type*} : ∀ (s : α ⊕ β) (h : s.isLeft), Sum.inl (leftOf s h) = s
  | Sum.inl _, _ => rfl
  | Sum.inr _, h => absurd h (by simp)

lemma leftOf_eq_iff {α β : Type*} : ∀ {s : α ⊕ β} {h : s.isLeft} {a : α}, leftOf s h = a ↔ s = Sum.inl a
  | Sum.inl b, _, a => by simp [leftOf]
  | Sum.inr _, h, _ => absurd h (by simp)

/-- The involution of the detached graph: a half-edge paired with a source half-edge becomes a leg. -/
def detachInv (Γ : LGraph (n + l) (k + l)) (i : Fin n) : Fin n := Sum.elim id (fun _ => i) (invS Γ (Sum.inl i))

lemma detachInv_involutive (Γ : LGraph (n + l) (k + l)) : Involutive (detachInv Γ) := by
  intro i
  unfold detachInv
  rcases hi : invS Γ (Sum.inl i) with i' | j
  · have : invS Γ (Sum.inl i') = Sum.inl i := invS_eq_iff.mp hi
    simp [this]
  · simp [hi]

/-- **Detaching the sources**: the graph on the first `n` half-edges and `k` vertices, with the half-edges that were
joined to sources as its legs, listed by source. -/
def detach (Γ : LGraph (n + l) (k + l)) (hΓ : IsSourceForm Γ) : LegGraph n k l where
  Γ := ⟨fun i => leftOf _ (hΓ.att_orig i), detachInv Γ, detachInv_involutive Γ⟩
  e j := leftOf _ (hΓ.inv_src j)
  inj j j' h := by
    have h1 : invS Γ (Sum.inr j) = Sum.inl (leftOf _ (hΓ.inv_src j')) := leftOf_eq_iff.mp h
    have h2 := (inl_leftOf _ (hΓ.inv_src j')).symm
    have : invS Γ (Sum.inr j) = invS Γ (Sum.inr j') := h1.trans h2.symm
    have := congrArg (invS Γ) this
    rw [invS_invS, invS_invS] at this
    exact Sum.inr_injective this
  legs i := by
    simp only [Set.mem_range]
    constructor
    · intro hi
      unfold detachInv at hi
      rcases hs : invS Γ (Sum.inl i) with i' | j
      · rw [hs] at hi
        simp only [Sum.elim_inl, id] at hi
        subst hi
        exact absurd hs (hΓ.legless _)
      · exact ⟨j, leftOf_eq_iff.mpr (invS_eq_iff.mp hs)⟩
    · rintro ⟨j, rfl⟩
      have : invS Γ (Sum.inl (leftOf _ (hΓ.inv_src j))) = Sum.inr j :=
        invS_eq_iff.mp (inl_leftOf _ (hΓ.inv_src j)).symm
      simp [detachInv, this]

/-! ### The bijection -/

/-- Detaching the attached sources gives back the graph with its leg list. -/
theorem detach_attach (L : LegGraph n k l) : detach (attach L) (isSourceForm_attach L) = L := by
  refine LegGraph.ext' (LGraph.ext (funext fun i => ?_) (funext fun i => ?_)) ?_
  · exact leftOf_eq_iff.mpr (show attS (attach L) (Sum.inl i) = Sum.inl (L.Γ.att i) by rw [attS_attach]; rfl)
  · show detachInv (attach L) i = L.Γ.inv i
    unfold detachInv
    rw [invS_attach]
    by_cases h : i ∈ Set.range L.e
    · obtain ⟨j, rfl⟩ := h
      rw [attachInvS_leg]
      exact ((L.legs _).mpr ⟨j, rfl⟩).symm
    · rw [attachInvS_nonleg L h]
      rfl
  · funext j
    exact leftOf_eq_iff.mpr (by rw [invS_attach, attachInvS_src])

/-- Attaching sources to the detached graph gives back a graph in source form. -/
theorem attach_detach (Γ : LGraph (n + l) (k + l)) (hΓ : IsSourceForm Γ) : attach (detach Γ hΓ) = Γ := by
  have hatt : attS (attach (detach Γ hΓ)) = attS Γ := by
    rw [attS_attach]
    funext x
    rcases x with i | j
    · exact inl_leftOf _ (hΓ.att_orig i)
    · exact (hΓ.att_src j).symm
  have hinv : invS (attach (detach Γ hΓ)) = invS Γ := by
    rw [invS_attach]
    funext x
    rcases x with i | j
    · by_cases h : i ∈ Set.range (detach Γ hΓ).e
      · obtain ⟨j, rfl⟩ := h
        rw [attachInvS_leg]
        exact (invS_eq_iff.mp (inl_leftOf _ (hΓ.inv_src j)).symm).symm
      · rw [attachInvS_nonleg _ h]
        have hl : ¬(detachInv Γ i = i) := fun e => h (((detach Γ hΓ).legs i).mp e)
        show Sum.inl (detachInv Γ i) = invS Γ (Sum.inl i)
        rcases hs : invS Γ (Sum.inl i) with i' | j
        · simp [detachInv, hs]
        · exact absurd (by simp [detachInv, hs]) hl
    · rw [attachInvS_src]
      exact inl_leftOf _ (hΓ.inv_src j)
  refine LGraph.ext (funext fun h => ?_) (funext fun h => ?_)
  · have := congrFun hatt (hsplit h)
    simpa [attS] using this
  · have := congrFun hinv (hsplit h)
    simpa [invS] using this

/-- **Legs and sources**: graphs with `l` listed legs on `n` half-edges and `k` vertices are in bijection with graphs on
`n + l` half-edges and `k + l` vertices in source form. -/
noncomputable def legSourceEquiv : LegGraph n k l ≃ {Γ : LGraph (n + l) (k + l) // IsSourceForm Γ} where
  toFun L := ⟨attach L, isSourceForm_attach L⟩
  invFun Γ := detach Γ.1 Γ.2
  left_inv L := detach_attach L
  right_inv Γ := Subtype.ext (attach_detach Γ.1 Γ.2)

/-! ### Relabelling -/

/-- Two graphs with the same split attachment and involution are equal. -/
lemma eq_of_attS_invS {Γ Γ' : LGraph (n + l) (k + l)} (h1 : attS Γ = attS Γ') (h2 : invS Γ = invS Γ') : Γ = Γ' := by
  refine LGraph.ext (funext fun h => ?_) (funext fun h => ?_)
  · have := congrFun h1 (hsplit h)
    simpa [attS] using this
  · have := congrFun h2 (hsplit h)
    simpa [invS] using this

/-- A relabelling of the first `n` half-edges, extended by the identity on the source half-edges. -/
def liftH (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + l)) :=
  hsplit.trans ((Equiv.sumCongr σ (Equiv.refl (Fin l))).trans hsplit.symm)

/-- A relabelling of the first `k` vertices, extended by the identity on the sources. -/
def liftV (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + l)) :=
  vsplit.trans ((Equiv.sumCongr τ (Equiv.refl (Fin l))).trans vsplit.symm)

lemma attS_smul_lift (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin k)) (Γ : LGraph (n + l) (k + l))
    (x : Fin n ⊕ Fin l) :
    attS ((liftH (l := l) σ, liftV (l := l) τ) • Γ) x = Sum.map τ id (attS Γ (Sum.map σ.symm id x)) := by
  simp only [attS, smul_att, liftH, liftV, Function.comp_apply, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.symm_symm, Equiv.sumCongr_apply, Equiv.sumCongr_symm, Equiv.refl_symm, hsplit, vsplit,
    Equiv.coe_refl]

lemma invS_smul_lift (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin k)) (Γ : LGraph (n + l) (k + l))
    (x : Fin n ⊕ Fin l) :
    invS ((liftH (l := l) σ, liftV (l := l) τ) • Γ) x = Sum.map σ id (invS Γ (Sum.map σ.symm id x)) := by
  simp only [invS, smul_inv, liftH, Function.comp_apply, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.symm_symm, Equiv.sumCongr_apply, Equiv.sumCongr_symm, Equiv.refl_symm, hsplit, vsplit,
    Equiv.coe_refl]

/-- Relabelling a graph with listed legs: the graph is relabelled and the list follows the half-edges. -/
def LegGraph.relabel (g : Relabel n k) (L : LegGraph n k l) : LegGraph n k l where
  Γ := g • L.Γ
  e := g.1 ∘ L.e
  inj := g.1.injective.comp L.inj
  legs i := by
    rw [smul_inv, Function.comp_apply, Function.comp_apply]
    constructor
    · intro h
      have : L.Γ.inv (g.1.symm i) = g.1.symm i := g.1.apply_eq_iff_eq_symm_apply.mp h
      obtain ⟨j, hj⟩ := (L.legs _).mp this
      exact ⟨j, by simp [hj]⟩
    · rintro ⟨j, rfl⟩
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [(L.legs _).mpr ⟨j, rfl⟩]

/-- **Attaching commutes with relabelling**: relabelling the first `n` half-edges and `k` vertices of a graph with
listed legs corresponds to relabelling the attached graph by the same permutations, fixing the sources. -/
theorem attach_relabel (g : Relabel n k) (L : LegGraph n k l) :
    attach (L.relabel g) = (liftH (l := l) g.1, liftV (l := l) g.2) • attach L := by
  refine eq_of_attS_invS (funext fun x => ?_) (funext fun x => ?_)
  · rw [attS_smul_lift, attS_attach, attS_attach]
    rcases x with i | j
    · simp [LegGraph.relabel, smul_att]
    · rfl
  · rw [invS_smul_lift, invS_attach, invS_attach]
    rcases x with i | j
    · by_cases h : g.1.symm i ∈ Set.range L.e
      · obtain ⟨j, hj⟩ := h
        have hi : i = (L.relabel g).e j := by simp [LegGraph.relabel, hj]
        rw [hi, attachInvS_leg]
        simp only [Sum.map_inl, LegGraph.relabel, Function.comp_apply, Equiv.symm_apply_apply, attachInvS_leg,
          Sum.map_inr, id]
      · have h' : i ∉ Set.range (L.relabel g).e := by
          rintro ⟨j, hj⟩
          exact h ⟨j, by simp [LegGraph.relabel] at hj; simp [← hj]⟩
        rw [attachInvS_nonleg _ h', Sum.map_inl, attachInvS_nonleg _ h]
        simp [LegGraph.relabel, smul_inv]
    · simp [attachInvS_src, LegGraph.relabel]

end Lightlike.FieldTheory.GraphAlg
