import Lightlike.TuraevViro.CraneYetterStarTree

/-!
# The node values of an edge star as one product over its 4-simplices

On the glued family of an edge star along a rooted tree (`StarTree.toGlue`), every 4-simplex other than the root is
glued into its parent at the tetrahedron they share (`StarTree.kid_parent`), and only there (`StarTree.kid_eq_some`),
when every tetrahedron lies in at most two 4-simplices of the star. So on an assignment `g` of channel pairs every node
has fixed slot words (`StarTree.vWords`: the channel dumbbells of `g` in its glued slots, the crossed dumbbell of its
parent's channel in the slot towards its parent, the dumbbells of its colours elsewhere), and the recursive node values
of the glued word are the product over all 4-simplices of the closed nodes with these words
(`StarTree.nodesVal_root_eq_prod`).
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {V : Type*} [LinearOrder V] {S : Finset (Finset V)} (T : StarTree S) (hS : ∀ s ∈ S, #s = 5)
  (col : Finset V → ℕ) (o : Finset V → ℤ)

namespace StarTree

/-- Descents compose. -/
lemma Desc.trans {x y z : Finset V} (h₁ : T.Desc x y) (h₂ : T.Desc y z) : T.Desc x z := by
  induction h₁ with
  | refl => exact h₂
  | step hx hr _ ih => exact Desc.step hx hr (ih h₂)

/-- A descent is trivial or ends with a step from a child. -/
lemma Desc.last {x y : Finset V} (h : T.Desc x y) :
    x = y ∨ ∃ x₁, x₁ ∈ S ∧ x₁ ≠ T.root ∧ T.parent x₁ = y ∧ T.Desc x x₁ := by
  induction h with
  | refl => exact Or.inl rfl
  | @step x y hx hr _ ih =>
    rcases ih with e | ⟨x₁, h1, h2, h3, h4⟩
    · exact Or.inr ⟨x, hx, hr, e, Desc.refl _⟩
    · exact Or.inr ⟨x₁, h1, h2, h3, Desc.step hx hr h4⟩

/-- **Every 4-simplex of the star descends to the root.** -/
lemma desc_root : ∀ s ∈ S, T.Desc s T.root := by
  intro s
  induction hk : T.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    intro hs
    by_cases hr : s = T.root
    · rw [hr]; exact Desc.refl _
    · exact Desc.step hs hr (ih _ (hk ▸ T.rank_lt s hs hr) _ rfl (T.parent_mem s hs hr))

/-- The number of the parent of a 4-simplex other than the root. -/
noncomputable def parentIdx (c : Fin #S) : Fin #S :=
  if h : starNode S c ≠ T.root then Classical.choose (exists_starNode (T.parent_mem _ (starNode_mem S c) h)) else c

/-- The numbered parent is the parent. -/
lemma starNode_parentIdx {c : Fin #S} (h : starNode S c ≠ T.root) :
    starNode S (T.parentIdx c) = T.parent (starNode S c) := by
  unfold parentIdx
  simp only [ne_eq, h, not_false_eq_true, ↓reduceDIte]
  exact Classical.choose_spec (exists_starNode (T.parent_mem _ (starNode_mem S c) h))

/-- The tetrahedron a 4-simplex shares with its parent. -/
noncomputable def upTet (c : Fin #S) : Finset V := starNode S c ∩ T.parent (starNode S c)

/-- The slot of the parent at the shared tetrahedron. -/
noncomputable def pslot (c : Fin #S) : Fin 5 :=
  slotOf (starNode S (T.parentIdx c)) (hS _ (starNode_mem S _)) (T.upTet c)

/-- The slot of a 4-simplex at the tetrahedron it shares with its parent. -/
noncomputable def cslot (c : Fin #S) : Fin 5 := slotOf (starNode S c) (hS _ (starNode_mem S _)) (T.upTet c)

/-- The crossing of the gluing of a 4-simplex into its parent: the two slot indices differ in parity. -/
noncomputable def xUp (c : Fin #S) : Bool :=
  decide (((T.pslot hS c : Fin 5) : ℕ) % 2 ≠ ((T.cslot hS c : Fin 5) : ℕ) % 2)

/-- A 4-simplex other than the root is a child of its parent through the shared tetrahedron. -/
lemma isKid_parent {c : Fin #S} (h : starNode S c ≠ T.root) : T.IsKid hS (T.parentIdx c) (T.pslot hS c) c := by
  have hp := T.starNode_parentIdx h
  refine ⟨h, hp.symm, ?_⟩
  have hsub : T.upTet c ⊆ starNode S (T.parentIdx c) := by rw [hp, upTet]; exact Finset.inter_subset_right
  unfold pslot
  rw [slotTet_slotOf _ _ (t := T.upTet c) hsub (T.parent_tet _ (starNode_mem S c) h), upTet, hp]

/-- The child through a slot is unique, when every tetrahedron lies in at most two 4-simplices of the star. -/
lemma isKid_unique (hpm : ∀ t : Finset V, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t ⊆ a → t ⊆ b → t ⊆ c → #t = 4 →
      a = b ∨ a = c ∨ b = c) {n : Fin #S} {m : Fin 5} {a b : Fin #S} (ha : T.IsKid hS n m a)
    (hb : T.IsKid hS n m b) : a = b := by
  have ht := card_slotTet (starNode S n) (hS _ (starNode_mem S n)) m
  have hta : slotTet (starNode S n) (hS _ (starNode_mem S n)) m ⊆ starNode S a := by
    rw [← ha.2.2]; exact Finset.inter_subset_left
  have htb : slotTet (starNode S n) (hS _ (starNode_mem S n)) m ⊆ starNode S b := by
    rw [← hb.2.2]; exact Finset.inter_subset_left
  have hne : ∀ {x : Fin #S}, T.IsKid hS n m x → starNode S x ≠ starNode S n := by
    intro x hx e
    have := hx.2.2
    rw [e, Finset.inter_self] at this
    have h5 := hS _ (starNode_mem S n)
    rw [this, ht] at h5
    omega
  rcases hpm _ _ (starNode_mem S a) _ (starNode_mem S b) _ (starNode_mem S n) hta htb (Finset.erase_subset _ _) ht
    with e | e | e
  · exact starNode_injective S e
  · exact absurd e (hne ha)
  · exact absurd e (hne hb)

variable (hpm : ∀ t : Finset V, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t ⊆ a → t ⊆ b → t ⊆ c → #t = 4 → a = b ∨ a = c ∨ b = c)
include hpm

/-- **A 4-simplex other than the root is glued into its parent** at the shared tetrahedron, opened at its own slot
there. -/
lemma kid_parent {c : Fin #S} (h : starNode S c ≠ T.root) :
    (T.toGlue hS col o).kid (T.parentIdx c) (T.pslot hS c) = some (c, T.cslot hS c, T.xUp hS c, T.xUp hS c) := by
  classical
  have hk := T.isKid_parent hS h
  have hex : ∃ c', T.IsKid hS (T.parentIdx c) (T.pslot hS c) c' := ⟨c, hk⟩
  have hch : Classical.choose hex = c := T.isKid_unique hS hpm (Classical.choose_spec hex) hk
  have htet : slotTet (starNode S (T.parentIdx c)) (hS _ (starNode_mem S _)) (T.pslot hS c) = T.upTet c := by
    rw [← hk.2.2, upTet, T.starNode_parentIdx h]
  simp only [toGlue, hex, ↓reduceDIte, hch, htet, Option.some.injEq, Prod.mk.injEq, true_and]
  exact ⟨rfl, rfl, rfl⟩

/-- **A glued slot holds the child whose parent it is**, at the tetrahedron they share. -/
lemma kid_eq_some {n : Fin #S} {m : Fin 5} {c : Fin #S} {m' : Fin 5} {xl xu : Bool}
    (hk : (T.toGlue hS col o).kid n m = some (c, m', xl, xu)) :
    starNode S c ≠ T.root ∧ n = T.parentIdx c ∧ m = T.pslot hS c ∧ m' = T.cslot hS c ∧ xl = T.xUp hS c ∧
      xu = T.xUp hS c := by
  obtain ⟨⟨hcr, hcp, hci⟩, -⟩ := T.toGlue_kid hS col o hk
  have hn : n = T.parentIdx c := starNode_injective S (by rw [T.starNode_parentIdx hcr, hcp])
  subst hn
  have hm : m = T.pslot hS c := by
    apply slotTet_injective (hS _ (starNode_mem S _))
    rw [← hci, (T.isKid_parent hS hcr).2.2.symm]
  subst hm
  rw [T.kid_parent hS col o hpm hcr] at hk
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hk
  obtain ⟨h1, h2, h3⟩ := hk
  exact ⟨hcr, rfl, rfl, h1.symm, h2.symm, h3.symm⟩

open scoped Classical

omit hpm in
/-- **The slot words of a node on an assignment**: the channel dumbbells of `g` in its glued slots, the crossed
dumbbell of its parent's channel in the slot towards its parent, the dumbbells of its colours elsewhere. -/
noncomputable def vWords (θ₀ : ℝ) (g : Fin #S × Fin 5 → ℕ × ℕ) (c : Fin #S) : Fin 5 → Module.End ℂ (ModelSpace ℂ) :=
  fun m =>
    if m ∈ (T.toGlue hS col o).kidSet c then (T.toGlue hS col o).chanDumb θ₀ c m (g (c, m)).1 (g (c, m)).2
    else if starNode S c ≠ T.root ∧ m = T.cslot hS c then
      (T.toGlue hS col o).crossDumb θ₀ (T.parentIdx c) (T.pslot hS c) c m (T.xUp hS c) (T.xUp hS c)
        (g (T.parentIdx c, T.pslot hS c)).1
    else (T.toGlue hS col o).nodeDumb θ₀ c m

omit hpm in
/-- The closed node of a 4-simplex with its slot words on an assignment. -/
noncomputable def vVal (θ₀ : ℝ) (g : Fin #S × Fin 5 → ℕ × ℕ) (c : Fin #S) : ℂ :=
  closedVal (((T.toGlue hS col o).kind c).word ((T.toGlue hS col o).J c) θ₀ (T.vWords hS col o θ₀ g c))

/-- The descendants of a node: itself and the descendants of its children. -/
lemma desc_split (n : Fin #S) :
    Finset.univ.filter (fun c : Fin #S => T.Desc (starNode S c) (starNode S n)) =
      insert n (((T.toGlue hS col o).kidSet n).biUnion fun m =>
        Finset.univ.filter (fun c : Fin #S => T.Desc (starNode S c) (starNode S ((T.toGlue hS col o).child n m)))) := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · intro hd
    rcases Desc.last T hd with e | ⟨x₁, hx₁, hr₁, hp₁, hd₁⟩
    · exact Or.inl (starNode_injective S e)
    · right
      obtain ⟨c₁, rfl⟩ := exists_starNode hx₁
      have hn : n = T.parentIdx c₁ := starNode_injective S (by rw [T.starNode_parentIdx hr₁, hp₁])
      subst hn
      have hk := T.isKid_parent hS hr₁
      have hm : T.pslot hS c₁ ∈ (T.toGlue hS col o).kidSet (T.parentIdx c₁) :=
        (T.toGlue_kidSet hS col o).2 ⟨c₁, hk⟩
      refine ⟨T.pslot hS c₁, hm, ?_⟩
      rw [T.isKid_unique hS hpm (T.toGlue_child hS col o hm) hk]
      exact hd₁
  · rintro (rfl | ⟨m, hm, hd⟩)
    · exact Desc.refl _
    · have hk := T.toGlue_child hS col o hm
      exact Desc.trans T hd (Desc.step (starNode_mem S _) hk.1 (by rw [hk.2.1]; exact Desc.refl _))

/-- **The node values of a subtree are the product of the closed nodes below it**, when the depth reaches every
descendant. -/
theorem nodesVal_eq_prod (θ₀ : ℝ) (g : Fin #S × Fin 5 → ℕ × ℕ) : ∀ d (n : Fin #S),
    (∀ c : Fin #S, T.Desc (starNode S c) (starNode S n) → T.depth (starNode S c) < T.depth (starNode S n) + d) →
    (T.toGlue hS col o).nodesVal θ₀ d n (T.vWords hS col o θ₀ g n) g =
      ∏ c ∈ Finset.univ.filter (fun c : Fin #S => T.Desc (starNode S c) (starNode S n)), T.vVal hS col o θ₀ g c := by
  intro d
  induction d with
  | zero => intro n h; exact absurd (h n (Desc.refl _)) (by omega)
  | succ d ih =>
    intro n hd
    rw [T.desc_split hS col o hpm n, Finset.prod_insert, Finset.prod_biUnion]
    · simp only [GlueTree.nodesVal]
      refine congrArg₂ (fun a b => a * b) ?_ (Finset.prod_congr rfl fun m hm => ?_)
      · unfold vVal
        refine congrArg closedVal (congrArg (((T.toGlue hS col o).kind n).word ((T.toGlue hS col o).J n) θ₀)
          (funext fun m => ?_))
        by_cases hm : m ∈ (T.toGlue hS col o).kidSet n
        · unfold vWords; simp only [hm, ↓reduceIte]
        · simp only [hm, ↓reduceIte]
      · cases hk : (T.toGlue hS col o).kid n m with
        | none => simp [GlueTree.kidSet, hk] at hm
        | some val =>
          obtain ⟨c, m', xl, xu⟩ := val
          obtain ⟨hcr, rfl, rfl, rfl, rfl, rfl⟩ := T.kid_eq_some hS col o hpm hk
          simp only
          have hch : (T.toGlue hS col o).child (T.parentIdx c) (T.pslot hS c) = c := (T.toGlue hS col o).child_of_kid hk
          rw [hch]
          have hdc : T.depth (starNode S c) = T.depth (starNode S (T.parentIdx c)) + 1 := by
            rw [T.depth_of_ne_root (starNode_mem S c) hcr, T.starNode_parentIdx hcr]
          rw [← ih c (fun c' hc' => by
            have := hd c' (Desc.trans T hc' (Desc.step (starNode_mem S c) hcr
              (by rw [← T.starNode_parentIdx hcr]; exact Desc.refl _)))
            omega)]
          refine (T.toGlue hS col o).nodesVal_congrZ θ₀ d c (fun m'' hm'' => ?_) g
          simp only [GlueTree.kidWords, vWords, hm'', ↓reduceIte, ne_eq, hcr, not_false_eq_true, true_and]
          split_ifs with he
          · rw [he]
          · rfl
    · intro a ha b hb hab
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxa hxb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
      have hka := T.toGlue_child hS col o ha
      have hkb := T.toGlue_child hS col o hb
      have hne : starNode S ((T.toGlue hS col o).child n a) ≠ starNode S ((T.toGlue hS col o).child n b) := by
        intro e; apply hab
        apply slotTet_injective (hS _ (starNode_mem S n))
        rw [← hka.2.2, ← hkb.2.2, e]
      have key : ∀ {p q : Fin #S} {mp mq : Fin 5}, T.IsKid hS n mp p → T.IsKid hS n mq q →
          starNode S p ≠ starNode S q → ¬ T.Desc (starNode S p) (starNode S q) := by
        intro p q mp mq hp hq hpq hd
        rcases Desc.cases_eq T hd with e | ⟨-, -, hd'⟩
        · exact hpq e
        · rw [hp.2.1] at hd'
          have h1 := Desc.rank_le T hd'
          have h2 := T.rank_lt _ (starNode_mem S q) hq.1
          rw [hq.2.1] at h2
          omega
      rcases Desc.total T hxa hxb with h | h
      · exact key hka hkb hne h
      · exact key hkb hka (Ne.symm hne) h
    · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      intro m hm hd'
      have hk := T.toGlue_child hS col o hm
      have h1 := Desc.rank_le T hd'
      have h2 := T.rank_lt _ (starNode_mem S _) hk.1
      rw [hk.2.1] at h2
      omega

/-- **The node values of the glued word of an edge star are the product over all its 4-simplices** of the closed nodes
with their slot words, at any depth beyond every depth of the tree. -/
theorem nodesVal_root_eq_prod (θ₀ : ℝ) (g : Fin #S × Fin 5 → ℕ × ℕ) (n₀ : Fin #S) (hn₀ : starNode S n₀ = T.root)
    (d : ℕ) (hd : ∀ c : Fin #S, T.depth (starNode S c) < d) :
    (T.toGlue hS col o).nodesVal θ₀ d n₀ (fun m => (T.toGlue hS col o).nodeDumb θ₀ n₀ m) g =
      ∏ c : Fin #S, T.vVal hS col o θ₀ g c := by
  have hroot : T.depth (starNode S n₀) = 0 := by rw [hn₀, depth]; simp
  rw [(T.toGlue hS col o).nodesVal_congrZ θ₀ d n₀ (Z' := T.vWords hS col o θ₀ g n₀) (fun m hm => by
      have h2 : ¬ (starNode S n₀ ≠ T.root ∧ m = T.cslot hS n₀) := fun h => h.1 hn₀
      unfold vWords
      simp only [hm, h2, ↓reduceIte]) g,
    T.nodesVal_eq_prod hS col o hpm θ₀ g d n₀ (fun c _ => by rw [hroot]; simpa using hd c)]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rw [hn₀]
  exact T.desc_root _ (starNode_mem S c)

end StarTree

end Lightlike.TV
