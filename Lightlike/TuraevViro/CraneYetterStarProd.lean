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

Through an uncrossed gluing the legs of the two slots match in order (`StarTree.legs_parent_eq`). So on the assignment
of a colouring of the tetrahedra (`StarTree.gOf`) the slot words of an uncrossed node are the dumbbells of that
colouring (`StarTree.vWords_gOf`), and at `θ₀ = -π/r` the node is the Crane–Yetter vertex of the colouring
(`StarTree.vVal_gOf`).
The coefficient of a glued slot is the weight of its tetrahedron (`StarTree.ecoef_star`), and the glued word is one sum
over the colours of the glued tetrahedra (`StarTree.toGlue_closedVal_eq_colSum`).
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

omit hpm in
/-- The kind of a 4-simplex other than the root is the other reflection than its parent's. -/
lemma refl_child {c : Fin #S} (hc : starNode S c ≠ T.root) :
    ((T.toGlue hS col o).kind c).refl = !((T.toGlue hS col o).kind (T.parentIdx c)).refl := by
  simp only [toGlue]
  rw [T.depth_of_ne_root (starNode_mem S c) hc, ← T.starNode_parentIdx hc]
  rcases Nat.mod_two_eq_zero_or_one (T.depth (starNode S (T.parentIdx c))) with h | h
  · have : (T.depth (starNode S (T.parentIdx c)) + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : ¬ (T.depth (starNode S (T.parentIdx c)) + 1) % 2 = 1 := by omega
    simp [h, this]

omit hpm in
/-- **Through an uncrossed gluing the legs match in order**: the start and end legs of the parent's slot are the end
and start legs of the child's slot. -/
lemma legs_parent_eq {c : Fin #S} (hc : starNode S c ≠ T.root) (hx : T.xUp hS c = false) :
    (T.toGlue hS col o).src (T.parentIdx c) (T.pslot hS c) = (T.toGlue hS col o).tgt c (T.cslot hS c) ∧
      (T.toGlue hS col o).tgt (T.parentIdx c) (T.pslot hS c) = (T.toGlue hS col o).src c (T.cslot hS c) := by
  have hk := T.isKid_parent hS hc
  have ht4 : #(T.upTet c) = 4 := T.parent_tet _ (starNode_mem S c) hc
  have htc : slotTet (starNode S c) (hS _ (starNode_mem S c)) (T.cslot hS c) = T.upTet c := by
    unfold cslot
    exact slotTet_slotOf _ _ (by rw [upTet]; exact Finset.inter_subset_left) ht4
  have htp : slotTet (starNode S (T.parentIdx c)) (hS _ (starNode_mem S _)) (T.pslot hS c) = T.upTet c := by
    rw [← hk.2.2, upTet, T.starNode_parentIdx hc]
  have hpar : ((T.pslot hS c : Fin 5) : ℕ) % 2 = ((T.cslot hS c : Fin 5) : ℕ) % 2 := by
    simpa [xUp] using hx
  have hrefl := T.refl_child hS col o hc
  have eqf : ∀ (u : Finset V) (hu : #u = 4) (j : Fin 4), u = T.upTet c →
      u.erase (u.orderEmbOfFin hu j) = (T.upTet c).erase ((T.upTet c).orderEmbOfFin ht4 j) := by
    rintro u hu j rfl; rfl
  have face : ∀ (x : Fin #S) (mx : Fin 5), slotTet (starNode S x) (hS _ (starNode_mem S x)) mx = T.upTet c →
      ∀ j : Fin 4, tetFace (starNode S x) (hS _ (starNode_mem S x)) mx j =
        (T.upTet c).erase ((T.upTet c).orderEmbOfFin ht4 j) := by
    intro x mx hx j
    rw [tetFace_eq]; exact eqf _ _ j hx
  have hLp := slotLow_vert col _ (hS _ (starNode_mem S (T.parentIdx c))) (T.pslot hS c)
  have hUp := slotUp_vert col _ (hS _ (starNode_mem S (T.parentIdx c))) (T.pslot hS c)
  have hLc := slotLow_vert col _ (hS _ (starNode_mem S c)) (T.cslot hS c)
  have hUc := slotUp_vert col _ (hS _ (starNode_mem S c)) (T.cslot hS c)
  simp only [face _ _ htp, face _ _ htc, hpar] at hLp hUp hLc hUc
  have eJp : (T.toGlue hS col o).J (T.parentIdx c) =
      revJ (vertJ col (starNode S (T.parentIdx c)) (hS _ (starNode_mem S _))) := rfl
  have eJc : (T.toGlue hS col o).J c = revJ (vertJ col (starNode S c) (hS _ (starNode_mem S _))) := rfl
  simp only [GlueTree.src, GlueTree.tgt, NodeKind.slotSrc, NodeKind.slotTgt, eJp, eJc, hrefl]
  cases ((T.toGlue hS col o).kind (T.parentIdx c)).refl <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLp, hUp, hLc, hUc] <;>
    exact ⟨trivial, trivial⟩

omit hpm in
/-- The legs of a slot of any kind are triads with an admissible tetrahedron colour, at both ends. -/
lemma kind_triads (κ : NodeKind) {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ} (hT : Net15jAdmissible J I) (m : Fin 5) :
    IsTriad (κ.slotSrc J m).1 (κ.slotSrc J m).2 (I m) ∧ IsTriad (κ.slotTgt J m).1 (κ.slotTgt J m).2 (I m) := by
  obtain ⟨hl, hu⟩ := slot_triads J I hT m
  unfold NodeKind.slotSrc NodeKind.slotTgt
  split_ifs
  · exact ⟨hu, hl⟩
  · exact ⟨hl, hu⟩

omit hpm in
/-- **The assignment of a colouring of the tetrahedra**: at each glued slot, the channels of the colour of its
tetrahedron at the start and the end legs. -/
noncomputable def gOf (col' : Finset V → ℕ) (x : Fin #S × Fin 5) : ℕ × ℕ :=
  if x.2 ∈ (T.toGlue hS col o).kidSet x.1 then
    (arms15 ((T.toGlue hS col o).src x.1 x.2).1 ((T.toGlue hS col o).src x.1 x.2).2
        (col' (slotTet (starNode S x.1) (hS _ (starNode_mem S x.1)) x.2)),
      arms15 ((T.toGlue hS col o).tgt x.1 x.2).1 ((T.toGlue hS col o).tgt x.1 x.2).2
        (col' (slotTet (starNode S x.1) (hS _ (starNode_mem S x.1)) x.2)))
  else (0, 0)

/-- **On the assignment of a colouring, the slot words of an uncrossed node are the dumbbells of the colouring**: the
colouring `col'` agrees with `col` on the tetrahedra of the node not glued, and is admissible at the node. -/
theorem vWords_gOf (θ₀ : ℝ) (col' : Finset V → ℕ) (c : Fin #S)
    (hx : starNode S c = T.root ∨ T.xUp hS c = false)
    (hagree : ∀ m, col' (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) =
      col (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) ∨ m ∈ (T.toGlue hS col o).kidSet c ∨
        (starNode S c ≠ T.root ∧ m = T.cslot hS c))
    (hadm : ∀ n : Fin #S, Net15jAdmissible ((T.toGlue hS col o).J n)
      (revI (vertI col' (starNode S n) (hS _ (starNode_mem S n))))) :
    T.vWords hS col o θ₀ (T.gOf hS col o col') c =
      ((T.toGlue hS col o).kind c).colDumb ((T.toGlue hS col o).J c)
        (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c)))) θ₀ := by
  funext m
  have hI' : ∀ n m, revI (vertI col' (starNode S n) (hS _ (starNode_mem S n))) m =
      col' (slotTet (starNode S n) (hS _ (starNode_mem S n)) m) := fun n m => revI_vertI_apply _ _ _ m
  unfold vWords
  by_cases hm : m ∈ (T.toGlue hS col o).kidSet c
  · simp only [hm, ↓reduceIte, GlueTree.chanDumb, gOf]
    obtain ⟨t1, t2⟩ := kind_triads ((T.toGlue hS col o).kind c) (hadm c) m
    rw [hI'] at t1 t2
    obtain ⟨e1, -, -⟩ := t1.arms
    obtain ⟨e2, -, -⟩ := t2.arms
    exact NodeKind.dumb_eq_colDumb _ _ θ₀ m (by unfold arms15 at *; unfold GlueTree.src at *; omega)
      (by unfold arms15 at *; unfold GlueTree.tgt at *; omega)
      (by unfold arms15 at *; unfold GlueTree.src GlueTree.tgt at *; omega)
      (by rw [hI']; unfold arms15 at *; unfold GlueTree.src at *; omega)
  · simp only [hm, ↓reduceIte]
    by_cases hp : starNode S c ≠ T.root ∧ m = T.cslot hS c
    · simp only [hp, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      obtain ⟨hcr, rfl⟩ := hp
      have hxf : T.xUp hS c = false := hx.resolve_left hcr
      obtain ⟨hsrc, htgt⟩ := T.legs_parent_eq hS col o hcr hxf
      have hk := T.isKid_parent hS hcr
      have hpm' : T.pslot hS c ∈ (T.toGlue hS col o).kidSet (T.parentIdx c) :=
        (T.toGlue_kidSet hS col o).2 ⟨c, hk⟩
      have htet : slotTet (starNode S (T.parentIdx c)) (hS _ (starNode_mem S _)) (T.pslot hS c) =
          slotTet (starNode S c) (hS _ (starNode_mem S c)) (T.cslot hS c) := by
        exact (T.toGlue_kid hS col o (T.kid_parent hS col o hpm hcr)).2.symm
      obtain ⟨t1, t2⟩ := kind_triads ((T.toGlue hS col o).kind c) (hadm c) (T.cslot hS c)
      rw [hI'] at t1 t2
      obtain ⟨e1, -, -⟩ := t1.arms
      obtain ⟨e2, -, -⟩ := t2.arms
      simp only [GlueTree.crossDumb, legCross, hxf, Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, gOf, hpm',
        GlueTree.endChan, NodeKind.colDumb, NodeKind.dumb, hsrc, htgt, htet]
      simp only [GlueTree.src, GlueTree.tgt]
      set κ := (T.toGlue hS col o).kind c
      set Jc := (T.toGlue hS col o).J c
      set e := col' (slotTet (starNode S c) (hS _ (starNode_mem S c)) (T.cslot hS c))
      have key : ((κ.slotSrc Jc (T.cslot hS c)).1 + (κ.slotSrc Jc (T.cslot hS c)).2 -
          ((κ.slotTgt Jc (T.cslot hS c)).1 + (κ.slotTgt Jc (T.cslot hS c)).2 -
            2 * arms15 (κ.slotTgt Jc (T.cslot hS c)).1 (κ.slotTgt Jc (T.cslot hS c)).2 e)) / 2 =
          arms15 (κ.slotSrc Jc (T.cslot hS c)).1 (κ.slotSrc Jc (T.cslot hS c)).2 e := by
        unfold arms15 at *; omega
      rw [key, hI']
    · simp only [hp, ↓reduceIte, GlueTree.nodeDumb, NodeKind.colDumb]
      have hc : col' (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) =
          col (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) := by
        rcases hagree m with h | h | h
        · exact h
        · exact absurd h hm
        · exact absurd h hp
      rw [hI', hc]
      rfl

omit hpm in
/-- The 15j network reads its colouring only on the triangles. -/
lemma net15jQ_congr {k : Type*} [Field k] (q : kˣ) (a : k) {J J' : Finset (Fin 5) → ℕ} (I : Fin 5 → ℕ)
    (h : ∀ x y z : Fin 5, J {x, y, z} = J' {x, y, z}) : net15jQ q a J I = net15jQ q a J' I := by
  unfold net15jQ; simp only [h]

omit hpm in
/-- Admissibility reads the colouring only on the triangles. -/
lemma net15jAdmissible_congr {J J' : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ}
    (h : ∀ x y z : Fin 5, J {x, y, z} = J' {x, y, z}) : Net15jAdmissible J I ↔ Net15jAdmissible J' I := by
  unfold Net15jAdmissible; simp only [h]

omit hpm in
/-- Colourings that agree on the triangles give the same reversed local colouring on the triangles. -/
lemma revJ_vertJ_congr {col' : Finset V → ℕ} (htri : ∀ F : Finset V, #F ≤ 3 → col' F = col F) (s : Finset V)
    (h : #s = 5) (x y z : Fin 5) : revJ (vertJ col s h) {x, y, z} = revJ (vertJ col' s h) {x, y, z} := by
  simp only [revJ_vertJ_apply]
  refine (htri _ ?_).symm
  rw [Finset.card_map, Finset.card_map]
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))

/-- **An uncrossed node on the assignment of a colouring is the Crane–Yetter vertex of that colouring** at
`θ₀ = -π/r`: for a colouring `col'` that agrees with `col` on the triangles and on the tetrahedra of the node not
glued, admissible at every node and within the level with its reversed local colourings admissible. -/
theorem vVal_gOf {r : ℕ} (hr : 2 ≤ r) (col' : Finset V → ℕ) (c : Fin #S)
    (hx : starNode S c = T.root ∨ T.xUp hS c = false)
    (htri : ∀ F : Finset V, #F ≤ 3 → col' F = col F)
    (hagree : ∀ m, col' (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) =
      col (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) ∨ m ∈ (T.toGlue hS col o).kidSet c ∨
        (starNode S c ≠ T.root ∧ m = T.cslot hS c))
    (hadm : ∀ n : Fin #S, Net15jAdmissible ((T.toGlue hS col o).J n)
      (revI (vertI col' (starNode S n) (hS _ (starNode_mem S n)))))
    (hinv : ((T.toGlue hS col o).kind c).inv = true ↔ o (starNode S c) ≠ 1)
    (hT : Net15jAdmissible (vertJ col' (starNode S c) (hS _ (starNode_mem S c)))
      (vertI col' (starNode S c) (hS _ (starNode_mem S c))))
    (hJ : ∀ F, revJ (vertJ col' (starNode S c) (hS _ (starNode_mem S c))) F ≤ r - 2)
    (hI : ∀ m, revI (vertI col' (starNode S c) (hS _ (starNode_mem S c))) m ≤ r - 2)
    (hq : ∀ a b e : ℕ, IsTriad a b e → a ≤ r - 2 → b ≤ r - 2 → e ≤ r - 2 → qAdm r a b e) :
    T.vVal hS col o (-(Real.pi / r)) (T.gOf hS col o col') c = cyVertexAt r col' (starNode S c) (o (starNode S c)) := by
  have hJJ := revJ_vertJ_congr col htri (starNode S c) (hS _ (starNode_mem S c))
  have hadm' : Net15jAdmissible (revJ (vertJ col' (starNode S c) (hS _ (starNode_mem S c))))
      (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c)))) :=
    (net15jAdmissible_congr hJJ).1 (hadm c)
  have eJ : (T.toGlue hS col o).J c = revJ (vertJ col (starNode S c) (hS _ (starNode_mem S c))) := rfl
  unfold vVal
  rw [T.vWords_gOf hS col o hpm _ col' c hx hagree hadm, NodeKind.closedVal_word_colDumb _ _ _ (hadm c), eJ,
    net15jQ_congr _ _ _ hJJ, ← NodeKind.closedVal_word_colDumb _ _ _ hadm']
  obtain ⟨q4t, q2t, q4b, q2b, q1t, q0t, q3t, q1b, q0b, q3b⟩ := hadm'
  have hb : ∀ F, revJ (vertJ col' (starNode S c) (hS _ (starNode_mem S c))) F ≤ r - 2 := hJ
  exact NodeKind.closedVal_word_colDumb_cyVertexAt _ hr col' (starNode S c) (hS _ (starNode_mem S c)) _ hinv hT hJ hI
    (hq _ _ _ q3b (hb _) (hb _) (hI _)) (hq _ _ _ q0b (hb _) (hb _) (hI _)) (hq _ _ _ q1b (hb _) (hb _) (hI _))
    (hq _ _ _ q3t (hb _) (hb _) (hI _)) (hq _ _ _ q0t (hb _) (hb _) (hI _)) (hq _ _ _ q1t (hb _) (hb _) (hI _))
    (hq _ _ _ q2b (hb _) (hb _) (hI _)) (hq _ _ _ q2t (hb _) (hb _) (hI _)) (hq _ _ _ q4b (hb _) (hb _) (hI _))
    (hq _ _ _ q4t (hb _) (hb _) (hI _))

end StarTree

section ecoefRoot

/-- **The coefficient of a glued slot on the channel pair of a colour** at `θ₀ = -π/r`: `Δ_e / (θ(start legs, e)
θ(end legs, e))`. -/
lemma _root_.Lightlike.TV.GlueTree.ecoef_pairOf_root {N : ℕ} (G : GlueTree N) {r : ℕ} (hr : 2 ≤ r)
    {x : Fin N × Fin 5} (hk : (G.kid x.1 x.2).isSome) {e : ℕ}
    (h1 : qAdm r (G.src x.1 x.2).1 (G.src x.1 x.2).2 e) (h2 : qAdm r (G.tgt x.1 x.2).1 (G.tgt x.1 x.2).2 e) :
    G.ecoef (-(Real.pi / r)) x (G.pairOf x e) =
      ((tlDelta r e / (tlTheta r (G.src x.1 x.2).1 (G.src x.1 x.2).2 e *
        tlTheta r (G.tgt x.1 x.2).1 (G.tgt x.1 x.2).2 e) : ℝ) : ℂ) := by
  have t1 := h1; have t2 := h2
  unfold qAdm Lightlike.Pentagon.Tri at t1 t2
  have ea : (G.src x.1 x.2).1 + (G.src x.1 x.2).2 - 2 * arms15 (G.src x.1 x.2).1 (G.src x.1 x.2).2 e = e := by
    unfold arms15; omega
  have eb : (G.tgt x.1 x.2).1 + (G.tgt x.1 x.2).2 - 2 * arms15 (G.tgt x.1 x.2).1 (G.tgt x.1 x.2).2 e = e := by
    unfold arms15; omega
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.1 hk
  unfold GlueTree.ecoef GlueTree.pairOf
  rw [hval]
  simp only [ea, eb, ↓reduceIte]
  have key := slotCoef_root_tl hr (a := (G.src x.1 x.2).1) (b := (G.src x.1 x.2).2) (c := (G.tgt x.1 x.2).1)
    (d := (G.tgt x.1 x.2).2) (i := arms15 (G.src x.1 x.2).1 (G.src x.1 x.2).2 e)
    (j := arms15 (G.tgt x.1 x.2).1 (G.tgt x.1 x.2).2 e) (by unfold arms15; omega) (by unfold arms15; omega)
    (by unfold arms15; omega) (by unfold arms15; omega) (by rw [ea, eb]) (by rw [ea]; exact h1) (by rw [eb]; exact h2)
  rw [ea] at key
  exact key

end ecoefRoot

section tetWeight

variable {S : Finset (Finset V)} (T : StarTree S) (hS : ∀ s ∈ S, #s = 5) (col : Finset V → ℕ) (o : Finset V → ℤ)

/-- **The coefficient of a glued slot of an edge star is the weight of its tetrahedron** at `θ₀ = -π/r`, for a colouring
`col'` with the colour `e` on the tetrahedron and the colours of `col` on the triangles. -/
theorem StarTree.ecoef_star {r : ℕ} (hr : 2 ≤ r) {n : Fin #S} {m : Fin 5} (hm : m ∈ (T.toGlue hS col o).kidSet n)
    (col' : Finset V → ℕ) (htri : ∀ F : Finset V, #F ≤ 3 → col' F = col F) {e : ℕ}
    (he : col' (slotTet (starNode S n) (hS _ (starNode_mem S n)) m) = e)
    (h1 : qAdm r ((T.toGlue hS col o).src n m).1 ((T.toGlue hS col o).src n m).2 e)
    (h2 : qAdm r ((T.toGlue hS col o).tgt n m).1 ((T.toGlue hS col o).tgt n m).2 e) :
    (T.toGlue hS col o).ecoef (-(Real.pi / r)) (n, m) ((T.toGlue hS col o).pairOf (n, m) e) =
      (cyTetWeight r col' (slotTet (starNode S n) (hS _ (starNode_mem S n)) m) : ℂ) := by
  have hk : ((T.toGlue hS col o).kid n m).isSome := (Finset.mem_filter.1 hm).2
  rw [(T.toGlue hS col o).ecoef_pairOf_root hr (x := (n, m)) hk h1 h2]
  have ht4 := card_slotTet (starNode S n) (hS _ (starNode_mem S n)) m
  set t := slotTet (starNode S n) (hS _ (starNode_mem S n)) m with htdef
  have hf : ∀ j : Fin 4, col' (t.erase (t.orderEmbOfFin ht4 j)) =
      col (tetFace (starNode S n) (hS _ (starNode_mem S n)) m j) := by
    intro j
    rw [tetFace_eq]
    refine htri _ ?_
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ _), ht4]
  unfold cyTetWeight
  simp only [ht4, ↓reduceDIte, he, hf]
  have eJ : (T.toGlue hS col o).J n = revJ (vertJ col (starNode S n) (hS _ (starNode_mem S n))) := rfl
  have th : ∀ a b : ℕ, tlTheta r e a b = tlTheta r a b e := fun a b =>
    (tlTheta_swap12 r a e b).trans (tlTheta_swap23 r a b e)
  have s02 := tlTheta_swap12 r (col (tetFace (starNode S n) (hS _ (starNode_mem S n)) m 0))
    (col (tetFace (starNode S n) (hS _ (starNode_mem S n)) m 2)) e
  have s13 := tlTheta_swap12 r (col (tetFace (starNode S n) (hS _ (starNode_mem S n)) m 1))
    (col (tetFace (starNode S n) (hS _ (starNode_mem S n)) m 3)) e
  simp only [GlueTree.src, GlueTree.tgt, NodeKind.slotSrc, NodeKind.slotTgt, eJ, slotLow_vert, slotUp_vert]
  split_ifs <;> simp only [th, s02, s13] <;> push_cast <;> ring

/-- **The glued word of an edge star as one sum over the colours of its glued tetrahedra** at `θ₀ = -π/r`: the sum
over the assignments of colours within the level to the glued slots of the product of the slot coefficients (the
weights of the tetrahedra, `StarTree.ecoef_star`) times the product over all 4-simplices of the closed nodes on the
channel pairs of these colours (the Crane–Yetter vertices where uncrossed, `StarTree.vVal_gOf`). -/
theorem StarTree.toGlue_closedVal_eq_colSum
    (hpm : ∀ t : Finset V, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t ⊆ a → t ⊆ b → t ⊆ c → #t = 4 → a = b ∨ a = c ∨ b = c)
    (hT : ∀ n, Net15jAdmissible ((T.toGlue hS col o).J n) ((T.toGlue hS col o).I n)) {r : ℕ} (hr3 : 3 ≤ r)
    (hJ : ∀ n s, (T.toGlue hS col o).J n s ≤ r - 2) (hI : ∀ n m, (T.toGlue hS col o).I n m ≤ r - 2)
    (n₀ : Fin #S) (hn₀ : starNode S n₀ = T.root) (d : ℕ) (hd : ∀ c : Fin #S, T.depth (starNode S c) < d) :
    closedVal (((T.toGlue hS col o).kind n₀).word ((T.toGlue hS col o).J n₀) (-(Real.pi / r))
        (fun m => if m ∈ (T.toGlue hS col o).kidSet n₀ then (T.toGlue hS col o).glueD (-(Real.pi / r)) d n₀ m
          else (T.toGlue hS col o).nodeDumb (-(Real.pi / r)) n₀ m)) =
      ∑ e ∈ asgn ((T.toGlue hS col o).subE d n₀) ((T.toGlue hS col o).colSet r) 0,
        (∏ x ∈ (T.toGlue hS col o).subE d n₀,
          (T.toGlue hS col o).ecoef (-(Real.pi / r)) x ((T.toGlue hS col o).pairOf x (e x))) *
        ∏ c : Fin #S, T.vVal hS col o (-(Real.pi / r))
          (fun x => if x ∈ (T.toGlue hS col o).subE d n₀ then (T.toGlue hS col o).pairOf x (e x) else (0, 0)) c := by
  have hθ₀ : IsRootAngle r (-(Real.pi / r)) := Or.inr rfl
  rw [T.toGlue_closedVal_eq_flat hS col o hpm hT hθ₀ hr3 hJ hI d n₀,
    (T.toGlue hS col o).sum_asgn_eq_sum_col r _ _ (fun x _ p hp => by
      unfold GlueTree.ecoef
      cases (T.toGlue hS col o).kid x.1 x.2 with
      | none => rfl
      | some _ =>
        unfold GlueTree.Match at hp
        simp only [hp, ↓reduceIte])]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [T.nodesVal_root_eq_prod hS col o hpm _ _ n₀ hn₀ d hd]

end tetWeight

section ranges

/-- **The colours of a glued slot are the admissible colours within the level**: those `e < r - 1` admissible with
the start legs and with the end legs. -/
lemma _root_.Lightlike.TV.GlueTree.colSet_eq {N : ℕ} (G : GlueTree N) {r : ℕ} (hr : 2 ≤ r) (x : Fin N × Fin 5) :
    G.colSet r x = (Finset.range (r - 1)).filter fun e =>
      qAdm r (G.src x.1 x.2).1 (G.src x.1 x.2).2 e ∧ qAdm r (G.tgt x.1 x.2).1 (G.tgt x.1 x.2).2 e := by
  ext e
  rw [Finset.mem_filter, Finset.mem_range]
  simp only [GlueTree.colSet, Finset.mem_image, Finset.mem_filter, GlueTree.edgeChan, Finset.mem_product,
    GlueTree.Match, Prod.exists]
  unfold qAdm Lightlike.Pentagon.Tri
  constructor
  · rintro ⟨i, j, ⟨⟨hi, hj⟩, hm⟩, rfl⟩
    simp only [Finset.mem_range] at hi hj hm
    generalize (G.src x.1 x.2).1 = a at *
    generalize (G.src x.1 x.2).2 = b at *
    generalize (G.tgt x.1 x.2).1 = c at *
    generalize (G.tgt x.1 x.2).2 = d at *
    have := min_le_left a b; have := min_le_right a b; have := min_le_left c d; have := min_le_right c d
    refine ⟨by omega, ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega, by omega, by omega⟩,
      by omega⟩⟩
  · rintro ⟨he, h1, h2⟩
    refine ⟨((G.src x.1 x.2).1 + (G.src x.1 x.2).2 - e) / 2, ((G.tgt x.1 x.2).1 + (G.tgt x.1 x.2).2 - e) / 2,
      ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_range]; omega
    · omega
    · omega

/-- **A sum over assignments widens** to larger value sets when the added terms vanish. -/
lemma sum_asgn_widen {ι β M : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β] [AddCommMonoid M] (E : Finset ι)
    {A B : ι → Finset β} (b₀ : β) (hAB : ∀ x ∈ E, A x ⊆ B x) (F : (ι → β) → M)
    (hF : ∀ g ∈ asgn E B b₀, g ∉ asgn E A b₀ → F g = 0) :
    ∑ g ∈ asgn E A b₀, F g = ∑ g ∈ asgn E B b₀, F g := by
  refine Finset.sum_subset (fun g hg => ?_) hF
  simp only [asgn, Fintype.mem_piFinset] at hg ⊢
  intro x
  by_cases hx : x ∈ E
  · have := hg x; simp only [hx, ↓reduceIte] at this ⊢; exact hAB x hx this
  · have := hg x; simp only [hx, ↓reduceIte] at this ⊢; exact this

end ranges

end Lightlike.TV
