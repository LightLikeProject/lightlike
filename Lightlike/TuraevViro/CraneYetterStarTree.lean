import Lightlike.TuraevViro.CraneYetterGlueFlat
import Lightlike.TuraevViro.CraneYetterNodeVertex

/-!
# The slots of the node of a 4-simplex, in the labels of the complex

The node of a 4-simplex `s` of a coloured complex carries the reversed local colouring of `s`
(`NodeKind.closedVal_word_colDumb_cyVertexAt`). Its slot `m̂` is the tetrahedron `t = s ∖ {v (rev m)}` of `s`, and its
leg pairs are faces of `t` named by the order of the vertices of `t` alone (`tetFace_eq`): the lower legs are the faces
opposite the second and the fourth vertex of `t`, the upper legs those opposite the first and the third, in this order
for `m` even and both swapped for `m` odd (`slotLow_vert`, `slotUp_vert`). So two 4-simplices through `t` have the same
leg pairs at `t`, crossed exactly when their slot indices differ in parity.

Along a rooted tree on the 4-simplices of an edge star (`StarTree`: a parent sharing a tetrahedron, of smaller rank, as
a shelling of the link gives it) the nodes form a glued family (`StarTree.toGlue`: reflected at odd depth, mirrored by
the orientation) whose glued slots fit (`toGlue_fits`), which is a tree below every node (`toGlue_isTreeAt`) and, when
every tetrahedron lies in at most two 4-simplices of the star, glues no child at the slot it is opened at
(`toGlue_hcons`). So its glued word is one sum over the channel pairs of the glued slots (`toGlue_closedVal_eq_flat`).
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {V : Type*} [LinearOrder V]

section starLegs

variable (col : Finset V → ℕ) (s : Finset V) (h : #s = 5)

/-- **The sorted vertices of a tetrahedron of a 4-simplex**: those of the 4-simplex, the removed one skipped. -/
lemma orderEmbOfFin_erase (k : Fin 5) (ht : #(s.erase (s.orderEmbOfFin h k)) = 4) :
    ⇑((s.erase (s.orderEmbOfFin h k)).orderEmbOfFin ht) = fun j => s.orderEmbOfFin h (k.succAbove j) := by
  symm
  refine Finset.orderEmbOfFin_unique ht (fun j => ?_) ((s.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove k))
  refine Finset.mem_erase.2 ⟨fun he => Fin.succAbove_ne k j ((s.orderEmbOfFin h).injective he), ?_⟩
  exact Finset.orderEmbOfFin_mem s h _

/-- The face opposite the vertex `j` of the tetrahedron of the slot `m̂` of `s`, in the labels of the complex. -/
def tetFace (m : Fin 5) (j : Fin 4) : Finset V :=
  ((Finset.univ.erase (Fin.rev m)).erase ((Fin.rev m).succAbove j)).map (s.orderEmbOfFin h).toEmbedding

/-- The tetrahedron of the slot `m̂` of `s`. -/
def slotTet (m : Fin 5) : Finset V := s.erase (s.orderEmbOfFin h (Fin.rev m))

/-- The tetrahedron of a slot has four vertices. -/
lemma card_slotTet (m : Fin 5) : #(slotTet s h m) = 4 := by
  unfold slotTet
  rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s h _), h]

/-- **The face of a slot is named by the tetrahedron alone**: the face of the tetrahedron opposite its `j`-th vertex in
its own order. -/
theorem tetFace_eq (m : Fin 5) (j : Fin 4) :
    tetFace s h m j = (slotTet s h m).erase ((slotTet s h m).orderEmbOfFin (card_slotTet s h m) j) := by
  have e := orderEmbOfFin_erase s h (Fin.rev m) (card_slotTet s h m)
  unfold slotTet at e ⊢
  rw [show ((s.erase (s.orderEmbOfFin h (Fin.rev m))).orderEmbOfFin _ j) =
    s.orderEmbOfFin h ((Fin.rev m).succAbove j) from congrFun e j]
  unfold tetFace
  set v := s.orderEmbOfFin h with hv
  have hs : s = Finset.univ.map v.toEmbedding := by rw [hv, Finset.map_orderEmbOfFin_univ]
  clear_value v
  conv_rhs => rw [hs]
  rw [← RelEmbedding.coe_toEmbedding, ← Finset.map_erase, ← Finset.map_erase]

/-- A face of the reversed local colouring is the colour of its image under the reversed sorted vertices. -/
lemma revJ_vertJ_apply (F : Finset (Fin 5)) :
    revJ (vertJ col s h) F = col ((F.map Fin.revPerm.toEmbedding).map (s.orderEmbOfFin h).toEmbedding) := rfl

/-- **The lower legs of a slot of the node of a 4-simplex**: the faces of its tetrahedron opposite the second and the
fourth vertex, in this order for `m` even and swapped for `m` odd. -/
theorem slotLow_vert (m : Fin 5) :
    slotLow (revJ (vertJ col s h)) m = if (m : ℕ) % 2 = 1 then (col (tetFace s h m 3), col (tetFace s h m 1))
      else (col (tetFace s h m 1), col (tetFace s h m 3)) := by
  unfold tetFace
  split_ifs with hpar <;> fin_cases m <;> simp at hpar <;>
    exact Prod.ext (congrArg (fun F : Finset (Fin 5) => col (F.map (s.orderEmbOfFin h).toEmbedding)) (by decide))
      (congrArg (fun F : Finset (Fin 5) => col (F.map (s.orderEmbOfFin h).toEmbedding)) (by decide))

/-- **The upper legs of a slot of the node of a 4-simplex**: the faces of its tetrahedron opposite the first and the
third vertex, in this order for `m` even and swapped for `m` odd. -/
theorem slotUp_vert (m : Fin 5) :
    slotUp (revJ (vertJ col s h)) m = if (m : ℕ) % 2 = 1 then (col (tetFace s h m 2), col (tetFace s h m 0))
      else (col (tetFace s h m 0), col (tetFace s h m 2)) := by
  unfold tetFace
  split_ifs with hpar <;> fin_cases m <;> simp at hpar <;>
    exact Prod.ext (congrArg (fun F : Finset (Fin 5) => col (F.map (s.orderEmbOfFin h).toEmbedding)) (by decide))
      (congrArg (fun F : Finset (Fin 5) => col (F.map (s.orderEmbOfFin h).toEmbedding)) (by decide))

/-- The tetrahedron colour of a slot of the node of a 4-simplex is the colour of its tetrahedron. -/
lemma revI_vertI_apply (m : Fin 5) : revI (vertI col s h) m = col (slotTet s h m) := rfl

/-- The start width of a slot of the node of a 4-simplex is the sum of the colours of the faces of its tetrahedron
opposite the second and the fourth vertex. -/
lemma lowW_vert (m : Fin 5) {t : Finset V} (ht : #t = 4) (htm : slotTet s h m = t) :
    Blk15.lowW (revJ (vertJ col s h)) m =
      col (t.erase (t.orderEmbOfFin ht 1)) + col (t.erase (t.orderEmbOfFin ht 3)) := by
  subst htm
  unfold Blk15.lowW
  rw [slotLow_vert, tetFace_eq, tetFace_eq]
  split_ifs <;> ring

/-- The end width of a slot of the node of a 4-simplex is the sum of the colours of the faces of its tetrahedron
opposite the first and the third vertex. -/
lemma upW_vert (m : Fin 5) {t : Finset V} (ht : #t = 4) (htm : slotTet s h m = t) :
    Blk15.upW (revJ (vertJ col s h)) m =
      col (t.erase (t.orderEmbOfFin ht 0)) + col (t.erase (t.orderEmbOfFin ht 2)) := by
  subst htm
  unfold Blk15.upW
  rw [slotUp_vert, tetFace_eq, tetFace_eq]
  split_ifs <;> ring

/-- The slot of a 4-simplex at one of its tetrahedra. -/
noncomputable def slotOf (t : Finset V) : Fin 5 :=
  if hx : ∃ k, s.orderEmbOfFin h k ∉ t then Fin.rev (Classical.choose hx) else 0

/-- **The slot at a tetrahedron is that tetrahedron.** -/
lemma slotTet_slotOf {t : Finset V} (hts : t ⊆ s) (ht : #t = 4) : slotTet s h (slotOf s h t) = t := by
  have hx : ∃ k, s.orderEmbOfFin h k ∉ t := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have : s ⊆ t := by
      intro x hx
      obtain ⟨k, rfl⟩ : ∃ k, s.orderEmbOfFin h k = x := by
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin s h] at hx; exact hx
      exact hall k
    have := Finset.card_le_card this
    omega
  unfold slotOf slotTet
  simp only [hx, ↓reduceDIte, Fin.rev_rev]
  symm
  refine Finset.eq_of_subset_of_card_le (fun x hxt => Finset.mem_erase.2 ⟨?_, hts hxt⟩) ?_
  · rintro rfl; exact Classical.choose_spec hx hxt
  · rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s h _), h, ht]

end starLegs

section starTree

/-- The 4-simplices of a set, numbered. -/
noncomputable def starNode (S : Finset (Finset V)) (n : Fin #S) : Finset V := (S.equivFin.symm n : S)

omit [LinearOrder V] in
/-- A numbered 4-simplex is in the set. -/
lemma starNode_mem (S : Finset (Finset V)) (n : Fin #S) : starNode S n ∈ S := (S.equivFin.symm n).2

omit [LinearOrder V] in
/-- The numbering is injective. -/
lemma starNode_injective (S : Finset (Finset V)) : Function.Injective (starNode S) := fun _ _ hab =>
  (Finset.equivFin S).symm.injective (Subtype.ext hab)

omit [LinearOrder V] in
/-- Every 4-simplex of the set is numbered. -/
lemma exists_starNode {S : Finset (Finset V)} {s : Finset V} (hs : s ∈ S) : ∃ n, starNode S n = s :=
  ⟨S.equivFin ⟨s, hs⟩, by simp [starNode]⟩

/-- **A rooted tree on the 4-simplices of an edge star**, as a shelling of the link gives it: a root, and for every
other 4-simplex a parent sharing a tetrahedron with it, of smaller rank. -/
structure StarTree (S : Finset (Finset V)) where
  /-- The root of the tree. -/
  root : Finset V
  /-- The parent of a 4-simplex. -/
  parent : Finset V → Finset V
  /-- A rank, smaller at the parent (the shelling index). -/
  rank : Finset V → ℕ
  /-- The root is a 4-simplex of the star. -/
  root_mem : root ∈ S
  /-- The parent of a 4-simplex of the star is one. -/
  parent_mem : ∀ s ∈ S, s ≠ root → parent s ∈ S
  /-- A 4-simplex shares a tetrahedron with its parent. -/
  parent_tet : ∀ s ∈ S, s ≠ root → #(s ∩ parent s) = 4
  /-- The parent has the smaller rank. -/
  rank_lt : ∀ s ∈ S, s ≠ root → rank (parent s) < rank s

namespace StarTree

variable {S : Finset (Finset V)} (T : StarTree S)

/-- The depth of a 4-simplex in the tree: the number of steps to the root. -/
noncomputable def depth (s : Finset V) : ℕ :=
  if h : s ∈ S ∧ s ≠ T.root then depth (T.parent s) + 1 else 0
termination_by T.rank s
decreasing_by exact T.rank_lt s h.1 h.2

/-- A 4-simplex other than the root is one deeper than its parent. -/
lemma depth_of_ne_root {s : Finset V} (hs : s ∈ S) (hr : s ≠ T.root) : T.depth s = T.depth (T.parent s) + 1 := by
  rw [depth]
  simp only [hs, ne_eq, hr, not_false_eq_true, and_self, ↓reduceDIte]

end StarTree

end starTree

section toGlue

variable {S : Finset (Finset V)} (T : StarTree S) (hS : ∀ s ∈ S, #s = 5) (col : Finset V → ℕ) (o : Finset V → ℤ)

namespace StarTree

/-- The children of the node `n` through its slot `m`: the 4-simplices whose parent is `n`, meeting it in that slot. -/
def IsKid (n : Fin #S) (m : Fin 5) (c : Fin #S) : Prop :=
  starNode S c ≠ T.root ∧ T.parent (starNode S c) = starNode S n ∧
    starNode S c ∩ starNode S n = slotTet (starNode S n) (hS _ (starNode_mem S n)) m

open scoped Classical in
/-- **The glued family of an edge star along a tree**: the node of each 4-simplex carries its reversed local
colouring, the mirror image when its orientation is not `1`, reflected at odd depth; into the slot of a parent at a
tetrahedron goes its child through that tetrahedron, opened at its own slot there, with the legs crossed when the two
slot indices differ in parity. -/
noncomputable def toGlue : GlueTree #S where
  J n := revJ (vertJ col (starNode S n) (hS _ (starNode_mem S n)))
  I n := revI (vertI col (starNode S n) (hS _ (starNode_mem S n)))
  kind n := ⟨decide (o (starNode S n) ≠ 1), decide (T.depth (starNode S n) % 2 = 1)⟩
  kid n m :=
    if hc : ∃ c, T.IsKid hS n m c then
      some (Classical.choose hc,
        slotOf (starNode S (Classical.choose hc)) (hS _ (starNode_mem S _))
          (slotTet (starNode S n) (hS _ (starNode_mem S n)) m),
        decide ((m : ℕ) % 2 ≠ (slotOf (starNode S (Classical.choose hc)) (hS _ (starNode_mem S _))
          (slotTet (starNode S n) (hS _ (starNode_mem S n)) m) : ℕ) % 2),
        decide ((m : ℕ) % 2 ≠ (slotOf (starNode S (Classical.choose hc)) (hS _ (starNode_mem S _))
          (slotTet (starNode S n) (hS _ (starNode_mem S n)) m) : ℕ) % 2))
    else none

/-- A glued slot holds a child through it, opened at its slot at the same tetrahedron. -/
lemma toGlue_kid {n : Fin #S} {m : Fin 5} {c : Fin #S} {m' : Fin 5} {xl xu : Bool}
    (hk : (T.toGlue hS col o).kid n m = some (c, m', xl, xu)) :
    T.IsKid hS n m c ∧ slotTet (starNode S c) (hS _ (starNode_mem S c)) m' =
      slotTet (starNode S n) (hS _ (starNode_mem S n)) m := by
  simp only [toGlue] at hk
  split_ifs at hk with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl, -, -⟩ := hk
  have hspec := Classical.choose_spec hc
  refine ⟨hspec, slotTet_slotOf _ _ ?_ (card_slotTet _ _ m)⟩
  rw [← hspec.2.2]; exact Finset.inter_subset_left

/-- **The glued family of an edge star fits**: a child through a tetrahedron is one deeper, so of the other reflection,
and both slots at the tetrahedron have the same face sums. -/
theorem toGlue_fits : (T.toGlue hS col o).Fits := by
  intro n m c m' xl xu hk
  obtain ⟨⟨hcr, hcp, -⟩, htet⟩ := T.toGlue_kid hS col o hk
  have hd : T.depth (starNode S c) = T.depth (starNode S n) + 1 := by
    rw [T.depth_of_ne_root (starNode_mem S c) hcr, hcp]
  set t := slotTet (starNode S n) (hS _ (starNode_mem S n)) m with htdef
  have ht : #t = 4 := card_slotTet _ _ m
  have l1 := lowW_vert col (starNode S n) (hS _ (starNode_mem S n)) m ht htdef.symm
  have u1 := upW_vert col (starNode S n) (hS _ (starNode_mem S n)) m ht htdef.symm
  have l2 := lowW_vert col (starNode S c) (hS _ (starNode_mem S c)) m' ht htet
  have u2 := upW_vert col (starNode S c) (hS _ (starNode_mem S c)) m' ht htet
  simp only [GlueTree.srcW, GlueTree.tgtW, NodeKind.srcW_eq, NodeKind.tgtW_eq, toGlue, hd]
  rcases Nat.mod_two_eq_zero_or_one (T.depth (starNode S n)) with h0 | h0
  · have h1 : (T.depth (starNode S n) + 1) % 2 = 1 := by omega
    simp only [h0, h1, zero_ne_one, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [l1, l2], by rw [u1, u2]⟩
  · have h1 : ¬ (T.depth (starNode S n) + 1) % 2 = 1 := by omega
    simp only [h0, h1, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [u1, u2], by rw [l1, l2]⟩

/-- **Descent in the tree**: `Desc x c` when `c` is reached from `x` by steps to the parent, each from a 4-simplex other
than the root. -/
inductive Desc : Finset V → Finset V → Prop
  | refl (c : Finset V) : Desc c c
  | step {x c : Finset V} : x ∈ S → x ≠ T.root → Desc (T.parent x) c → Desc x c

/-- A descent is trivial or starts with a step to the parent. -/
lemma Desc.cases_eq {x c : Finset V} (h : T.Desc x c) :
    x = c ∨ (x ∈ S ∧ x ≠ T.root ∧ T.Desc (T.parent x) c) := by
  cases h with
  | refl => exact Or.inl rfl
  | step hx hr h => exact Or.inr ⟨hx, hr, h⟩

/-- The rank does not drop along a descent. -/
lemma Desc.rank_le {x c : Finset V} (h : T.Desc x c) : T.rank c ≤ T.rank x := by
  induction h with
  | refl => exact le_rfl
  | step hx hr _ ih => exact le_trans ih (T.rank_lt _ hx hr).le

/-- Two descents from the same 4-simplex are nested. -/
lemma Desc.total {x c₁ c₂ : Finset V} (h₁ : T.Desc x c₁) (h₂ : T.Desc x c₂) : T.Desc c₁ c₂ ∨ T.Desc c₂ c₁ := by
  induction h₁ with
  | refl => exact Or.inl h₂
  | @step x c hx hr h ih =>
    cases h₂ with
    | refl => exact Or.inr (Desc.step hx hr h)
    | step _ _ h' => exact ih h'

/-- The tetrahedron of a slot determines the slot. -/
lemma slotTet_injective {s : Finset V} (h : #s = 5) : Function.Injective (slotTet s h) := by
  intro m m' e
  unfold slotTet at e
  have hm : s.orderEmbOfFin h (Fin.rev m) ∉ s.erase (s.orderEmbOfFin h (Fin.rev m')) := by
    rw [← e]; exact Finset.notMem_erase _ _
  simp only [Finset.mem_erase, Finset.orderEmbOfFin_mem, and_true, not_not] at hm
  exact Fin.rev_injective ((s.orderEmbOfFin h).injective hm)

/-- The slots of a node holding a child. -/
lemma toGlue_kidSet {n : Fin #S} {m : Fin 5} :
    m ∈ (T.toGlue hS col o).kidSet n ↔ ∃ c, T.IsKid hS n m c := by
  classical
  unfold GlueTree.kidSet
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, toGlue]
  by_cases hc : ∃ c, T.IsKid hS n m c <;> simp [hc]

/-- The child at a slot holding one is a child through that slot. -/
lemma toGlue_child {n : Fin #S} {m : Fin 5} (hm : m ∈ (T.toGlue hS col o).kidSet n) :
    T.IsKid hS n m ((T.toGlue hS col o).child n m) := by
  classical
  have hc := (T.toGlue_kidSet hS col o).1 hm
  have e : (T.toGlue hS col o).child n m = Classical.choose hc := by
    simp only [GlueTree.child, toGlue, hc, ↓reduceDIte]
  rw [e]; exact Classical.choose_spec hc

/-- The glued slots below a node are at its descendants. -/
lemma subE_desc : ∀ d (c : Fin #S), ∀ x ∈ (T.toGlue hS col o).subE d c, T.Desc (starNode S x.1) (starNode S c) := by
  intro d
  induction d with
  | zero => intro c x hx; simp [GlueTree.subE] at hx
  | succ d ih =>
    intro c x hx
    simp only [GlueTree.subE, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hx
    rcases hx with ⟨m, -, rfl⟩ | ⟨m, hm, hx⟩
    · exact Desc.refl _
    · have hk := T.toGlue_child hS col o hm
      have := ih _ x hx
      refine desc_trans this ?_
      exact Desc.step (starNode_mem S _) hk.1 (by rw [hk.2.1]; exact Desc.refl _)
where
  desc_trans {x y z : Finset V} (h₁ : T.Desc x y) (h₂ : T.Desc y z) : T.Desc x z := by
    induction h₁ with
    | refl => exact h₂
    | step hx hr _ ih => exact Desc.step hx hr (ih h₂)

/-- **The glued family of an edge star is a tree** below every node, at every depth. -/
theorem toGlue_isTreeAt : ∀ d (n : Fin #S), (T.toGlue hS col o).IsTreeAt d n := by
  intro d
  induction d with
  | zero => intro n; trivial
  | succ d ih =>
    intro n
    refine ⟨fun m _ => ih _, fun m hm m' _ hx => ?_, fun m hm m' hm' hmm' => ?_⟩
    · have hk := T.toGlue_child hS col o hm
      have h1 := Desc.rank_le T (T.subE_desc hS col o d _ _ hx)
      have h2 := T.rank_lt _ (starNode_mem S _) hk.1
      rw [hk.2.1] at h2
      simp only at h1
      omega
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hk₁ := T.toGlue_child hS col o hm
      have hk₂ := T.toGlue_child hS col o hm'
      have hne : starNode S ((T.toGlue hS col o).child n m) ≠ starNode S ((T.toGlue hS col o).child n m') := by
        intro e
        apply hmm'
        apply slotTet_injective (hS _ (starNode_mem S n))
        rw [← hk₁.2.2, ← hk₂.2.2, e]
      -- a descendant of the one child below the other passes through `n`
      have key : ∀ {a b : Fin #S}, T.IsKid hS n m a → T.IsKid hS n m' b → starNode S a ≠ starNode S b →
          ¬ T.Desc (starNode S a) (starNode S b) := by
        intro a b ha hb hab hd
        rcases Desc.cases_eq T hd with e | ⟨-, -, hd'⟩
        · exact hab e
        · rw [ha.2.1] at hd'
          have h1 := Desc.rank_le T hd'
          have h2 := T.rank_lt _ (starNode_mem S b) hb.1
          rw [hb.2.1] at h2
          omega
      have key' : ∀ {a b : Fin #S}, T.IsKid hS n m' a → T.IsKid hS n m b → starNode S a ≠ starNode S b →
          ¬ T.Desc (starNode S a) (starNode S b) := by
        intro a b ha hb hab hd
        rcases Desc.cases_eq T hd with e | ⟨-, -, hd'⟩
        · exact hab e
        · rw [ha.2.1] at hd'
          have h1 := Desc.rank_le T hd'
          have h2 := T.rank_lt _ (starNode_mem S b) hb.1
          rw [hb.2.1] at h2
          omega
      rcases Desc.total T (T.subE_desc hS col o d _ x hx₁) (T.subE_desc hS col o d _ x hx₂) with h | h
      · exact key hk₁ hk₂ hne h
      · exact key' hk₂ hk₁ (Ne.symm hne) h

/-- **A child is not glued at the slot it is opened at**, when every tetrahedron of the star lies in at most two of its
4-simplices. -/
theorem toGlue_hcons (hpm : ∀ t : Finset V, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t ⊆ a → t ⊆ b → t ⊆ c → #t = 4 →
      a = b ∨ a = c ∨ b = c) :
    ∀ n m c m' xl xu, (T.toGlue hS col o).kid n m = some (c, m', xl, xu) → (T.toGlue hS col o).kid c m' = none := by
  intro n m c m' xl xu hk
  obtain ⟨⟨hcr, hcp, hci⟩, htet⟩ := T.toGlue_kid hS col o hk
  cases hk' : (T.toGlue hS col o).kid c m' with
  | none => rfl
  | some val =>
    exfalso
    obtain ⟨c₂, m₂, xl₂, xu₂⟩ := val
    obtain ⟨⟨hc₂r, hc₂p, hc₂i⟩, -⟩ := T.toGlue_kid hS col o hk'
    set t := slotTet (starNode S n) (hS _ (starNode_mem S n)) m with htdef
    have htn : t ⊆ starNode S n := Finset.erase_subset _ _
    have htc : t ⊆ starNode S c := by rw [← hci]; exact Finset.inter_subset_left
    have htc₂ : t ⊆ starNode S c₂ := by rw [← htet, ← hc₂i]; exact Finset.inter_subset_left
    have hlt := T.rank_lt _ (starNode_mem S c) hcr
    have hlt₂ := T.rank_lt _ (starNode_mem S c₂) hc₂r
    rw [hcp] at hlt
    rw [hc₂p] at hlt₂
    rcases hpm t _ (starNode_mem S n) _ (starNode_mem S c) _ (starNode_mem S c₂) htn htc htc₂ (card_slotTet _ _ m)
      with e | e | e
    · rw [e] at hlt; omega
    · have hnr : starNode S n ≠ T.root := by rw [e]; exact hc₂r
      have := T.rank_lt _ (starNode_mem S n) hnr
      rw [e, hc₂p] at this
      rw [e] at hlt
      omega
    · rw [e] at hlt₂; omega

/-- **The glued word of an edge star is one sum over the channel pairs of its glued slots**: the closed root node with
its glued slots filled at depth `d` (the dumbbells of its colours elsewhere) is the sum over the assignments of channel
pairs to the glued slots of the slot coefficients times the node values. -/
theorem toGlue_closedVal_eq_flat
    (hpm : ∀ t : Finset V, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t ⊆ a → t ⊆ b → t ⊆ c → #t = 4 → a = b ∨ a = c ∨ b = c)
    (hT : ∀ n, Net15jAdmissible ((T.toGlue hS col o).J n) ((T.toGlue hS col o).I n)) {r : ℕ} {θ₀ : ℝ}
    (hθ₀ : IsRootAngle r θ₀) (hr3 : 3 ≤ r) (hJ : ∀ n s, (T.toGlue hS col o).J n s ≤ r - 2)
    (hI : ∀ n m, (T.toGlue hS col o).I n m ≤ r - 2) (d : ℕ) (n : Fin #S) :
    closedVal (((T.toGlue hS col o).kind n).word ((T.toGlue hS col o).J n) θ₀
        (fun m => if m ∈ (T.toGlue hS col o).kidSet n then (T.toGlue hS col o).glueD θ₀ d n m
          else (T.toGlue hS col o).nodeDumb θ₀ n m)) =
      ∑ g ∈ asgn ((T.toGlue hS col o).subE d n) ((T.toGlue hS col o).edgeChan r) (0, 0),
        (∏ x ∈ (T.toGlue hS col o).subE d n, (T.toGlue hS col o).ecoef θ₀ x (g x)) *
          (T.toGlue hS col o).nodesVal θ₀ d n (fun m => (T.toGlue hS col o).nodeDumb θ₀ n m) g := by
  have hr : 2 ≤ r := by omega
  rw [(T.toGlue hS col o).closedVal_glue_treeExp (T.toGlue_fits hS col o) (T.toGlue_hcons hS col o hpm) hT hθ₀ hr3
      hJ hI d n (Z := fun θ m => (T.toGlue hS col o).nodeDumb θ n m)
      (fun θ m _ => (T.toGlue hS col o).isTLWord_nodeDumb hT θ n m)
      (fun m _ w => (T.toGlue hS col o).entryCont_nodeDumb hT hθ₀ hr hJ hI n m w),
    (T.toGlue hS col o).treeExp_eq_flat θ₀ r d n (T.toGlue_isTreeAt hS col o d n)]

end StarTree

end toGlue

end Lightlike.TV
