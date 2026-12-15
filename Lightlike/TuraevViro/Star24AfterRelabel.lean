import Lightlike.TuraevViro.Star24AfterGlue
import Lightlike.TuraevViro.Star24AfterWords

/-!
# The glued band word of the star of `45` is the word of the table tree (QU2 case 0123)

`StarTree.toGlue` numbers the 4-simplices of a star by `Finset.equivFin`, which is not computable, while the table tree
`tab45` (`Star24AfterWords`) numbers them by the omitted vertex. A glued band word does not depend on the numbering of the
nodes (`GlueTree.glueBand_relabel`): it reads the kinds, the labels and the glued children of the nodes only. So the word of
`tree45.toGlue` is the word of the table tree once the kinds (`kind45`: the orientation and the depth parity) and the glued
children (`kid45`: the three children of the root, through the slots `4, 3, 2`, opened at the slot `4`, crossed for the slots
of odd parity difference) of the two trees agree up to the numbering (`glueBand_tree45_eq_tab`). The generic part (`glueBand_relabel`,
`starNum` and the label and child lemmas) is also used for the star of `0123` (`wordBefore_eq_tab`, `Star24AfterJoins`).
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

/-! ### The numbering of the nodes: `toGlue` is the table tree -/

section relabel

variable {L : Type*} [Inhabited L] {N N' : ℕ}

/-- **Relabelling the nodes of a glue tree does not change its slot words**: if `f` maps the nodes of `G'` to nodes of `G`
with the same kinds, the same labels and the same glued children (up to `f`), then the slot words at every depth agree. -/
lemma GlueTree.glueBandD_relabel (G : GlueTree N) (G' : GlueTree N') (lab : Fin N → Finset (Fin 5) → L)
    (lab' : Fin N' → Finset (Fin 5) → L) (tet : Fin N → Fin 5 → L) (tet' : Fin N' → Fin 5 → L) (f : Fin N' → Fin N)
    (hk : ∀ n, G.kind (f n) = G'.kind n) (hl : ∀ n, lab (f n) = lab' n) (ht : ∀ n m, tet (f n) m = tet' n m)
    (hkid : ∀ n m, G.kid (f n) m = (G'.kid n m).map fun p => (f p.1, p.2.1, p.2.2.1, p.2.2.2)) :
    ∀ (d : ℕ) (n : Fin N') (m : Fin 5), G.glueBandD lab tet d (f n) m = G'.glueBandD lab' tet' d n m := by
  intro d
  induction d with
  | zero =>
    intro n m
    simp only [GlueTree.glueBandD, GlueTree.tgtBands, hk, hl, ht]
  | succ d ih =>
    intro n m
    have ih' : ∀ c, G.glueBandD lab tet d (f c) = G'.glueBandD lab' tet' d c := fun c => funext (ih c)
    simp only [GlueTree.glueBandD, hkid n m]
    cases hm : G'.kid n m with
    | none => simp only [Option.map_none, GlueTree.tgtBands, hk, hl, ht]
    | some p =>
      obtain ⟨c, m', xl, xu⟩ := p
      simp only [Option.map_some, hk, hl, ih']

/-- **Relabelling the nodes of a glue tree does not change its glued band word.** -/
lemma GlueTree.glueBand_relabel (G : GlueTree N) (G' : GlueTree N') (lab : Fin N → Finset (Fin 5) → L)
    (lab' : Fin N' → Finset (Fin 5) → L) (tet : Fin N → Fin 5 → L) (tet' : Fin N' → Fin 5 → L) (f : Fin N' → Fin N)
    (hk : ∀ n, G.kind (f n) = G'.kind n) (hl : ∀ n, lab (f n) = lab' n) (ht : ∀ n m, tet (f n) m = tet' n m)
    (hkid : ∀ n m, G.kid (f n) m = (G'.kid n m).map fun p => (f p.1, p.2.1, p.2.2.1, p.2.2.2)) (d : ℕ) (n : Fin N') :
    G.glueBand lab tet d (f n) = G'.glueBand lab' tet' d n := by
  have h' : G.glueBandD lab tet d (f n) = G'.glueBandD lab' tet' d n :=
    funext (GlueTree.glueBandD_relabel G G' lab lab' tet tet' f hk hl ht hkid d n)
  unfold GlueTree.glueBand
  rw [h', hk n, hl n]

end relabel

section starNumbering

/-- **The node of the numbering of an edge star** of the 4-simplex with the sorted vertices `verts n`. -/
noncomputable def starNum {S : Finset (Finset (Fin 6))} {N' : ℕ} (verts : Fin N' → Fin 5 → Fin 6)
    (hmem : ∀ n, Finset.univ.image (verts n) ∈ S) (n : Fin N') : Fin #S :=
  S.equivFin ⟨Finset.univ.image (verts n), hmem n⟩

/-- The 4-simplex of the node `starNum verts hmem n` is the image of `verts n`. -/
lemma starNode_starNum {S : Finset (Finset (Fin 6))} {N' : ℕ} (verts : Fin N' → Fin 5 → Fin 6)
    (hmem : ∀ n, Finset.univ.image (verts n) ∈ S) (n : Fin N') :
    starNode S (starNum verts hmem n) = Finset.univ.image (verts n) := by
  simp [starNode, starNum]

/-- The sorted vertices of the 4-simplex of a node are the table row, when it is strictly increasing. -/
lemma orderEmbOfFin_starNum {S : Finset (Finset (Fin 6))} (hS : ∀ s ∈ S, #s = 5) {N' : ℕ} (verts : Fin N' → Fin 5 → Fin 6)
    (hmem : ∀ n, Finset.univ.image (verts n) ∈ S) (hmono : ∀ n, StrictMono (verts n)) (n : Fin N') :
    ⇑((starNode S (starNum verts hmem n)).orderEmbOfFin (hS _ (starNode_mem S (starNum verts hmem n)))) = verts n :=
  (Finset.orderEmbOfFin_unique (hS _ (starNode_mem S (starNum verts hmem n))) (fun x => by
    rw [starNode_starNum]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)) (hmono n)).symm

/-- **The triangle labels of a numbered node are the table labels** (`labT`). -/
lemma faceLabs_starNum {S : Finset (Finset (Fin 6))} (hS : ∀ s ∈ S, #s = 5) {N' : ℕ} (verts : Fin N' → Fin 5 → Fin 6)
    (hmem : ∀ n, Finset.univ.image (verts n) ∈ S) (hmono : ∀ n, StrictMono (verts n)) (n : Fin N') :
    StarTree.faceLabs hS (starNum verts hmem n) = labT verts n := by
  funext F
  unfold StarTree.faceLabs faceLab labT
  rw [Finset.map_map, Finset.map_eq_image]
  refine Finset.image_congr (fun i _ => ?_)
  show ((starNode S (starNum verts hmem n)).orderEmbOfFin (hS _ (starNode_mem S (starNum verts hmem n)))) (Fin.rev i) =
    verts n (Fin.rev i)
  rw [orderEmbOfFin_starNum hS verts hmem hmono]

/-- **The tetrahedron labels of a numbered node are the table labels** (`tetT`). -/
lemma tetLabs_starNum {S : Finset (Finset (Fin 6))} (hS : ∀ s ∈ S, #s = 5) {N' : ℕ} (verts : Fin N' → Fin 5 → Fin 6)
    (hmem : ∀ n, Finset.univ.image (verts n) ∈ S) (hmono : ∀ n, StrictMono (verts n)) (n : Fin N') :
    StarTree.tetLabs hS (starNum verts hmem n) = tetT verts n := by
  funext m
  unfold StarTree.tetLabs slotTet tetT
  rw [orderEmbOfFin_starNum hS verts hmem hmono, starNode_starNum]

/-- A node without a child through the slot `m` has no glued child there. -/
lemma StarTree.toGlue_kid_none {S : Finset (Finset (Fin 6))} (T : StarTree S) (hS : ∀ s ∈ S, #s = 5)
    (col : Finset (Fin 6) → ℕ) (o : Finset (Fin 6) → ℤ) {n : Fin #S} {m : Fin 5} (h : ¬ ∃ c, T.IsKid hS n m c) :
    (T.toGlue hS col o).kid n m = none := by
  simp only [StarTree.toGlue, h, ↓reduceDIte]

/-- **The glued child of a slot with a unique child**: the child `c`, opened at the slot `m'` with the same tetrahedron,
the legs crossed when the parities of the slot indices differ. -/
lemma StarTree.toGlue_kid_some {S : Finset (Finset (Fin 6))} (T : StarTree S) (hS : ∀ s ∈ S, #s = 5)
    (col : Finset (Fin 6) → ℕ) (o : Finset (Fin 6) → ℤ) {n c : Fin #S} {m m' : Fin 5} (hk : T.IsKid hS n m c)
    (huniq : ∀ c', T.IsKid hS n m c' → c' = c)
    (hm' : slotTet (starNode S c) (hS _ (starNode_mem S c)) m' = slotTet (starNode S n) (hS _ (starNode_mem S n)) m) :
    (T.toGlue hS col o).kid n m =
      some (c, m', decide ((m : ℕ) % 2 ≠ (m' : ℕ) % 2), decide ((m : ℕ) % 2 ≠ (m' : ℕ) % 2)) := by
  have hex : ∃ c, T.IsKid hS n m c := ⟨c, hk⟩
  cases hkid : (T.toGlue hS col o).kid n m with
  | none =>
    exfalso
    have hmem : m ∈ (T.toGlue hS col o).kidSet n := (T.toGlue_kidSet hS col o).2 hex
    simp [GlueTree.kidSet, hkid] at hmem
  | some p =>
    obtain ⟨c₀, m₀, xl, xu⟩ := p
    obtain ⟨hk₀, hts₀⟩ := T.toGlue_kid hS col o hkid
    obtain ⟨hxl, hxu⟩ := T.toGlue_kid_cross hS col o hkid
    have hc : c₀ = c := huniq _ hk₀
    subst hc
    have hm₀ : m₀ = m' := slotTet_injective (hS _ (starNode_mem S c₀)) (hts₀.trans hm'.symm)
    subst hm₀
    rw [hxl, hxu]

end starNumbering

/-! #### The star of `45` -/

/-- Each row of `verts45` is strictly increasing. -/
lemma verts45_strictMono (n : Fin 4) : StrictMono (verts45 n) := by
  have h : ∀ n : Fin 4, ∀ a b : Fin 5, a < b → verts45 n a < verts45 n b := by decide +kernel
  exact fun a b hab => h n a b hab

/-- The 4-simplex of each row of `verts45` is in the star of `45`. -/
lemma verts45_mem (n : Fin 4) : Finset.univ.image (verts45 n) ∈ star45 := by
  have h : ∀ n : Fin 4, Finset.univ.image (verts45 n) ∈ star45 := by decide +kernel
  exact h n

/-- **The node of the table tree `tab45` in the numbering of `star45`**: the 4-simplex omitting the vertex `n`. -/
noncomputable def num45 : Fin 4 → Fin #star45 := starNum verts45 verts45_mem

/-- The 4-simplex of the node `num45 n` is the one with the sorted vertices `verts45 n`. -/
lemma starNode_num45 (n : Fin 4) : starNode star45 (num45 n) = Finset.univ.image (verts45 n) :=
  starNode_starNum verts45 verts45_mem n

/-- The numbering `num45` of the four 4-simplices of the star is injective. -/
lemma num45_injective : Function.Injective num45 := by
  intro a b h
  have h' := congrArg (starNode star45) h
  rw [starNode_num45, starNode_num45] at h'
  have key : ∀ a b : Fin 4, Finset.univ.image (verts45 a) = Finset.univ.image (verts45 b) → a = b := by
    decide +kernel
  exact key a b h'

/-- The root `12345` of the numbering is the node `0` of the table. -/
lemma root45_eq_num45 : root45 = num45 0 :=
  starNode_injective star45 (by rw [starNode_root45, starNode_num45]; decide +kernel)

/-- The depth of the root of `tree45` is `0`. -/
lemma depth45_root : tree45.depth {1, 2, 3, 4, 5} = 0 := by
  rw [StarTree.depth]
  simp [tree45]

/-- The other three 4-simplices of the star of `45` are at depth `1` in `tree45`. -/
lemma depth45_ne {s : Finset (Fin 6)} (hs : s ∈ star45) (h : s ≠ {1, 2, 3, 4, 5}) : tree45.depth s = 1 := by
  rw [tree45.depth_of_ne_root hs h]
  show tree45.depth {1, 2, 3, 4, 5} + 1 = 1
  rw [depth45_root]

/-- **The kinds of `tree45.toGlue` are the kinds of the table `tab45`.** -/
lemma kind45 (n : Fin 4) :
    (tree45.toGlue star45_card (fun _ => 0) (o33 (-1))).kind (num45 n) = tab45.kind n := by
  have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by revert n; decide
  have hd1 : tree45.depth {0, 2, 3, 4, 5} = 1 := depth45_ne (by decide) (by decide)
  have hd2 : tree45.depth {0, 1, 3, 4, 5} = 1 := depth45_ne (by decide) (by decide)
  have hd3 : tree45.depth {0, 1, 2, 4, 5} = 1 := depth45_ne (by decide) (by decide)
  have e0 : Finset.univ.image (verts45 0) = {1, 2, 3, 4, 5} := by decide +kernel
  have e1 : Finset.univ.image (verts45 1) = {0, 2, 3, 4, 5} := by decide +kernel
  have e2 : Finset.univ.image (verts45 2) = {0, 1, 3, 4, 5} := by decide +kernel
  have e3 : Finset.univ.image (verts45 3) = {0, 1, 2, 4, 5} := by decide +kernel
  have o : (o33 (-1) {1, 2, 3, 4, 5}, o33 (-1) {0, 2, 3, 4, 5}, o33 (-1) {0, 1, 3, 4, 5}, o33 (-1) {0, 1, 2, 4, 5}) =
      (-1, 1, -1, 1) := by decide +kernel
  simp only [Prod.mk.injEq] at o
  obtain ⟨o0, o1, o2, o3⟩ := o
  simp only [StarTree.toGlue, starNode_num45]
  rcases hn with rfl | rfl | rfl | rfl
  · rw [e0, depth45_root, o0]
    try rfl
  · rw [e1, hd1, o1]
    try rfl
  · rw [e2, hd2, o2]
    try rfl
  · rw [e3, hd3, o3]
    try rfl

/-- The child of the root of `tree45` through the slot `m` is the node `c` of the table: the four 4-simplices with the
tetrahedron they share with the root. -/
lemma isKid_num45 (m : Fin 5) (c : Fin 4) (hmc : (m = 4 ∧ c = 1) ∨ (m = 3 ∧ c = 2) ∨ (m = 2 ∧ c = 3)) :
    tree45.IsKid star45_card root45 m (num45 c) := by
  rw [isKid_root45, starNode_num45]
  rcases hmc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

/-- The child of the root of `tree45` through the slot `m` is unique. -/
lemma isKid_num45_unique (m : Fin 5) (c : Fin 4) (hmc : (m = 4 ∧ c = 1) ∨ (m = 3 ∧ c = 2) ∨ (m = 2 ∧ c = 3))
    (c' : Fin #star45) (h : tree45.IsKid star45_card root45 m c') : c' = num45 c := by
  rw [isKid_root45] at h
  apply starNode_injective star45
  rw [starNode_num45]
  rcases hmc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases node_cases c' with e | e | e | e <;> rw [e] at h ⊢ <;> revert h <;> decide +kernel

/-- **The glued children of `tree45.toGlue` are those of the table `tab45`** (up to the numbering of the nodes). -/
lemma kid45 (n : Fin 4) (m : Fin 5) :
    (tree45.toGlue star45_card (fun _ => 0) (o33 (-1))).kid (num45 n) m =
      (tab45.kid n m).map fun p => (num45 p.1, p.2.1, p.2.2.1, p.2.2.2) := by
  by_cases hn : n = 0
  · subst hn
    rw [← root45_eq_num45]
    have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by revert m; decide
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · refine (tree45.toGlue_kid_none star45_card _ _ ?_).trans rfl
      rintro ⟨c, hc⟩
      rw [isKid_root45] at hc
      revert hc
      rcases node_cases c with e | e | e | e <;> rw [e] <;> decide +kernel
    · refine (tree45.toGlue_kid_none star45_card _ _ ?_).trans rfl
      rintro ⟨c, hc⟩
      rw [isKid_root45] at hc
      revert hc
      rcases node_cases c with e | e | e | e <;> rw [e] <;> decide +kernel
    · refine (tree45.toGlue_kid_some star45_card _ _ (m' := 4) (isKid_num45 2 3 (by decide))
        (isKid_num45_unique 2 3 (by decide)) ?_).trans rfl
      have e : starNode star45 (num45 3) = {0, 1, 2, 4, 5} := by rw [starNode_num45]; decide +kernel
      rw [slotTet_eq_of_eq e _ (by decide) 4, slotTet_n4, slotTet_root45]
      try rfl
    · refine (tree45.toGlue_kid_some star45_card _ _ (m' := 4) (isKid_num45 3 2 (by decide))
        (isKid_num45_unique 3 2 (by decide)) ?_).trans rfl
      have e : starNode star45 (num45 2) = {0, 1, 3, 4, 5} := by rw [starNode_num45]; decide +kernel
      rw [slotTet_eq_of_eq e _ (by decide) 4, slotTet_n3, slotTet_root45]
      try rfl
    · refine (tree45.toGlue_kid_some star45_card _ _ (m' := 4) (isKid_num45 4 1 (by decide))
        (isKid_num45_unique 4 1 (by decide)) ?_).trans rfl
      have e : starNode star45 (num45 1) = {0, 2, 3, 4, 5} := by rw [starNode_num45]; decide +kernel
      rw [slotTet_eq_of_eq e _ (by decide) 4, slotTet_n2, slotTet_root45]
      try rfl
  · refine (tree45.toGlue_kid_none star45_card _ _ ?_).trans ?_
    · rintro ⟨c, hc⟩
      exact not_isKid_of_ne (fun h => hn (num45_injective (h.trans root45_eq_num45))) hc
    · have key : ∀ n : Fin 4, ∀ m : Fin 5, n ≠ 0 → tab45.kid n m = none := by decide +kernel
      simp only [key n m hn, Option.map_none]

/-- **The glued band word of `tree45.toGlue` is the glued band word of the table tree `tab45`** (the data of `toGlue` at `o33 (-1)`
is the table up to the numbering of the nodes). -/
theorem glueBand_tree45_eq_tab :
    (tree45.toGlue star45_card (fun _ => 0) (o33 (-1))).glueBand (StarTree.faceLabs star45_card)
      (StarTree.tetLabs star45_card) 2 root45 = word45Tab := by
  unfold word45Tab
  have h := GlueTree.glueBand_relabel (tree45.toGlue star45_card (fun _ => 0) (o33 (-1))) tab45
    (StarTree.faceLabs star45_card) (labT verts45) (StarTree.tetLabs star45_card) (tetT verts45) num45 kind45
    (faceLabs_starNum star45_card verts45 verts45_mem verts45_strictMono)
    (fun n m => congrFun (tetLabs_starNum star45_card verts45 verts45_mem verts45_strictMono n) m) kid45 2 0
  rw [root45_eq_num45]
  exact h

end Lightlike.TV
