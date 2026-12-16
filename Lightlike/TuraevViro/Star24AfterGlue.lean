import Lightlike.TuraevViro.Star24AfterUnfold
import Lightlike.TuraevViro.CraneYetterGlueBand
import Lightlike.TuraevViro.StarTreeGlueQ

/-!
# The 2-4 star around `45` as one glued band word (statements; QU2 case 0123, step (2))

The after side of the 2-4 move with core `0123` is the star of the edge `45`, with the 4-simplices `12345`, `02345`,
`01345`, `01245`. Its star tree `tree45` has root `12345` and the three others as children, glued through the tree
tetrahedra `2345`, `1345`, `1245`. The three other tetrahedra `0145`, `0245`, `0345` (the cotree) and the four inner
triangles `045`, `145`, `245`, `345` stay outside the glued word.

`star24Sum_after_eq_glueBand` (statement, proof pending): the unfolded after sum `star24Sum_after_unfold` equals the sum
over the colours of the four inner triangles and the three cotree tetrahedra of their loop values and weights, the
inverse of the phase of the one crossed glued slot (`phase45`), and the closed value of the glued band word
(`StarTree.glueBand`, `StarTree.eval_glueBand_toGlue`).

The crossed slot is slot 3 of the root, through the tetrahedron `1345`: its start legs are the triangles `134`, `145`
and the child's are `135`, `345`. By `vVal_gOf_crossed` the crossed child is `λ(u, v; i) λ(p₁, p₂; j)⁻¹` times its
Crane–Yetter vertex, `λ = twistEig (aHalf θ)`; by the closed form of `twistEig` the ratio is
`(-1)^((u + v - p₁ - p₂)/2) a^((p₁(p₁+2) + p₂(p₂+2) - u(u+2) - v(v+2))/2)`, the same for every colour of `1345`.
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- The 4-simplices of the star of the edge `45` after the 2-4 move with core `0123`. -/
def star45 : Finset (Finset (Fin 6)) := {{1, 2, 3, 4, 5}, {0, 2, 3, 4, 5}, {0, 1, 3, 4, 5}, {0, 1, 2, 4, 5}}

/-- Every 4-simplex of the star has five vertices. -/
lemma star45_card : ∀ s ∈ star45, #s = 5 := by decide

/-- **The star tree of `45`**: root `12345`, every other 4-simplex its child. -/
def tree45 : StarTree star45 where
  root := {1, 2, 3, 4, 5}
  parent _ := {1, 2, 3, 4, 5}
  rank s := if s = {1, 2, 3, 4, 5} then 0 else 1
  root_mem := by decide
  parent_mem := by decide
  parent_tet := by decide
  rank_lt := by decide

/-- The node of the root `12345`. -/
noncomputable def root45 : Fin #star45 := star45.equivFin ⟨{1, 2, 3, 4, 5}, by decide⟩

/-- **The phase of the crossed slot** of `tree45` (slot 3 of the root, tetrahedron `1345`), at the angle `θ`:
`(-1)^((u + v - p₁ - p₂)/2) a^((p₁(p₁+2) + p₂(p₂+2) - u(u+2) - v(v+2))/2)` with `u, v` the colours of `134`, `145` and
`p₁, p₂` those of `135`, `345`, `a = aHalf θ`. -/
noncomputable def phase45 (θ : ℝ) (col : Finset (Fin 6) → ℕ) : ℂ :=
  (-1 : ℂ) ^ ((((col {1, 3, 4} + col {1, 4, 5} : ℕ) : ℤ) - ((col {1, 3, 5} + col {3, 4, 5} : ℕ) : ℤ)) / 2) *
    ((aHalf θ : ℂˣ) : ℂ) ^ ((((col {1, 3, 5} * (col {1, 3, 5} + 2) + col {3, 4, 5} * (col {3, 4, 5} + 2) : ℕ) : ℤ) -
      ((col {1, 3, 4} * (col {1, 3, 4} + 2) + col {1, 4, 5} * (col {1, 4, 5} + 2) : ℕ) : ℤ)) / 2)

/-- **The outer triads of the star of `45`**: at every 4-simplex `s` of `star45`, in the reversed local frame of the
glued tree (`revJ`, `revI`, as `StarTree.toGlue`), the four triads at the slots `0` and `1`, the tetrahedra of `s` that
omit `5` or `4`. These are the eight tetrahedra `1234, 1235, 0234, 0235, 0134, 0135, 0124, 0125` and their outer
triangles, all coloured by `c` and outside the sums of the star. -/
def star45OutAdm (r : ℕ) (c : Finset (Fin 6) → ℕ) : Prop :=
  ∀ s (hs : s ∈ star45),
    qAdm r (revJ (vertJ c s (star45_card s hs)) {1, 2, 4}) (revJ (vertJ c s (star45_card s hs)) {2, 3, 4})
        (revI (vertI c s (star45_card s hs)) 0) ∧
      qAdm r (revJ (vertJ c s (star45_card s hs)) {1, 2, 3}) (revJ (vertJ c s (star45_card s hs)) {1, 3, 4})
        (revI (vertI c s (star45_card s hs)) 0) ∧
      qAdm r (revJ (vertJ c s (star45_card s hs)) {2, 3, 4}) (revJ (vertJ c s (star45_card s hs)) {0, 2, 4})
        (revI (vertI c s (star45_card s hs)) 1) ∧
      qAdm r (revJ (vertJ c s (star45_card s hs)) {0, 3, 4}) (revJ (vertJ c s (star45_card s hs)) {0, 2, 3})
        (revI (vertI c s (star45_card s hs)) 1)

/-! ### The tables of the star of `45` -/

section tables

lemma slotTet_eq_of_eq {s s' : Finset (Fin 6)} (h : s = s') (hs : #s = 5) (hs' : #s' = 5) (m : Fin 5) :
    slotTet s hs m = slotTet s' hs' m := by
  subst h; rfl

lemma slotTet_of_sorted {s : Finset (Fin 6)} (h : #s = 5) (f : Fin 5 → Fin 6) (hf : StrictMono f)
    (hs : ∀ i, f i ∈ s) (m : Fin 5) : slotTet s h m = s.erase (f (Fin.rev m)) := by
  have := congrFun (Finset.orderEmbOfFin_unique h hs hf) (Fin.rev m)
  unfold slotTet
  rw [← this]

lemma slotTet_n1 (m : Fin 5) : slotTet ({1, 2, 3, 4, 5} : Finset (Fin 6)) (by decide) m =
    ![({1, 2, 3, 4} : Finset (Fin 6)), {1, 2, 3, 5}, {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}] m := by
  rw [slotTet_of_sorted (s := ({1, 2, 3, 4, 5} : Finset (Fin 6))) (by decide) ![1, 2, 3, 4, 5]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)]
  fin_cases m <;> decide

lemma slotTet_n2 (m : Fin 5) : slotTet ({0, 2, 3, 4, 5} : Finset (Fin 6)) (by decide) m =
    ![({0, 2, 3, 4} : Finset (Fin 6)), {0, 2, 3, 5}, {0, 2, 4, 5}, {0, 3, 4, 5}, {2, 3, 4, 5}] m := by
  rw [slotTet_of_sorted (s := ({0, 2, 3, 4, 5} : Finset (Fin 6))) (by decide) ![0, 2, 3, 4, 5]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)]
  fin_cases m <;> decide

lemma slotTet_n3 (m : Fin 5) : slotTet ({0, 1, 3, 4, 5} : Finset (Fin 6)) (by decide) m =
    ![({0, 1, 3, 4} : Finset (Fin 6)), {0, 1, 3, 5}, {0, 1, 4, 5}, {0, 3, 4, 5}, {1, 3, 4, 5}] m := by
  rw [slotTet_of_sorted (s := ({0, 1, 3, 4, 5} : Finset (Fin 6))) (by decide) ![0, 1, 3, 4, 5]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)]
  fin_cases m <;> decide

lemma slotTet_n4 (m : Fin 5) : slotTet ({0, 1, 2, 4, 5} : Finset (Fin 6)) (by decide) m =
    ![({0, 1, 2, 4} : Finset (Fin 6)), {0, 1, 2, 5}, {0, 1, 4, 5}, {0, 2, 4, 5}, {1, 2, 4, 5}] m := by
  rw [slotTet_of_sorted (s := ({0, 1, 2, 4, 5} : Finset (Fin 6))) (by decide) ![0, 1, 2, 4, 5]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)]
  fin_cases m <;> decide

lemma node_cases (n : Fin #star45) :
    starNode star45 n = {1, 2, 3, 4, 5} ∨ starNode star45 n = {0, 2, 3, 4, 5} ∨
      starNode star45 n = {0, 1, 3, 4, 5} ∨ starNode star45 n = {0, 1, 2, 4, 5} := by
  have h := starNode_mem star45 n
  simp only [star45, Finset.mem_insert, Finset.mem_singleton] at h
  exact h

lemma starNode_root45 : starNode star45 root45 = {1, 2, 3, 4, 5} := by simp [starNode, root45]

lemma root45_unique {n : Fin #star45} (h : starNode star45 n = {1, 2, 3, 4, 5}) : n = root45 :=
  starNode_injective star45 (h.trans starNode_root45.symm)

lemma ne_root45 {n : Fin #star45} (h : n ≠ root45) : starNode star45 n ≠ {1, 2, 3, 4, 5} :=
  fun e => h (root45_unique e)

section toGlueFacts

variable (col : Finset (Fin 6) → ℕ) (o : Finset (Fin 6) → ℤ)

lemma isKid_tree45 {n c : Fin #star45} {m : Fin 5} :
    tree45.IsKid star45_card n m c ↔ (starNode star45 c ≠ {1, 2, 3, 4, 5} ∧ {1, 2, 3, 4, 5} = starNode star45 n ∧
      starNode star45 c ∩ starNode star45 n = slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m) :=
  Iff.rfl

lemma isKid_root45 {c : Fin #star45} {m : Fin 5} :
    tree45.IsKid star45_card root45 m c ↔ (starNode star45 c ≠ {1, 2, 3, 4, 5} ∧
      starNode star45 c ∩ {1, 2, 3, 4, 5} = ![({1, 2, 3, 4} : Finset (Fin 6)), {1, 2, 3, 5}, {1, 2, 4, 5},
        {1, 3, 4, 5}, {2, 3, 4, 5}] m) := by
  rw [isKid_tree45]
  have e := slotTet_eq_of_eq starNode_root45 (star45_card _ (starNode_mem _ root45)) (by decide) m
  rw [e, slotTet_n1, starNode_root45]
  simp only [true_and]

lemma not_isKid_of_ne {n : Fin #star45} (hn : n ≠ root45) {c : Fin #star45} {m : Fin 5} :
    ¬ tree45.IsKid star45_card n m c := by
  rw [isKid_tree45]
  rintro ⟨-, h, -⟩
  exact ne_root45 hn h.symm

lemma kidSet_tree45 (n : Fin #star45) :
    (tree45.toGlue star45_card col o).kidSet n = if n = root45 then {2, 3, 4} else ∅ := by
  classical
  ext m
  rw [tree45.toGlue_kidSet star45_card col o]
  by_cases hn : n = root45
  · subst hn
    simp only [↓reduceIte]
    constructor
    · rintro ⟨c, hc⟩
      rw [isKid_root45] at hc
      obtain ⟨h1, h2⟩ := hc
      rcases node_cases c with e | e | e | e <;> rw [e] at h1 h2 <;> fin_cases m <;> simp_all <;> revert h2 <;> decide
    · intro hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · obtain ⟨c, hc⟩ := exists_starNode (S := star45) (s := {0, 1, 2, 4, 5}) (by decide)
        exact ⟨c, (isKid_root45).2 ⟨by rw [hc]; decide, by rw [hc]; decide⟩⟩
      · obtain ⟨c, hc⟩ := exists_starNode (S := star45) (s := {0, 1, 3, 4, 5}) (by decide)
        exact ⟨c, (isKid_root45).2 ⟨by rw [hc]; decide, by rw [hc]; decide⟩⟩
      · obtain ⟨c, hc⟩ := exists_starNode (S := star45) (s := {0, 2, 3, 4, 5}) (by decide)
        exact ⟨c, (isKid_root45).2 ⟨by rw [hc]; decide, by rw [hc]; decide⟩⟩
  · simp only [hn, ↓reduceIte, Finset.notMem_empty, iff_false]
    rintro ⟨c, hc⟩
    exact not_isKid_of_ne hn hc

/-- The tetrahedra glued by `tree45`: the tree tetrahedra `1245, 1345, 2345`. -/
def treeTet (F : Finset (Fin 6)) : Prop := F = {1, 2, 4, 5} ∨ F = {1, 3, 4, 5} ∨ F = {2, 3, 4, 5}

instance : DecidablePred treeTet := fun F => by unfold treeTet; infer_instance

lemma treeTet_slot (n : Fin #star45) (k : Fin 5) :
    treeTet (slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) k) ↔
      ((n = root45 ∧ 2 ≤ (k : ℕ)) ∨ (n ≠ root45 ∧ k = 4)) := by
  rcases node_cases n with e | e | e | e
  · have hn : n = root45 := root45_unique e
    rw [slotTet_eq_of_eq e _ (by decide) k, slotTet_n1]
    subst hn
    fin_cases k <;> simp [treeTet] <;> decide
  · have hn : n ≠ root45 := fun h => by rw [h, starNode_root45] at e; revert e; decide
    rw [slotTet_eq_of_eq e _ (by decide) k, slotTet_n2]
    fin_cases k <;> simp [treeTet, hn] <;> decide
  · have hn : n ≠ root45 := fun h => by rw [h, starNode_root45] at e; revert e; decide
    rw [slotTet_eq_of_eq e _ (by decide) k, slotTet_n3]
    fin_cases k <;> simp [treeTet, hn] <;> decide
  · have hn : n ≠ root45 := fun h => by rw [h, starNode_root45] at e; revert e; decide
    rw [slotTet_eq_of_eq e _ (by decide) k, slotTet_n4]
    fin_cases k <;> simp [treeTet, hn] <;> decide

lemma kid_isSome_iff (n : Fin #star45) (m : Fin 5) :
    ((tree45.toGlue star45_card col o).kid n m).isSome ↔ (n = root45 ∧ m ∈ ({2, 3, 4} : Finset (Fin 5))) := by
  have h := kidSet_tree45 col o n
  have h2 : m ∈ (tree45.toGlue star45_card col o).kidSet n ↔ ((tree45.toGlue star45_card col o).kid n m).isSome := by
    simp [GlueTree.kidSet]
  rw [← h2, h]
  by_cases hn : n = root45 <;> simp [hn]

lemma kid_eq_none_iff (n : Fin #star45) (m : Fin 5) :
    (tree45.toGlue star45_card col o).kid n m = none ↔ ¬ (n = root45 ∧ m ∈ ({2, 3, 4} : Finset (Fin 5))) := by
  rw [← kid_isSome_iff col o]
  cases (tree45.toGlue star45_card col o).kid n m <;> simp

end toGlueFacts



end tables

/-! ### The sum over the tree colours moves inside -/

section assembly

lemma sum_move_in7 {n : ℕ} (s : Finset ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    ∑ x ∈ s, ∑ y₃ ∈ range n, ∑ y₂ ∈ range n, ∑ y₁ ∈ range n, ∑ y₀ ∈ range n, ∑ z ∈ range n, ∑ w ∈ range n,
      ∑ v ∈ range n, g x y₃ y₂ y₁ y₀ z w v =
    ∑ y₃ ∈ range n, ∑ y₂ ∈ range n, ∑ y₁ ∈ range n, ∑ y₀ ∈ range n, ∑ z ∈ range n, ∑ w ∈ range n, ∑ v ∈ range n,
      ∑ x ∈ s, g x y₃ y₂ y₁ y₀ z w v := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₃ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]

/-- **The sums over the colours of the three glued tetrahedra move inside the other seven.** -/
lemma sum10_reorder (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    ∑ t₆ ∈ range n, ∑ t₅ ∈ range n, ∑ t₄ ∈ range n, ∑ t₃ ∈ range n, ∑ t₂ ∈ range n, ∑ t₁ ∈ range n,
      ∑ e ∈ range n, ∑ d ∈ range n, ∑ b ∈ range n, ∑ a ∈ range n, f a b d e t₁ t₂ t₃ t₄ t₅ t₆ =
    ∑ t₃ ∈ range n, ∑ t₂ ∈ range n, ∑ t₁ ∈ range n, ∑ e ∈ range n, ∑ d ∈ range n, ∑ b ∈ range n,
      ∑ a ∈ range n, ∑ t₆ ∈ range n, ∑ t₅ ∈ range n, ∑ t₄ ∈ range n, f a b d e t₁ t₂ t₃ t₄ t₅ t₆ := by
  calc _ = ∑ t₆ ∈ range n, ∑ t₅ ∈ range n, ∑ t₃ ∈ range n, ∑ t₂ ∈ range n, ∑ t₁ ∈ range n, ∑ e ∈ range n,
        ∑ d ∈ range n, ∑ b ∈ range n, ∑ a ∈ range n, ∑ t₄ ∈ range n, f a b d e t₁ t₂ t₃ t₄ t₅ t₆ :=
        Finset.sum_congr rfl fun t₆ _ => Finset.sum_congr rfl fun t₅ _ =>
          sum_move_in7 (range n) (fun t₄ t₃ t₂ t₁ e d b a => f a b d e t₁ t₂ t₃ t₄ t₅ t₆)
    _ = ∑ t₆ ∈ range n, ∑ t₃ ∈ range n, ∑ t₂ ∈ range n, ∑ t₁ ∈ range n, ∑ e ∈ range n, ∑ d ∈ range n,
        ∑ b ∈ range n, ∑ a ∈ range n, ∑ t₅ ∈ range n, ∑ t₄ ∈ range n, f a b d e t₁ t₂ t₃ t₄ t₅ t₆ :=
        Finset.sum_congr rfl fun t₆ _ =>
          sum_move_in7 (range n) (fun t₅ t₃ t₂ t₁ e d b a => ∑ t₄ ∈ range n, f a b d e t₁ t₂ t₃ t₄ t₅ t₆)
    _ = _ := sum_move_in7 (range n)
          (fun t₆ t₃ t₂ t₁ e d b a => ∑ t₅ ∈ range n, ∑ t₄ ∈ range n, f a b d e t₁ t₂ t₃ t₄ t₅ t₆)

/-! ### The weight of the star of `45` written out -/

section starColValues

variable (c : Finset (Fin 6) → ℕ) (a b d e t₁ t₂ t₃ t₄ t₅ t₆ : ℕ)

lemma star24Col_of_not_subset {F : Finset (Fin 6)} (hF : ¬ ({4, 5} : Finset (Fin 6)) ⊆ F) :
    star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆ F = c F := by
  have key : ∀ G : Finset (Fin 6), ({4, 5} : Finset (Fin 6)) ⊆ G → F ≠ G := fun G hG hFG => by
    subst hFG; exact hF hG
  unfold star24Col
  simp only [Function.update_of_ne (key {0, 4, 5} (by decide)), Function.update_of_ne (key {1, 4, 5} (by decide)),
    Function.update_of_ne (key {2, 4, 5} (by decide)), Function.update_of_ne (key {3, 4, 5} (by decide)),
    Function.update_of_ne (key {0, 1, 4, 5} (by decide)), Function.update_of_ne (key {0, 2, 4, 5} (by decide)),
    Function.update_of_ne (key {0, 3, 4, 5} (by decide)), Function.update_of_ne (key {1, 2, 4, 5} (by decide)),
    Function.update_of_ne (key {1, 3, 4, 5} (by decide)), Function.update_of_ne (key {2, 3, 4, 5} (by decide))]

lemma star24Col_045 : star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆ {0, 4, 5} = a := by
  unfold star24Col; simp (config := {decide := true}) [Function.update_apply]

lemma star24Col_145 : star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆ {1, 4, 5} = b := by
  unfold star24Col; simp (config := {decide := true}) [Function.update_apply]

lemma star24Col_245 : star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆ {2, 4, 5} = d := by
  unfold star24Col; simp (config := {decide := true}) [Function.update_apply]

lemma star24Col_345 : star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆ {3, 4, 5} = e := by
  unfold star24Col; simp (config := {decide := true}) [Function.update_apply]

lemma star24Col_0145 : star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆ {0, 1, 4, 5} = t₁ := by
  unfold star24Col; simp (config := {decide := true}) [Function.update_apply]

lemma star24Col_0245 : star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆ {0, 2, 4, 5} = t₂ := by
  unfold star24Col; simp (config := {decide := true}) [Function.update_apply]

lemma star24Col_0345 : star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆ {0, 3, 4, 5} = t₃ := by
  unfold star24Col; simp (config := {decide := true}) [Function.update_apply]

lemma star24Col_1245 : star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆ {1, 2, 4, 5} = t₄ := by
  unfold star24Col; simp (config := {decide := true}) [Function.update_apply]

lemma star24Col_1345 : star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆ {1, 3, 4, 5} = t₅ := by
  unfold star24Col; simp (config := {decide := true}) [Function.update_apply]

lemma star24Col_2345 : star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆ {2, 3, 4, 5} = t₆ := by
  unfold star24Col; simp (config := {decide := true}) [Function.update_apply]

/-- **The colouring agrees off the three glued tetrahedra** whatever their colours. -/
lemma star24Col_congr_tree (t₄' t₅' t₆' : ℕ) {F : Finset (Fin 6)}
    (hF : F ≠ {1, 2, 4, 5} ∧ F ≠ {1, 3, 4, 5} ∧ F ≠ {2, 3, 4, 5}) :
    star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆ F = star24Col c a b d e t₁ t₂ t₃ t₄' t₅' t₆' F := by
  obtain ⟨h1, h2, h3⟩ := hF
  unfold star24Col
  simp only [Function.update_apply, h1, h2, h3, if_false, ↓reduceIte]

end starColValues

lemma cyStarW_45 (r : ℕ) (o : Finset (Fin 6) → ℤ) (col : Finset (Fin 6) → ℕ) :
    cyStarW r {4, 5} {4, 5}ᶜ o col =
      ((tlDelta r (col {0, 4, 5}) : ℂ) * (tlDelta r (col {1, 4, 5}) : ℂ) * (tlDelta r (col {2, 4, 5}) : ℂ) *
        (tlDelta r (col {3, 4, 5}) : ℂ)) *
      ((cyTetWeight r col {0, 1, 4, 5} : ℂ) * (cyTetWeight r col {0, 2, 4, 5} : ℂ) *
        (cyTetWeight r col {0, 3, 4, 5} : ℂ)) *
      (((cyTetWeight r col {1, 2, 4, 5} : ℂ) * (cyTetWeight r col {1, 3, 4, 5} : ℂ) *
        (cyTetWeight r col {2, 3, 4, 5} : ℂ)) *
      (cyVertexAt r col {1, 2, 3, 4, 5} (o {1, 2, 3, 4, 5}) * cyVertexAt r col {0, 2, 3, 4, 5} (o {0, 2, 3, 4, 5}) *
        cyVertexAt r col {0, 1, 3, 4, 5} (o {0, 1, 3, 4, 5}) * cyVertexAt r col {0, 1, 2, 4, 5} (o {0, 1, 2, 4, 5}))) := by
  unfold cyStarW
  rw [starFaces_45_three, starFaces_45_four, compl_45]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  have e0 : ({4, 5} ∪ {0, 1, 2, 3} : Finset (Fin 6)).erase 0 = {1, 2, 3, 4, 5} := by decide
  have e1 : ({4, 5} ∪ {0, 1, 2, 3} : Finset (Fin 6)).erase 1 = {0, 2, 3, 4, 5} := by decide
  have e2 : ({4, 5} ∪ {0, 1, 2, 3} : Finset (Fin 6)).erase 2 = {0, 1, 3, 4, 5} := by decide
  have e3 : ({4, 5} ∪ {0, 1, 2, 3} : Finset (Fin 6)).erase 3 = {0, 1, 2, 4, 5} := by decide
  rw [e0, e1, e2, e3]
  ring

end assembly

/-! ### Admissibility at the nodes of the star of `45` -/

section nodeFacts

lemma qAdm_of_tlTheta_ne {r a b c : ℕ} (h : tlTheta r a b c ≠ 0) : qAdm r a b c := by
  by_contra hq
  exact h (by simp [tlTheta, hq])

lemma net15jQAdm_iff_slots (r : ℕ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    Net15jQAdm r J I ↔ ∀ m : Fin 5, qAdm r (slotLow J m).1 (slotLow J m).2 (I m) ∧
      qAdm r (slotUp J m).1 (slotUp J m).2 (I m) := by
  constructor
  · rintro ⟨q3b, q0b, q1b, q3t, q0t, q1t, q2b, q2t, q4b, q4t⟩ m
    fin_cases m
    · exact ⟨q0b, q0t⟩
    · exact ⟨q1b, q1t⟩
    · exact ⟨q2b, q2t⟩
    · exact ⟨q3b, q3t⟩
    · exact ⟨q4b, q4t⟩
  · intro h
    exact ⟨(h 3).1, (h 0).1, (h 1).1, (h 3).2, (h 0).2, (h 1).2, (h 2).1, (h 2).2, (h 4).1, (h 4).2⟩

/-- The six tetrahedra of the star of `45` that contain `45`. -/
def sixTets : Finset (Finset (Fin 6)) :=
  {{0, 1, 4, 5}, {0, 2, 4, 5}, {0, 3, 4, 5}, {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}}

/-- The weights of the six tetrahedra of the star in a colouring do not vanish. -/
def sixW (r : ℕ) (col : Finset (Fin 6) → ℕ) : Prop := ∀ F ∈ sixTets, cyTetWeight r col F ≠ 0

lemma slotTet_lt2 (n : Fin #star45) (m : Fin 5) (hm : (m : ℕ) < 2) :
    ¬ ({4, 5} : Finset (Fin 6)) ⊆ slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m := by
  rcases node_cases n with e | e | e | e <;> rw [slotTet_eq_of_eq e _ (by decide) m]
  · rw [slotTet_n1]; fin_cases m <;> first | (simp at hm; done) | decide
  · rw [slotTet_n2]; fin_cases m <;> first | (simp at hm; done) | decide
  · rw [slotTet_n3]; fin_cases m <;> first | (simp at hm; done) | decide
  · rw [slotTet_n4]; fin_cases m <;> first | (simp at hm; done) | decide

lemma slotTet_ge2 (n : Fin #star45) (m : Fin 5) (hm : 2 ≤ (m : ℕ)) :
    slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m ∈ sixTets := by
  rcases node_cases n with e | e | e | e <;> rw [slotTet_eq_of_eq e _ (by decide) m]
  · rw [slotTet_n1]; fin_cases m <;> first | (simp at hm; done) | decide
  · rw [slotTet_n2]; fin_cases m <;> first | (simp at hm; done) | decide
  · rw [slotTet_n3]; fin_cases m <;> first | (simp at hm; done) | decide
  · rw [slotTet_n4]; fin_cases m <;> first | (simp at hm; done) | decide

lemma tetFace_subset_slotTet {s : Finset (Fin 6)} (h : #s = 5) (m : Fin 5) (j : Fin 4) :
    tetFace s h m j ⊆ slotTet s h m := by
  rw [tetFace_eq]; exact Finset.erase_subset _ _

/-- A colouring that agrees with another on the tetrahedron of a slot and its faces has the same legs and colour
there. -/
lemma slot_congr_col {s : Finset (Fin 6)} (h : #s = 5) {col col' : Finset (Fin 6) → ℕ} (m : Fin 5)
    (hc : ∀ F ⊆ slotTet s h m, col' F = col F) :
    slotLow (revJ (vertJ col' s h)) m = slotLow (revJ (vertJ col s h)) m ∧
      slotUp (revJ (vertJ col' s h)) m = slotUp (revJ (vertJ col s h)) m ∧
      revI (vertI col' s h) m = revI (vertI col s h) m := by
  have hf : ∀ j, col' (tetFace s h m j) = col (tetFace s h m j) := fun j => hc _ (tetFace_subset_slotTet h m j)
  refine ⟨?_, ?_, ?_⟩
  · rw [slotLow_vert, slotLow_vert]; simp only [hf]
  · rw [slotUp_vert, slotUp_vert]; simp only [hf]
  · rw [revI_vertI_apply, revI_vertI_apply]; exact hc _ subset_rfl

/-- **The triads of a slot of the outer tetrahedra** (the slots `0, 1`) from the outer triads. -/
lemma slotQAdm_lt2 {r : ℕ} {c col' : Finset (Fin 6) → ℕ} (hout : star45OutAdm r c)
    (hcol : ∀ F, ¬ ({4, 5} : Finset (Fin 6)) ⊆ F → col' F = c F) (n : Fin #star45) (m : Fin 5) (hm : (m : ℕ) < 2) :
    qAdm r (slotLow (revJ (vertJ col' (starNode star45 n) (star45_card _ (starNode_mem _ n)))) m).1
        (slotLow (revJ (vertJ col' (starNode star45 n) (star45_card _ (starNode_mem _ n)))) m).2
        (revI (vertI col' (starNode star45 n) (star45_card _ (starNode_mem _ n))) m) ∧
      qAdm r (slotUp (revJ (vertJ col' (starNode star45 n) (star45_card _ (starNode_mem _ n)))) m).1
        (slotUp (revJ (vertJ col' (starNode star45 n) (star45_card _ (starNode_mem _ n)))) m).2
        (revI (vertI col' (starNode star45 n) (star45_card _ (starNode_mem _ n))) m) := by
  have hsub := slotTet_lt2 n m hm
  obtain ⟨hL, hU, hI⟩ := slot_congr_col (star45_card _ (starNode_mem _ n)) (col := c) (col' := col') m
    (fun F hF => hcol F (fun h45 => hsub (h45.trans hF)))
  rw [hL, hU, hI]
  have ho := hout (starNode star45 n) (starNode_mem _ n)
  fin_cases m
  · exact ⟨ho.1, ho.2.1⟩
  · exact ⟨ho.2.2.1, ho.2.2.2⟩
  all_goals simp at hm

/-- **The triads of a slot of a tetrahedron of nonzero weight.** -/
lemma slotQAdm_ge2 {r : ℕ} (col' : Finset (Fin 6) → ℕ) (n : Fin #star45) (m : Fin 5)
    (hw0 : cyTetWeight r col' (slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m) ≠ 0) :
    qAdm r (slotLow (revJ (vertJ col' (starNode star45 n) (star45_card _ (starNode_mem _ n)))) m).1
        (slotLow (revJ (vertJ col' (starNode star45 n) (star45_card _ (starNode_mem _ n)))) m).2
        (revI (vertI col' (starNode star45 n) (star45_card _ (starNode_mem _ n))) m) ∧
      qAdm r (slotUp (revJ (vertJ col' (starNode star45 n) (star45_card _ (starNode_mem _ n)))) m).1
        (slotUp (revJ (vertJ col' (starNode star45 n) (star45_card _ (starNode_mem _ n)))) m).2
        (revI (vertI col' (starNode star45 n) (star45_card _ (starNode_mem _ n))) m) := by
  have key := tree45.cyTetWeight_slot (r := r) star45_card col' (o33 (-1)) n m col' (fun _ _ => rfl)
  have hY : (tlDelta r (col' (slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m)) /
      (tlTheta r ((tree45.toGlue star45_card col' (o33 (-1))).src n m).1
          ((tree45.toGlue star45_card col' (o33 (-1))).src n m).2
          (col' (slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m)) *
        tlTheta r ((tree45.toGlue star45_card col' (o33 (-1))).tgt n m).1
          ((tree45.toGlue star45_card col' (o33 (-1))).tgt n m).2
          (col' (slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m))) : ℝ) ≠ 0 := by
    intro h0
    apply hw0
    have : ((cyTetWeight r col' (slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m) : ℝ) : ℂ) = 0 := by
      rw [key, h0]; simp
    exact_mod_cast this
  obtain ⟨-, hth⟩ := div_ne_zero_iff.1 hY
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hth
  have q1 := qAdm_of_tlTheta_ne h1
  have q2 := qAdm_of_tlTheta_ne h2
  simp only [GlueTree.src, GlueTree.tgt, NodeKind.slotSrc, NodeKind.slotTgt] at q1 q2
  by_cases hr : ((tree45.toGlue star45_card col' (o33 (-1))).kind n).refl = true
  · simp only [hr, ↓reduceIte] at q1 q2
    exact ⟨q2, q1⟩
  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at q1 q2
    exact ⟨q1, q2⟩

/-- **The ten triads of every node of the star of `45`** at the level, from the outer triads and the weights of the
six tetrahedra. -/
lemma nodeQAdm {r : ℕ} {c col' : Finset (Fin 6) → ℕ} (hout : star45OutAdm r c)
    (hcol : ∀ F, ¬ ({4, 5} : Finset (Fin 6)) ⊆ F → col' F = c F) (h6 : sixW r col') (n : Fin #star45) :
    Net15jQAdm r (revJ (vertJ col' (starNode star45 n) (star45_card _ (starNode_mem _ n))))
      (revI (vertI col' (starNode star45 n) (star45_card _ (starNode_mem _ n)))) := by
  rw [net15jQAdm_iff_slots]
  intro m
  by_cases hm : (m : ℕ) < 2
  · exact slotQAdm_lt2 hout hcol n m hm
  · exact slotQAdm_ge2 col' n m (h6 _ (slotTet_ge2 n m (by omega)))

end nodeFacts

/-! ### Channels of the glued tetrahedra -/

section chan

lemma card_tetFace' {s : Finset (Fin 6)} (h : #s = 5) (m : Fin 5) (j : Fin 4) : #(tetFace s h m j) = 3 := by
  rw [tetFace_eq, Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ _), card_slotTet]

/-- The four faces of the tetrahedron of a slot fuse in pairs (the lower and the upper legs) into the colour `w`. -/
def TetTri (col : Finset (Fin 6) → ℕ) (s : Finset (Fin 6)) (h : #s = 5) (m : Fin 5) (w : ℕ) : Prop :=
  IsTriad (col (tetFace s h m 1)) (col (tetFace s h m 3)) w ∧ IsTriad (col (tetFace s h m 0)) (col (tetFace s h m 2)) w

lemma slotTriad_iff {s : Finset (Fin 6)} (h : #s = 5) (col : Finset (Fin 6) → ℕ) (m : Fin 5) (w : ℕ) :
    (IsTriad (slotLow (revJ (vertJ col s h)) m).1 (slotLow (revJ (vertJ col s h)) m).2 w ∧
      IsTriad (slotUp (revJ (vertJ col s h)) m).1 (slotUp (revJ (vertJ col s h)) m).2 w) ↔ TetTri col s h m w := by
  rw [slotLow_vert, slotUp_vert]
  unfold TetTri IsTriad
  split_ifs <;> (try dsimp only) <;> omega

lemma tetFace_congr {s s' : Finset (Fin 6)} (h : #s = 5) (h' : #s' = 5) {m m' : Fin 5}
    (hts : slotTet s h m = slotTet s' h' m') (j : Fin 4) : tetFace s h m j = tetFace s' h' m' j := by
  have key : ∀ (A B : Finset (Fin 6)) (hA : #A = 4) (hB : #B = 4), A = B →
      A.orderEmbOfFin hA j = B.orderEmbOfFin hB j := by
    rintro A B hA hB rfl; rfl
  rw [tetFace_eq, tetFace_eq, key _ _ (card_slotTet s h m) (card_slotTet s' h' m') hts, hts]

lemma tetTri_congr_tet {col : Finset (Fin 6) → ℕ} {s s' : Finset (Fin 6)} (h : #s = 5) (h' : #s' = 5) {m m' : Fin 5}
    (hts : slotTet s h m = slotTet s' h' m') (w : ℕ) : TetTri col s h m w ↔ TetTri col s' h' m' w := by
  unfold TetTri
  simp only [tetFace_congr h h' hts]

lemma tetTri_congr_col {col col' : Finset (Fin 6) → ℕ} (hc : ∀ F, #F = 3 → col F = col' F) {s : Finset (Fin 6)}
    (h : #s = 5) (m : Fin 5) (w : ℕ) : TetTri col s h m w ↔ TetTri col' s h m w := by
  have hf : ∀ j, col (tetFace s h m j) = col' (tetFace s h m j) := fun j => hc _ (card_tetFace' h m j)
  unfold TetTri
  simp only [hf]

lemma slotTet_root45 (m : Fin 5) :
    slotTet (starNode star45 root45) (star45_card _ (starNode_mem _ root45)) m =
      ![({1, 2, 3, 4} : Finset (Fin 6)), {1, 2, 3, 5}, {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}] m := by
  rw [slotTet_eq_of_eq starNode_root45 (star45_card _ (starNode_mem _ root45)) (by decide) m, slotTet_n1]

lemma slotTet_root45_2 :
    slotTet (starNode star45 root45) (star45_card _ (starNode_mem _ root45)) 2 = {1, 2, 4, 5} := by
  rw [slotTet_root45]; rfl

lemma slotTet_root45_3 :
    slotTet (starNode star45 root45) (star45_card _ (starNode_mem _ root45)) 3 = {1, 3, 4, 5} := by
  rw [slotTet_root45]; rfl

lemma slotTet_root45_4 :
    slotTet (starNode star45 root45) (star45_card _ (starNode_mem _ root45)) 4 = {2, 3, 4, 5} := by
  rw [slotTet_root45]; rfl

/-- **A tetrahedron of the root fuses**: its faces fuse in pairs into some colour within the level. -/
def TetChan (r : ℕ) (col : Finset (Fin 6) → ℕ) (m : Fin 5) : Prop :=
  ∃ w, w ≤ r - 2 ∧ TetTri col (starNode star45 root45) (star45_card _ (starNode_mem _ root45)) m w

lemma cotree_ne {r : ℕ} {col' : Finset (Fin 6) → ℕ}
    (hcot : cyTetWeight r col' {0, 1, 4, 5} ≠ 0 ∧ cyTetWeight r col' {0, 2, 4, 5} ≠ 0 ∧
      cyTetWeight r col' {0, 3, 4, 5} ≠ 0) {F : Finset (Fin 6)} (hmem : F ∈ sixTets) (hnt : ¬ treeTet F) :
    cyTetWeight r col' F ≠ 0 := by
  simp only [sixTets, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hcot.1
  · exact hcot.2.1
  · exact hcot.2.2
  · exact absurd (Or.inl rfl) hnt
  · exact absurd (Or.inr (Or.inl rfl)) hnt
  · exact absurd (Or.inr (Or.inr rfl)) hnt

/-- **The slots of the star of `45` that do not carry a glued tetrahedron have triads at the level**, in a colouring
that agrees with the outer colours and has the cotree weights nonzero. -/
lemma slotTriad_nontree {r : ℕ} {c col' : Finset (Fin 6) → ℕ} (hout : star45OutAdm r c)
    (hcol : ∀ F, ¬ ({4, 5} : Finset (Fin 6)) ⊆ F → col' F = c F)
    (hcot : cyTetWeight r col' {0, 1, 4, 5} ≠ 0 ∧ cyTetWeight r col' {0, 2, 4, 5} ≠ 0 ∧
      cyTetWeight r col' {0, 3, 4, 5} ≠ 0) (n : Fin #star45) (m : Fin 5)
    (hnt : ¬ treeTet (slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m)) :
    qAdm r (slotLow (revJ (vertJ col' (starNode star45 n) (star45_card _ (starNode_mem _ n)))) m).1
        (slotLow (revJ (vertJ col' (starNode star45 n) (star45_card _ (starNode_mem _ n)))) m).2
        (revI (vertI col' (starNode star45 n) (star45_card _ (starNode_mem _ n))) m) ∧
      qAdm r (slotUp (revJ (vertJ col' (starNode star45 n) (star45_card _ (starNode_mem _ n)))) m).1
        (slotUp (revJ (vertJ col' (starNode star45 n) (star45_card _ (starNode_mem _ n)))) m).2
        (revI (vertI col' (starNode star45 n) (star45_card _ (starNode_mem _ n))) m) := by
  by_cases hm : (m : ℕ) < 2
  · exact slotQAdm_lt2 hout hcol n m hm
  · exact slotQAdm_ge2 col' n m (cotree_ne hcot (slotTet_ge2 n m (by omega)) hnt)

end chan



/-! ### The glued word does not read the colours of the glued tetrahedra -/

section indep

variable (col col' : Finset (Fin 6) → ℕ)
  (h : ∀ F, F ≠ {1, 2, 4, 5} → F ≠ {1, 3, 4, 5} → F ≠ {2, 3, 4, 5} → col' F = col F)

include h in
lemma tree45_agree_tri : ∀ F : Finset (Fin 6), #F ≤ 3 → col' F = col F := fun F hF =>
  h F (fun e => by subst e; revert hF; decide) (fun e => by subst e; revert hF; decide)
    (fun e => by subst e; revert hF; decide)

include h in
lemma tree45_agree_slot (n : Fin #star45) (m : Fin 5)
    (hn : ¬ treeTet (slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m)) :
    col' (slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m) =
      col (slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m) :=
  h _ (fun e => hn (Or.inl e)) (fun e => hn (Or.inr (Or.inl e))) (fun e => hn (Or.inr (Or.inr e)))

include h in
lemma tree45_indep_h0 (o : Finset (Fin 6) → ℤ) (m : Fin 5)
    (hm : (tree45.toGlue star45_card col' o).kid root45 m = none) :
    (tree45.toGlue star45_card col' o).I root45 m = (tree45.toGlue star45_card col o).I root45 m := by
  rw [kid_eq_none_iff] at hm
  have hm' : ¬ (2 ≤ (m : ℕ)) := by
    intro h2
    apply hm
    refine ⟨rfl, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  refine tree45_agree_slot col col' h root45 m (fun ht => hm' ?_)
  rcases (treeTet_slot root45 m).1 ht with h' | h'
  · exact h'.2
  · exact absurd rfl h'.1

include h in
lemma tree45_indep_h1 (o : Finset (Fin 6) → ℤ) (m : Fin 5) (c : Fin #star45) (m' : Fin 5) (xl xu : Bool)
    (hk : (tree45.toGlue star45_card col' o).kid root45 m = some (c, m', xl, xu)) :
    (∀ m'', (tree45.toGlue star45_card col' o).kid c m'' = none) ∧
      ∀ m'', m'' ≠ m' → (tree45.toGlue star45_card col' o).I c m'' = (tree45.toGlue star45_card col o).I c m'' := by
  have hsome : ((tree45.toGlue star45_card col' o).kid root45 m).isSome := by rw [hk]; rfl
  rw [kid_isSome_iff] at hsome
  obtain ⟨-, hm234⟩ := hsome
  obtain ⟨hkid, htet⟩ := tree45.toGlue_kid star45_card col' o hk
  have hcr : c ≠ root45 := fun e => hkid.1 (by rw [e]; exact starNode_root45)
  refine ⟨fun m'' => ?_, fun m'' hm'' => ?_⟩
  · rw [kid_eq_none_iff]
    exact fun h' => hcr h'.1
  · have hm2 : 2 ≤ (m : ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm234
      rcases hm234 with rfl | rfl | rfl <;> decide
    have htree : treeTet (slotTet (starNode star45 c) (star45_card _ (starNode_mem _ c)) m') := by
      rw [htet]; exact (treeTet_slot root45 m).2 (Or.inl ⟨rfl, hm2⟩)
    have hm4 : (m' : ℕ) = 4 := by
      rcases (treeTet_slot c m').1 htree with h' | h'
      · exact absurd h'.1 hcr
      · rw [h'.2]; rfl
    have hne : ¬ treeTet (slotTet (starNode star45 c) (star45_card _ (starNode_mem _ c)) m'') := by
      intro ht
      rcases (treeTet_slot c m'').1 ht with h' | h'
      · exact hcr h'.1
      · apply hm''
        apply Fin.ext
        rw [hm4, h'.2]
        rfl
    exact tree45_agree_slot col col' h c m'' hne

include h in
lemma glueWord_tree45_indep (o : Finset (Fin 6) → ℤ) (θ : ℝ) :
    (tree45.toGlue star45_card col' o).glueWord θ 2 root45 =
      (tree45.toGlue star45_card col o).glueWord θ 2 root45 := by
  have htri := tree45_agree_tri col col' h
  refine GlueTree.glueWord_two_congr (tree45.toGlue star45_card col' o) (tree45.toGlue star45_card col o)
    (fun n => rfl) (fun n m => rfl)
    (fun n x y z => (StarTree.revJ_vertJ_congr col htri _ (star45_card _ (starNode_mem _ n)) x y z).symm) θ root45
    (fun m hm => tree45_indep_h0 col col' h o m hm) (fun m c m' xl xu hk => tree45_indep_h1 col col' h o m c m' xl xu hk)

end indep

/-! ### The glued slots of the root and their assignments -/

section glueSlots

/-- The three glued slots of the root of `tree45`. -/
noncomputable def treeE : Finset (Fin #star45 × Fin 5) := {(root45, 2), (root45, 3), (root45, 4)}

lemma mem_treeE {x : Fin #star45 × Fin 5} :
    x ∈ treeE ↔ x.1 = root45 ∧ x.2 ∈ ({2, 3, 4} : Finset (Fin 5)) := by
  obtain ⟨n, m⟩ := x
  simp only [treeE, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  tauto

variable (col : Finset (Fin 6) → ℕ) (o : Finset (Fin 6) → ℤ)

lemma kidSet_root45 : (tree45.toGlue star45_card col o).kidSet root45 = {2, 3, 4} := by
  rw [kidSet_tree45]; simp

lemma subE_tree45 : (tree45.toGlue star45_card col o).subE 2 root45 = treeE := by
  have hk := kidSet_root45 col o
  have h1 : ∀ m ∈ ({2, 3, 4} : Finset (Fin 5)),
      (tree45.toGlue star45_card col o).subE 1 ((tree45.toGlue star45_card col o).child root45 m) = ∅ := by
    intro m hm
    have hmem : m ∈ (tree45.toGlue star45_card col o).kidSet root45 := by rw [hk]; exact hm
    have hc := (tree45.toGlue_child star45_card col o hmem).1
    have hcr : (tree45.toGlue star45_card col o).child root45 m ≠ root45 := fun e =>
      hc (by rw [e]; exact starNode_root45)
    simp [GlueTree.subE, kidSet_tree45, hcr]
  have h2 : (({2, 3, 4} : Finset (Fin 5)).biUnion fun m =>
      (tree45.toGlue star45_card col o).subE 1 ((tree45.toGlue star45_card col o).child root45 m)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨m, hm, hx⟩ := hx
    rw [h1 m hm] at hx
    simp at hx
  show (tree45.toGlue star45_card col o).subE (1 + 1) root45 = treeE
  rw [GlueTree.subE, hk, h2, Finset.union_empty]
  ext ⟨n, m⟩
  simp only [mem_treeE, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, h1', h2'⟩
    subst h2'
    exact ⟨h1'.symm, ha⟩
  · rintro ⟨h1', h2'⟩
    exact ⟨m, h2', h1'.symm, rfl⟩

lemma starTet_root45 (m : Fin 5) : starTet star45_card (root45, m) =
    ![({1, 2, 3, 4} : Finset (Fin 6)), {1, 2, 3, 5}, {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}] m := by
  show slotTet (starNode star45 root45) (star45_card _ (starNode_mem _ root45)) m = _
  rw [slotTet_eq_of_eq starNode_root45 _ (by decide) m, slotTet_n1]

lemma starTet_root45_2 : starTet star45_card (root45, 2) = {1, 2, 4, 5} := by rw [starTet_root45]; rfl

lemma starTet_root45_3 : starTet star45_card (root45, 3) = {1, 3, 4, 5} := by rw [starTet_root45]; rfl

lemma starTet_root45_4 : starTet star45_card (root45, 4) = {2, 3, 4, 5} := by rw [starTet_root45]; rfl

lemma colE_treeE (col : Finset (Fin 6) → ℕ) (e' : Fin #star45 × Fin 5 → ℕ) (F : Finset (Fin 6)) :
    colE star45_card col treeE e' F =
      if F = {1, 2, 4, 5} then e' (root45, 2) else if F = {1, 3, 4, 5} then e' (root45, 3)
        else if F = {2, 3, 4, 5} then e' (root45, 4) else col F := by
  classical
  unfold colE
  by_cases h : ∃ x ∈ treeE, starTet star45_card x = F
  · rw [dif_pos h]
    have hsp := Classical.choose_spec h
    generalize Classical.choose h = x at hsp ⊢
    obtain ⟨hx, hF⟩ := hsp
    obtain ⟨n, m⟩ := x
    rw [mem_treeE] at hx
    obtain ⟨hn, hm⟩ := hx
    simp only at hn hm
    subst hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · rw [starTet_root45_2] at hF; subst hF; simp
    · rw [starTet_root45_3] at hF; subst hF; simp (config := {decide := true})
    · rw [starTet_root45_4] at hF; subst hF; simp (config := {decide := true})
  · rw [dif_neg h]
    have h1 : F ≠ {1, 2, 4, 5} := fun e => h ⟨(root45, 2), by simp [mem_treeE], by rw [starTet_root45_2, e]⟩
    have h2 : F ≠ {1, 3, 4, 5} := fun e => h ⟨(root45, 3), by simp [mem_treeE], by rw [starTet_root45_3, e]⟩
    have h3 : F ≠ {2, 3, 4, 5} := fun e => h ⟨(root45, 4), by simp [mem_treeE], by rw [starTet_root45_4, e]⟩
    simp only [h1, h2, h3, if_false]

lemma colE_treeE_star24Col (c : Finset (Fin 6) → ℕ) (a b d e t₁ t₂ t₃ w₄ w₅ w₆ : ℕ)
    (e' : Fin #star45 × Fin 5 → ℕ) :
    colE star45_card (star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆) treeE e' =
      star24Col c a b d e t₁ t₂ t₃ (e' (root45, 2)) (e' (root45, 3)) (e' (root45, 4)) := by
  funext F
  rw [colE_treeE]
  by_cases h1 : F = {1, 2, 4, 5}
  · subst h1; simp [star24Col_1245]
  by_cases h2 : F = {1, 3, 4, 5}
  · subst h2; simp (config := {decide := true}) [star24Col_1345]
  by_cases h3 : F = {2, 3, 4, 5}
  · subst h3; simp (config := {decide := true}) [star24Col_2345]
  · simp only [h1, h2, h3, if_false]
    exact star24Col_congr_tree c a b d e t₁ t₂ t₃ w₄ w₅ w₆ _ _ _ ⟨h1, h2, h3⟩

/-- The assignment of the colours `t₄, t₅, t₆` to the three glued slots, zero elsewhere. -/
noncomputable def gE (t₄ t₅ t₆ : ℕ) : Fin #star45 × Fin 5 → ℕ := fun x =>
  if x = (root45, 2) then t₄ else if x = (root45, 3) then t₅ else if x = (root45, 4) then t₆ else 0

lemma gE_2 (t₄ t₅ t₆ : ℕ) : gE t₄ t₅ t₆ (root45, 2) = t₄ := by simp [gE]

lemma gE_3 (t₄ t₅ t₆ : ℕ) : gE t₄ t₅ t₆ (root45, 3) = t₅ := by simp [gE]

lemma gE_4 (t₄ t₅ t₆ : ℕ) : gE t₄ t₅ t₆ (root45, 4) = t₆ := by simp [gE]

lemma gE_off (t₄ t₅ t₆ : ℕ) {x : Fin #star45 × Fin 5} (hx : x ∉ treeE) : gE t₄ t₅ t₆ x = 0 := by
  have h2 : x ≠ (root45, 2) := fun e => hx (by rw [e]; simp [mem_treeE])
  have h3 : x ≠ (root45, 3) := fun e => hx (by rw [e]; simp [mem_treeE])
  have h4 : x ≠ (root45, 4) := fun e => hx (by rw [e]; simp [mem_treeE])
  simp [gE, h2, h3, h4]

/-- **A sum over the assignments of colours below the level to the three glued slots** is the triple sum over the
colours. -/
lemma sum_asgn_treeE (n : ℕ) (φ : (Fin #star45 × Fin 5 → ℕ) → ℂ) :
    ∑ e ∈ asgn treeE (fun _ => range n) 0, φ e =
      ∑ t₆ ∈ range n, ∑ t₅ ∈ range n, ∑ t₄ ∈ range n, φ (gE t₄ t₅ t₆) := by
  have hR : ∑ t₆ ∈ range n, ∑ t₅ ∈ range n, ∑ t₄ ∈ range n, φ (gE t₄ t₅ t₆) =
      ∑ p ∈ range n ×ˢ (range n ×ˢ range n), φ (gE p.2.2 p.2.1 p.1) := by
    simp only [Finset.sum_product]
  rw [hR]
  refine Finset.sum_nbij' (fun e => (e (root45, 4), (e (root45, 3), e (root45, 2))))
    (fun p => gE p.2.2 p.2.1 p.1) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_product]
    exact ⟨asgn_on he (mem_treeE.2 ⟨rfl, by simp⟩), asgn_on he (mem_treeE.2 ⟨rfl, by simp⟩),
      asgn_on he (mem_treeE.2 ⟨rfl, by simp⟩)⟩
  · intro p hp
    simp only [Finset.mem_product] at hp
    simp only [asgn, Fintype.mem_piFinset]
    intro x
    by_cases hx : x ∈ treeE
    · simp only [hx, ↓reduceIte]
      rw [mem_treeE] at hx
      obtain ⟨n', m⟩ := x
      obtain ⟨hn, hm⟩ := hx
      simp only at hn hm
      subst hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · rw [gE_2]; exact hp.2.2
      · rw [gE_3]; exact hp.2.1
      · rw [gE_4]; exact hp.1
    · simp only [hx, ↓reduceIte, Finset.mem_singleton]
      exact gE_off _ _ _ hx
  · intro e he
    funext x
    by_cases hx : x ∈ treeE
    · rw [mem_treeE] at hx
      obtain ⟨n', m⟩ := x
      obtain ⟨hn, hm⟩ := hx
      simp only at hn hm
      subst hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · rw [gE_2]
      · rw [gE_3]
      · rw [gE_4]
    · rw [gE_off _ _ _ hx, asgn_off he hx]
  · intro p hp
    simp only [gE_2, gE_3, gE_4]
  · intro e he
    have : gE (e (root45, 2)) (e (root45, 3)) (e (root45, 4)) = e := by
      funext x
      by_cases hx : x ∈ treeE
      · rw [mem_treeE] at hx
        obtain ⟨n', m⟩ := x
        obtain ⟨hn, hm⟩ := hx
        simp only at hn hm
        subst hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rw [gE_2]
        · rw [gE_3]
        · rw [gE_4]
      · rw [gE_off _ _ _ hx, asgn_off he hx]
    simp only [this]

end glueSlots

/-! ### The geometry of the glued tree of `45` -/

section geom

lemma hpm45 : ∀ t : Finset (Fin 6), ∀ a ∈ star45, ∀ b ∈ star45, ∀ c ∈ star45, t ⊆ a → t ⊆ b → t ⊆ c → #t = 4 →
    a = b ∨ a = c ∨ b = c := by
  intro t a ha b hb c hc hta htb htc ht
  simp only [star45, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    first | (left; rfl) | (right; left; rfl) | (right; right; rfl) | (exfalso; revert hta htb htc ht; revert t; decide)

lemma update_le {f : Finset (Fin 6) → ℕ} {B : ℕ} {x : Finset (Fin 6)} {v : ℕ} (hf : ∀ F, f F ≤ B) (hv : v ≤ B) :
    ∀ F, Function.update f x v F ≤ B := by
  intro F
  rw [Function.update_apply]
  split_ifs
  · exact hv
  · exact hf F

lemma star24Col_le {r : ℕ} {c : Finset (Fin 6) → ℕ} (hc : ∀ F, c F ≤ r - 2) {a b d e t₁ t₂ t₃ t₄ t₅ t₆ : ℕ}
    (ha : a ≤ r - 2) (hb : b ≤ r - 2) (hd : d ≤ r - 2) (he : e ≤ r - 2) (ht₁ : t₁ ≤ r - 2) (ht₂ : t₂ ≤ r - 2)
    (ht₃ : t₃ ≤ r - 2) (ht₄ : t₄ ≤ r - 2) (ht₅ : t₅ ≤ r - 2) (ht₆ : t₆ ≤ r - 2) :
    ∀ F, star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆ F ≤ r - 2 := by
  unfold star24Col
  exact update_le (update_le (update_le (update_le (update_le (update_le (update_le (update_le (update_le
    (update_le hc ht₆) ht₅) ht₄) ht₃) ht₂) ht₁) he) hd) hb) ha

lemma parentIdx_tree45 {c : Fin #star45} (hc : starNode star45 c ≠ {1, 2, 3, 4, 5}) :
    tree45.parentIdx c = root45 := by
  apply root45_unique
  exact (tree45.starNode_parentIdx hc).trans rfl

lemma upTet_tree45 (c : Fin #star45) : tree45.upTet c = starNode star45 c ∩ {1, 2, 3, 4, 5} := rfl

lemma cslot_tree45 {c : Fin #star45} (hc : starNode star45 c ≠ {1, 2, 3, 4, 5}) :
    tree45.cslot star45_card c = 4 := by
  have hcard : #(tree45.upTet c) = 4 := tree45.parent_tet _ (starNode_mem _ c) hc
  have h := slotTet_slotOf (starNode star45 c) (star45_card _ (starNode_mem _ c)) (t := tree45.upTet c)
    (by rw [upTet_tree45]; exact Finset.inter_subset_left) hcard
  apply StarTree.slotTet_injective (star45_card _ (starNode_mem _ c))
  refine h.trans ?_
  rw [upTet_tree45]
  rcases node_cases c with e | e | e | e
  · exact absurd e hc
  · rw [slotTet_eq_of_eq e _ (by decide) 4, slotTet_n2, e]; decide
  · rw [slotTet_eq_of_eq e _ (by decide) 4, slotTet_n3, e]; decide
  · rw [slotTet_eq_of_eq e _ (by decide) 4, slotTet_n4, e]; decide

lemma pslot_tree45 {c : Fin #star45} (hc : starNode star45 c ≠ {1, 2, 3, 4, 5}) :
    ((tree45.pslot star45_card c : Fin 5) : ℕ) =
      if starNode star45 c = {0, 1, 2, 4, 5} then 2 else if starNode star45 c = {0, 1, 3, 4, 5} then 3 else 4 := by
  have hk := tree45.isKid_parent star45_card hc
  rw [parentIdx_tree45 hc, isKid_root45] at hk
  generalize tree45.pslot star45_card c = k at hk ⊢
  obtain ⟨-, hk⟩ := hk
  rcases node_cases c with e | e | e | e
  · exact absurd e hc
  · rw [e] at hk ⊢; fin_cases k <;> revert hk <;> decide
  · rw [e] at hk ⊢; fin_cases k <;> revert hk <;> decide
  · rw [e] at hk ⊢; fin_cases k <;> revert hk <;> decide

lemma xUp_tree45 {c : Fin #star45} (hc : starNode star45 c ≠ {1, 2, 3, 4, 5}) :
    tree45.xUp star45_card c = decide (starNode star45 c = {0, 1, 3, 4, 5}) := by
  unfold StarTree.xUp
  rw [pslot_tree45 hc, cslot_tree45 hc]
  rcases node_cases c with e | e | e | e
  · exact absurd e hc
  · simp only [e]; decide
  · simp only [e]; decide
  · simp only [e]; decide

lemma depth_root45 : tree45.depth (starNode star45 root45) = 0 := by
  rw [starNode_root45, StarTree.depth]
  have : ¬ (({1, 2, 3, 4, 5} : Finset (Fin 6)) ∈ star45 ∧ ({1, 2, 3, 4, 5} : Finset (Fin 6)) ≠ tree45.root) :=
    fun h => h.2 rfl
  rw [dif_neg this]

lemma depth_child {c : Fin #star45} (hc : starNode star45 c ≠ {1, 2, 3, 4, 5}) :
    tree45.depth (starNode star45 c) = 1 := by
  rw [tree45.depth_of_ne_root (starNode_mem _ c) hc]
  show tree45.depth ({1, 2, 3, 4, 5} : Finset (Fin 6)) + 1 = 1
  rw [← starNode_root45, depth_root45]

variable (col : Finset (Fin 6) → ℕ) (o : Finset (Fin 6) → ℤ)

lemma refl_root45 : ((tree45.toGlue star45_card col o).kind root45).refl = false := by
  show decide (tree45.depth (starNode star45 root45) % 2 = 1) = false
  rw [depth_root45]; rfl

lemma refl_child {c : Fin #star45} (hc : starNode star45 c ≠ {1, 2, 3, 4, 5}) :
    ((tree45.toGlue star45_card col o).kind c).refl = true := by
  show decide (tree45.depth (starNode star45 c) % 2 = 1) = true
  rw [depth_child hc]; rfl

lemma revJ_vertJ_eq {s : Finset (Fin 6)} (h : #s = 5) (f : Fin 5 → Fin 6) (hf : StrictMono f) (hs : ∀ i, f i ∈ s)
    (F : Finset (Fin 5)) :
    revJ (vertJ col s h) F = col (F.image fun k => f (Fin.rev k)) := by
  rw [revJ_vertJ_apply, Finset.map_map, Finset.map_eq_image]
  congr 1
  apply Finset.image_congr
  intro k _
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.revPerm_apply, RelEmbedding.coe_toEmbedding]
  exact (congrFun (Finset.orderEmbOfFin_unique h hs hf) (Fin.rev k)).symm

lemma src_root45_3 : (tree45.toGlue star45_card col o).src root45 3 = (col {1, 3, 4}, col {1, 4, 5}) := by
  have hJ : ∀ F G, (F.image fun k => ![1, 2, 3, 4, 5] (Fin.rev k)) = G →
      (tree45.toGlue star45_card col o).J root45 F = col G := by
    intro F G hFG
    rw [← hFG]
    exact revJ_vertJ_eq col (star45_card _ (starNode_mem _ root45)) ![1, 2, 3, 4, 5]
      (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> decide)
      (fun i => by rw [starNode_root45]; fin_cases i <;> decide) F
  show ((tree45.toGlue star45_card col o).kind root45).slotSrc _ 3 = _
  unfold NodeKind.slotSrc
  rw [refl_root45 col o]
  simp only [Bool.false_eq_true, ↓reduceIte]
  show ((tree45.toGlue star45_card col o).J root45 {1, 2, 4}, (tree45.toGlue star45_card col o).J root45 {0, 1, 4}) = _
  rw [hJ _ {1, 3, 4} (by decide), hJ _ {1, 4, 5} (by decide)]

lemma src_child_4 {c : Fin #star45} (hc : starNode star45 c = {0, 1, 3, 4, 5}) :
    (tree45.toGlue star45_card col o).src c 4 = (col {3, 4, 5}, col {1, 3, 5}) := by
  have hne : starNode star45 c ≠ {1, 2, 3, 4, 5} := by rw [hc]; decide
  have hJ : ∀ F G, (F.image fun k => ![0, 1, 3, 4, 5] (Fin.rev k)) = G →
      (tree45.toGlue star45_card col o).J c F = col G := by
    intro F G hFG
    rw [← hFG]
    exact revJ_vertJ_eq col (star45_card _ (starNode_mem _ c)) ![0, 1, 3, 4, 5]
      (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> decide)
      (fun i => by rw [hc]; fin_cases i <;> decide) F
  show ((tree45.toGlue star45_card col o).kind c).slotSrc _ 4 = _
  unfold NodeKind.slotSrc
  rw [refl_child col o hne]
  simp only [↓reduceIte]
  show ((tree45.toGlue star45_card col o).J c {0, 1, 2}, (tree45.toGlue star45_card col o).J c {0, 2, 3}) = _
  rw [hJ _ {3, 4, 5} (by decide), hJ _ {1, 3, 5} (by decide)]

end geom


/-! ### The vertex values of the glued tree of `45` -/

section nodeVal

lemma crossPhase_eq_phase45 (θ : ℝ) (C : Finset (Fin 6) → ℕ) :
    crossPhase (aHalf θ) (C {1, 3, 4}) (C {1, 4, 5}) (C {3, 4, 5}) (C {1, 3, 5}) = phase45 θ C := by
  unfold crossPhase phase45
  rw [Nat.add_comm (C {3, 4, 5}) (C {1, 3, 5}),
    Nat.add_comm (C {3, 4, 5} * (C {3, 4, 5} + 2)) (C {1, 3, 5} * (C {1, 3, 5} + 2))]

lemma phase45_congr (θ : ℝ) {C C' : Finset (Fin 6) → ℕ} (h : ∀ F : Finset (Fin 6), #F ≤ 3 → C' F = C F) :
    phase45 θ C' = phase45 θ C := by
  unfold phase45
  rw [h {1, 3, 4} (by decide), h {1, 4, 5} (by decide), h {1, 3, 5} (by decide), h {3, 4, 5} (by decide)]

variable {r : ℕ}

lemma hagree45 (Cw Ct : Finset (Fin 6) → ℕ)
    (hag : ∀ F, F ≠ {1, 2, 4, 5} → F ≠ {1, 3, 4, 5} → F ≠ {2, 3, 4, 5} → Ct F = Cw F)
    (o : Finset (Fin 6) → ℤ) (n : Fin #star45) (m : Fin 5) :
    Ct (slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m) =
      Cw (slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m) ∨
      m ∈ (tree45.toGlue star45_card Cw o).kidSet n ∨
        (starNode star45 n ≠ tree45.root ∧ m = tree45.cslot star45_card n) := by
  by_cases ht : treeTet (slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m)
  · right
    rcases (treeTet_slot n m).1 ht with ⟨hn, hm⟩ | ⟨hn, hm⟩
    · left
      subst hn
      rw [kidSet_root45]
      have h5 := m.isLt
      have : m = 2 ∨ m = 3 ∨ m = 4 := by
        rcases (by omega : (m : ℕ) = 2 ∨ (m : ℕ) = 3 ∨ (m : ℕ) = 4) with h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; exact Fin.ext h
      simpa using this
    · right
      refine ⟨ne_root45 hn, ?_⟩
      rw [cslot_tree45 (ne_root45 hn)]
      exact hm
  · left
    exact tree45_agree_slot Cw Ct hag n m ht

/-- **The closed node of the glued tree of `45` on the assignment of a colouring** is its Crane–Yetter vertex, times the
phase of the crossing at the one crossed node. -/
lemma vVal_node45 (hr : 2 ≤ r) {c : Finset (Fin 6) → ℕ} (hout : star45OutAdm r c) (Cw Ct : Finset (Fin 6) → ℕ)
    (o : Finset (Fin 6) → ℤ)
    (hag : ∀ F, F ≠ {1, 2, 4, 5} → F ≠ {1, 3, 4, 5} → F ≠ {2, 3, 4, 5} → Ct F = Cw F)
    (hCw : ∀ F, Cw F ≤ r - 2) (hCt : ∀ F, Ct F ≤ r - 2)
    (hcol : ∀ F, ¬ ({4, 5} : Finset (Fin 6)) ⊆ F → Ct F = c F) (h6 : sixW r Ct) (n : Fin #star45) :
    tree45.vVal star45_card Cw o (-(Real.pi / r)) (tree45.gOf star45_card Cw o Ct) n =
      (if starNode star45 n = {0, 1, 3, 4, 5} then phase45 (-(Real.pi / r)) Cw else 1) *
        cyVertexAt r Ct (starNode star45 n) (o (starNode star45 n)) := by
  have hQ := nodeQAdm hout hcol h6
  have htri := tree45_agree_tri Cw Ct hag
  have hadm : ∀ n : Fin #star45, Net15jAdmissible ((tree45.toGlue star45_card Cw o).J n)
      (revI (vertI Ct (starNode star45 n) (star45_card _ (starNode_mem _ n)))) := fun n =>
    (StarTree.net15jAdmissible_congr (StarTree.revJ_vertJ_congr Cw htri (starNode star45 n)
      (star45_card _ (starNode_mem _ n)))).2 (net15jAdmissible_of_qAdm (hQ n))
  have hinv : ((tree45.toGlue star45_card Cw o).kind n).inv = true ↔ o (starNode star45 n) ≠ 1 := by
    show decide (o (starNode star45 n) ≠ 1) = true ↔ _
    exact decide_eq_true_iff
  have hJ : ∀ F, revJ (vertJ Ct (starNode star45 n) (star45_card _ (starNode_mem _ n))) F ≤ r - 2 := fun F => by
    rw [revJ_vertJ_apply]; exact hCt _
  have hI : ∀ m, revI (vertI Ct (starNode star45 n) (star45_card _ (starNode_mem _ n))) m ≤ r - 2 := fun m => by
    rw [revI_vertI_apply]; exact hCt _
  rcases node_cases n with e | e | e | e
  · have hx : starNode star45 n = tree45.root ∨ tree45.xUp star45_card n = false := Or.inl e
    rw [tree45.vVal_gOf' star45_card Cw o hpm45 hr Ct n hx htri (hagree45 Cw Ct hag o n) hadm hinv hJ hI (hQ n),
      if_neg (by rw [e]; decide), one_mul]
  · have hne : starNode star45 n ≠ {1, 2, 3, 4, 5} := by rw [e]; decide
    have hx : starNode star45 n = tree45.root ∨ tree45.xUp star45_card n = false :=
      Or.inr (by rw [xUp_tree45 hne, e]; decide)
    rw [tree45.vVal_gOf' star45_card Cw o hpm45 hr Ct n hx htri (hagree45 Cw Ct hag o n) hadm hinv hJ hI (hQ n),
      if_neg (by rw [e]; decide), one_mul]
  · have hne : starNode star45 n ≠ {1, 2, 3, 4, 5} := by rw [e]; decide
    have hxc : tree45.xUp star45_card n = true := by rw [xUp_tree45 hne, e]; decide
    have hcr : starNode star45 n ≠ tree45.root := hne
    have hag' : ∀ m, m ≠ tree45.cslot star45_card n →
        Ct (slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m) =
          Cw (slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m) ∨
        m ∈ (tree45.toGlue star45_card Cw o).kidSet n := fun m hm => by
      rcases hagree45 Cw Ct hag o n m with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h.2 hm
    have hJG : ∀ s, (tree45.toGlue star45_card Cw o).J n s ≤ r - 2 := fun s => by
      show revJ (vertJ Cw (starNode star45 n) (star45_card _ (starNode_mem _ n))) s ≤ r - 2
      rw [revJ_vertJ_apply]; exact hCw _
    rw [tree45.vVal_gOf_crossed' star45_card Cw o hpm45 hr Ct n hcr hxc htri hag' hadm hJG hinv hJ hI (hQ n)]
    rw [parentIdx_tree45 hne,
      show tree45.pslot star45_card n = 3 from
        Fin.ext (by rw [pslot_tree45 hne, if_neg (by rw [e]; decide), if_pos e]; rfl),
      cslot_tree45 hne, src_root45_3 Cw o, src_child_4 Cw o e, if_pos e]
    dsimp only
    rw [crossPhase_eq_phase45]
  · have hne : starNode star45 n ≠ {1, 2, 3, 4, 5} := by rw [e]; decide
    have hx : starNode star45 n = tree45.root ∨ tree45.xUp star45_card n = false :=
      Or.inr (by rw [xUp_tree45 hne, e]; decide)
    rw [tree45.vVal_gOf' star45_card Cw o hpm45 hr Ct n hx htri (hagree45 Cw Ct hag o n) hadm hinv hJ hI (hQ n),
      if_neg (by rw [e]; decide), one_mul]

end nodeVal


/-! ### The sum over the colours of the glued tetrahedra -/

section heart

variable {r : ℕ}

lemma cot_agree {F G : Finset (Fin 6)} (hG : G ⊆ F)
    (hF : F = {0, 1, 4, 5} ∨ F = {0, 2, 4, 5} ∨ F = {0, 3, 4, 5}) :
    G ≠ {1, 2, 4, 5} ∧ G ≠ {1, 3, 4, 5} ∧ G ≠ {2, 3, 4, 5} := by
  rcases hF with rfl | rfl | rfl <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> (subst h; revert hG; decide)

lemma star24Col_cot (c : Finset (Fin 6) → ℕ) (a b d e t₁ t₂ t₃ t₄ t₅ t₆ t₄' t₅' t₆' : ℕ) {F : Finset (Fin 6)}
    (hF : F = {0, 1, 4, 5} ∨ F = {0, 2, 4, 5} ∨ F = {0, 3, 4, 5}) :
    cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) F =
      cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ t₄' t₅' t₆') F :=
  cyTetWeight_congr r fun G hG => star24Col_congr_tree c a b d e t₁ t₂ t₃ t₄ t₅ t₆ t₄' t₅' t₆' (cot_agree hG hF)

lemma prod_starNode (f : Finset (Fin 6) → ℂ) :
    ∏ n : Fin #star45, f (starNode star45 n) = ∏ s ∈ star45, f s := by
  rw [← Finset.prod_coe_sort star45 f]
  exact Fintype.prod_equiv star45.equivFin.symm _ _ (fun n => rfl)

/-- The tree weights and the four vertices of the star of `45`, in a colouring. -/
noncomputable def treeTerm (r : ℕ) (o : Finset (Fin 6) → ℤ) (C : Finset (Fin 6) → ℕ) : ℂ :=
  ((cyTetWeight r C {1, 2, 4, 5} : ℂ) * (cyTetWeight r C {1, 3, 4, 5} : ℂ) * (cyTetWeight r C {2, 3, 4, 5} : ℂ)) *
    (cyVertexAt r C {1, 2, 3, 4, 5} (o {1, 2, 3, 4, 5}) * cyVertexAt r C {0, 2, 3, 4, 5} (o {0, 2, 3, 4, 5}) *
      cyVertexAt r C {0, 1, 3, 4, 5} (o {0, 1, 3, 4, 5}) * cyVertexAt r C {0, 1, 2, 4, 5} (o {0, 1, 2, 4, 5}))

lemma gE_starTet (c : Finset (Fin 6) → ℕ) (a b d e t₁ t₂ t₃ t₄ t₅ t₆ : ℕ) :
    ∀ x ∈ treeE, gE t₄ t₅ t₆ x = star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆ (starTet star45_card x) := by
  intro x hx
  obtain ⟨n, m⟩ := x
  obtain ⟨hn, hm⟩ := mem_treeE.1 hx
  simp only at hn hm
  subst hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · rw [gE_2, starTet_root45_2, star24Col_1245]
  · rw [gE_3, starTet_root45_3, star24Col_1345]
  · rw [gE_4, starTet_root45_4, star24Col_2345]

lemma glueD_ite {N : ℕ} (G : GlueTree N) (θ : ℝ) (n : Fin N) :
    (fun m => if m ∈ G.kidSet n then G.glueD θ 2 n m else G.nodeDumb θ n m) = G.glueD θ 2 n := by
  funext m
  by_cases hm : m ∈ G.kidSet n
  · simp only [hm, ↓reduceIte]
  · simp only [hm, ↓reduceIte]
    have hk : G.kid n m = none := by
      cases hkm : G.kid n m with
      | none => rfl
      | some x => exact absurd (by simp [GlueTree.kidSet, hkm]) hm
    exact (G.glueD_of_kid_none θ hk 2).symm

/-- **One term of the sum of the glued word**: the weights of the three glued tetrahedra at the colours of an
assignment times the closed nodes on its channels are the phase of the crossing times the weight of the colouring. -/
lemma term_eq (hr : 2 ≤ r) {c : Finset (Fin 6) → ℕ} (hout : star45OutAdm r c) (Cw Ct : Finset (Fin 6) → ℕ)
    (o : Finset (Fin 6) → ℤ) (g : Fin #star45 × Fin 5 → ℕ)
    (hag : ∀ F, F ≠ {1, 2, 4, 5} → F ≠ {1, 3, 4, 5} → F ≠ {2, 3, 4, 5} → Ct F = Cw F)
    (hCw : ∀ F, Cw F ≤ r - 2) (hCt : ∀ F, Ct F ≤ r - 2)
    (hcol : ∀ F, ¬ ({4, 5} : Finset (Fin 6)) ⊆ F → Ct F = c F)
    (hcot : cyTetWeight r Ct {0, 1, 4, 5} ≠ 0 ∧ cyTetWeight r Ct {0, 2, 4, 5} ≠ 0 ∧
      cyTetWeight r Ct {0, 3, 4, 5} ≠ 0)
    (hcolE : colE star45_card Cw treeE g = Ct) (hgE : ∀ x ∈ treeE, g x = Ct (starTet star45_card x)) :
    (∏ x ∈ treeE, (cyTetWeight r (colE star45_card Cw treeE g) (starTet star45_card x) : ℂ)) *
      ∏ n : Fin #star45, tree45.vVal star45_card Cw o (-(Real.pi / r))
        (fun x => if x ∈ treeE then (tree45.toGlue star45_card Cw o).pairOf x (g x) else (0, 0)) n =
    phase45 (-(Real.pi / r)) Cw * treeTerm r o Ct := by
  have hg : (fun x => if x ∈ treeE then (tree45.toGlue star45_card Cw o).pairOf x (g x) else (0, 0)) =
      tree45.gOf star45_card Cw o Ct := by
    funext x
    by_cases hx : x ∈ treeE
    · have hk : x.2 ∈ (tree45.toGlue star45_card Cw o).kidSet x.1 := by
        obtain ⟨hn, hm⟩ := mem_treeE.1 hx
        rw [kidSet_tree45, if_pos hn]; exact hm
      simp only [StarTree.gOf, hx, hk, ↓reduceIte, GlueTree.pairOf, hgE x hx]
      rfl
    · have hk : ¬ x.2 ∈ (tree45.toGlue star45_card Cw o).kidSet x.1 := by
        intro hk
        apply hx
        rw [kidSet_tree45] at hk
        by_cases hn : x.1 = root45
        · rw [if_pos hn] at hk; exact mem_treeE.2 ⟨hn, hk⟩
        · rw [if_neg hn] at hk; simp at hk
      simp only [StarTree.gOf, hx, hk, ↓reduceIte]
  have hprodE : ∏ x ∈ treeE, (cyTetWeight r Ct (starTet star45_card x) : ℂ) =
      (cyTetWeight r Ct {1, 2, 4, 5} : ℂ) * (cyTetWeight r Ct {1, 3, 4, 5} : ℂ) *
        (cyTetWeight r Ct {2, 3, 4, 5} : ℂ) := by
    unfold treeE
    rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton, starTet_root45_2,
      starTet_root45_3, starTet_root45_4]
    ring
  rw [hcolE, hg, hprodE]
  by_cases hW : cyTetWeight r Ct {1, 2, 4, 5} ≠ 0 ∧ cyTetWeight r Ct {1, 3, 4, 5} ≠ 0 ∧
      cyTetWeight r Ct {2, 3, 4, 5} ≠ 0
  · have h6 : sixW r Ct := by
      intro F hF
      simp only [sixTets, Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hcot.1
      · exact hcot.2.1
      · exact hcot.2.2
      · exact hW.1
      · exact hW.2.1
      · exact hW.2.2
    have hv : ∀ n ∈ (Finset.univ : Finset (Fin #star45)), tree45.vVal star45_card Cw o (-(Real.pi / r))
        (tree45.gOf star45_card Cw o Ct) n =
        (if starNode star45 n = {0, 1, 3, 4, 5} then phase45 (-(Real.pi / r)) Cw else 1) *
          cyVertexAt r Ct (starNode star45 n) (o (starNode star45 n)) :=
      fun n _ => vVal_node45 hr hout Cw Ct o hag hCw hCt hcol h6 n
    have hI : ∏ n : Fin #star45, (if starNode star45 n = {0, 1, 3, 4, 5} then phase45 (-(Real.pi / r)) Cw else 1) =
        phase45 (-(Real.pi / r)) Cw := by
      refine (prod_starNode (fun s => if s = {0, 1, 3, 4, 5} then phase45 (-(Real.pi / r)) Cw else 1)).trans ?_
      rw [Finset.prod_ite_eq']
      exact if_pos (by decide)
    have hV : ∏ n : Fin #star45, cyVertexAt r Ct (starNode star45 n) (o (starNode star45 n)) =
        cyVertexAt r Ct {1, 2, 3, 4, 5} (o {1, 2, 3, 4, 5}) * cyVertexAt r Ct {0, 2, 3, 4, 5} (o {0, 2, 3, 4, 5}) *
          cyVertexAt r Ct {0, 1, 3, 4, 5} (o {0, 1, 3, 4, 5}) * cyVertexAt r Ct {0, 1, 2, 4, 5} (o {0, 1, 2, 4, 5}) := by
      refine (prod_starNode (fun s => cyVertexAt r Ct s (o s))).trans ?_
      unfold star45
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      ring
    rw [Finset.prod_congr rfl hv, Finset.prod_mul_distrib, hI, hV]
    unfold treeTerm
    ring
  · have hz : (cyTetWeight r Ct {1, 2, 4, 5} : ℂ) * (cyTetWeight r Ct {1, 3, 4, 5} : ℂ) *
        (cyTetWeight r Ct {2, 3, 4, 5} : ℂ) = 0 := by
      by_contra hne
      apply hW
      refine ⟨fun h => hne ?_, fun h => hne ?_, fun h => hne ?_⟩ <;> (rw [h]; simp)
    rw [hz, zero_mul]
    unfold treeTerm
    rw [hz, zero_mul, mul_zero]

/-- A colouring with all three tree weights nonzero and the cotree weights nonzero is admissible at every node. -/
lemma hT_of_weights (hr : 2 ≤ r) {c : Finset (Fin 6) → ℕ} (hout : star45OutAdm r c) (Ct : Finset (Fin 6) → ℕ)
    (o : Finset (Fin 6) → ℤ) (hcol : ∀ F, ¬ ({4, 5} : Finset (Fin 6)) ⊆ F → Ct F = c F)
    (hcot : cyTetWeight r Ct {0, 1, 4, 5} ≠ 0 ∧ cyTetWeight r Ct {0, 2, 4, 5} ≠ 0 ∧
      cyTetWeight r Ct {0, 3, 4, 5} ≠ 0)
    (hne : treeTerm r o Ct ≠ 0) (n : Fin #star45) :
    Net15jAdmissible ((tree45.toGlue star45_card Ct o).J n) ((tree45.toGlue star45_card Ct o).I n) := by
  unfold treeTerm at hne
  have hW := left_ne_zero_of_mul hne
  obtain ⟨hW12, hW3⟩ := mul_ne_zero_iff.1 hW
  obtain ⟨hW1, hW2⟩ := mul_ne_zero_iff.1 hW12
  have h6 : sixW r Ct := by
    intro F hF
    simp only [sixTets, Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcot.1
    · exact hcot.2.1
    · exact hcot.2.2
    · exact_mod_cast hW1
    · exact_mod_cast hW2
    · exact_mod_cast hW3
  exact net15jAdmissible_of_qAdm (nodeQAdm hout hcol h6 n)

end heart


/-! ### The core identity -/

section core

variable {r : ℕ}

/-- The hypotheses on the colours of the local sum of the star of `45`. -/
structure S45 (r : ℕ) (c : Finset (Fin 6) → ℕ) (a b d e t₁ t₂ t₃ : ℕ) : Prop where
  hr3 : 3 ≤ r
  hc : ∀ F, c F ≤ r - 2
  hout : star45OutAdm r c
  ha : a ≤ r - 2
  hb : b ≤ r - 2
  hd : d ≤ r - 2
  he : e ≤ r - 2
  ht₁ : t₁ ≤ r - 2
  ht₂ : t₂ ≤ r - 2
  ht₃ : t₃ ≤ r - 2

lemma S45.le {c : Finset (Fin 6) → ℕ} {a b d e t₁ t₂ t₃ : ℕ} (h : S45 r c a b d e t₁ t₂ t₃) {t₄ t₅ t₆ : ℕ}
    (h4 : t₄ ≤ r - 2) (h5 : t₅ ≤ r - 2) (h6 : t₆ ≤ r - 2) :
    ∀ F, star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆ F ≤ r - 2 :=
  star24Col_le h.hc h.ha h.hb h.hd h.he h.ht₁ h.ht₂ h.ht₃ h4 h5 h6

/-- The three cotree tetrahedra have nonzero weight. -/
def CotW (r : ℕ) (C : Finset (Fin 6) → ℕ) : Prop :=
  cyTetWeight r C {0, 1, 4, 5} ≠ 0 ∧ cyTetWeight r C {0, 2, 4, 5} ≠ 0 ∧ cyTetWeight r C {0, 3, 4, 5} ≠ 0

lemma CotW_star24Col {c : Finset (Fin 6) → ℕ} {a b d e t₁ t₂ t₃ : ℕ} (hc : CotW r (star24Col c a b d e t₁ t₂ t₃ 0 0 0))
    (t₄ t₅ t₆ : ℕ) : CotW r (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨?_, ?_, ?_⟩
  · rw [star24Col_cot c a b d e t₁ t₂ t₃ t₄ t₅ t₆ 0 0 0 (Or.inl rfl)]; exact h1
  · rw [star24Col_cot c a b d e t₁ t₂ t₃ t₄ t₅ t₆ 0 0 0 (Or.inr (Or.inl rfl))]; exact h2
  · rw [star24Col_cot c a b d e t₁ t₂ t₃ t₄ t₅ t₆ 0 0 0 (Or.inr (Or.inr rfl))]; exact h3

lemma phase45_ne_zero (θ : ℝ) (C : Finset (Fin 6) → ℕ) : phase45 θ C ≠ 0 := by
  unfold phase45
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (Units.ne_zero _))

lemma cyStarW_45_eq (o : Finset (Fin 6) → ℤ) (col : Finset (Fin 6) → ℕ) :
    cyStarW r {4, 5} {4, 5}ᶜ o col =
      ((tlDelta r (col {0, 4, 5}) : ℂ) * (tlDelta r (col {1, 4, 5}) : ℂ) * (tlDelta r (col {2, 4, 5}) : ℂ) *
        (tlDelta r (col {3, 4, 5}) : ℂ)) *
      ((cyTetWeight r col {0, 1, 4, 5} : ℂ) * (cyTetWeight r col {0, 2, 4, 5} : ℂ) *
        (cyTetWeight r col {0, 3, 4, 5} : ℂ)) * treeTerm r o col := by
  rw [cyStarW_45]; rfl

/-- **The glued word as a sum over the colours of the glued tetrahedra**, when some colouring of them is admissible at
every node. -/
lemma closedVal_glue_pos {c : Finset (Fin 6) → ℕ} {a b d e t₁ t₂ t₃ : ℕ} (h : S45 r c a b d e t₁ t₂ t₃)
    (hcot : CotW r (star24Col c a b d e t₁ t₂ t₃ 0 0 0)) {w₄ w₅ w₆ : ℕ} (hw4 : w₄ ≤ r - 2) (hw5 : w₅ ≤ r - 2)
    (hw6 : w₆ ≤ r - 2)
    (hT : ∀ n, Net15jAdmissible ((tree45.toGlue star45_card (star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆) (o33 (-1))).J n)
      ((tree45.toGlue star45_card (star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆) (o33 (-1))).I n)) :
    closedVal ((tree45.toGlue star45_card (star24Col c a b d e t₁ t₂ t₃ 0 0 0) (o33 (-1))).glueWord
        (-(Real.pi / r)) 2 root45) =
      phase45 (-(Real.pi / r)) (star24Col c a b d e t₁ t₂ t₃ 0 0 0) *
        ∑ t₆ ∈ range (r - 1), ∑ t₅ ∈ range (r - 1), ∑ t₄ ∈ range (r - 1),
          treeTerm r (o33 (-1)) (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) := by
  have hr : 2 ≤ r := by have := h.hr3; omega
  have hCw := h.le hw4 hw5 hw6
  have hag0 : ∀ F, F ≠ {1, 2, 4, 5} → F ≠ {1, 3, 4, 5} → F ≠ {2, 3, 4, 5} →
      star24Col c a b d e t₁ t₂ t₃ 0 0 0 F = star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆ F :=
    fun F h1 h2 h3 => star24Col_congr_tree c a b d e t₁ t₂ t₃ 0 0 0 w₄ w₅ w₆ ⟨h1, h2, h3⟩
  set Cw := star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆ with hCwd
  rw [glueWord_tree45_indep Cw (star24Col c a b d e t₁ t₂ t₃ 0 0 0) hag0 (o33 (-1)) (-(Real.pi / r))]
  have h2 : (tree45.toGlue star45_card Cw (o33 (-1))).glueWord (-(Real.pi / r)) 2 root45 =
      ((tree45.toGlue star45_card Cw (o33 (-1))).kind root45).word
        ((tree45.toGlue star45_card Cw (o33 (-1))).J root45) (-(Real.pi / r))
        (fun m => if m ∈ (tree45.toGlue star45_card Cw (o33 (-1))).kidSet root45 then
          (tree45.toGlue star45_card Cw (o33 (-1))).glueD (-(Real.pi / r)) 2 root45 m
          else (tree45.toGlue star45_card Cw (o33 (-1))).nodeDumb (-(Real.pi / r)) root45 m) := by
    unfold GlueTree.glueWord
    rw [glueD_ite]
  rw [h2]
  have hJ : ∀ n s, (tree45.toGlue star45_card Cw (o33 (-1))).J n s ≤ r - 2 := fun n s => by
    show revJ (vertJ Cw (starNode star45 n) (star45_card _ (starNode_mem _ n))) s ≤ r - 2
    rw [revJ_vertJ_apply]; exact hCw _
  have hI : ∀ n m, (tree45.toGlue star45_card Cw (o33 (-1))).I n m ≤ r - 2 := fun n m => by
    show revI (vertI Cw (starNode star45 n) (star45_card _ (starNode_mem _ n))) m ≤ r - 2
    rw [revI_vertI_apply]; exact hCw _
  have hd : ∀ n : Fin #star45, tree45.depth (starNode star45 n) < 2 := fun n => by
    by_cases hn : starNode star45 n = {1, 2, 3, 4, 5}
    · rw [root45_unique hn, depth_root45]; norm_num
    · rw [depth_child hn]; norm_num
  rw [tree45.toGlue_closedVal_eq_rangeSum star45_card Cw (o33 (-1)) hpm45 hT h.hr3 hJ hI root45 starNode_root45 2 hd,
    subE_tree45 Cw (o33 (-1))]
  refine (sum_asgn_treeE (r - 1) _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t₆ ht₆ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t₅ ht₅ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t₄ ht₄ => ?_
  rw [Finset.mem_range] at ht₄ ht₅ ht₆
  have hCt := h.le (by omega : t₄ ≤ r - 2) (by omega : t₅ ≤ r - 2) (by omega : t₆ ≤ r - 2)
  rw [phase45_congr (-(Real.pi / r)) (tree45_agree_tri Cw (star24Col c a b d e t₁ t₂ t₃ 0 0 0) hag0)]
  exact term_eq hr h.hout Cw (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) (o33 (-1)) (gE t₄ t₅ t₆)
    (fun F h1 h2 h3 => star24Col_congr_tree c a b d e t₁ t₂ t₃ t₄ t₅ t₆ w₄ w₅ w₆ ⟨h1, h2, h3⟩) hCw hCt
    (fun F hF => star24Col_of_not_subset c a b d e t₁ t₂ t₃ t₄ t₅ t₆ hF) (CotW_star24Col hcot t₄ t₅ t₆)
    (by rw [hCwd, colE_treeE_star24Col, gE_2, gE_3, gE_4]) (gE_starTet c a b d e t₁ t₂ t₃ t₄ t₅ t₆)

/-- The glued tree of the star of `45` at a colouring. -/
noncomputable abbrev glue45 (col : Finset (Fin 6) → ℕ) : GlueTree #star45 := tree45.toGlue star45_card col (o33 (-1))

/-- **A colouring of the glued tetrahedra admissible at every node**, from the channels of the three tetrahedra of the
root: the faces of each fuse in pairs into the colour given. -/
lemma hT_of_chan {c : Finset (Fin 6) → ℕ} {a b d e t₁ t₂ t₃ : ℕ} (h : S45 r c a b d e t₁ t₂ t₃)
    (hcot : CotW r (star24Col c a b d e t₁ t₂ t₃ 0 0 0)) {w₄ w₅ w₆ : ℕ}
    (h4 : TetTri (star24Col c a b d e t₁ t₂ t₃ 0 0 0) (starNode star45 root45)
      (star45_card _ (starNode_mem _ root45)) 2 w₄)
    (h5 : TetTri (star24Col c a b d e t₁ t₂ t₃ 0 0 0) (starNode star45 root45)
      (star45_card _ (starNode_mem _ root45)) 3 w₅)
    (h6 : TetTri (star24Col c a b d e t₁ t₂ t₃ 0 0 0) (starNode star45 root45)
      (star45_card _ (starNode_mem _ root45)) 4 w₆) (n : Fin #star45) :
    Net15jAdmissible ((glue45 (star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆)).J n)
      ((glue45 (star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆)).I n) := by
  have hcol : ∀ F, ¬ ({4, 5} : Finset (Fin 6)) ⊆ F → star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆ F = c F :=
    fun F hF => star24Col_of_not_subset c a b d e t₁ t₂ t₃ w₄ w₅ w₆ hF
  have hfaces : ∀ F : Finset (Fin 6), #F = 3 →
      star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆ F = star24Col c a b d e t₁ t₂ t₃ 0 0 0 F := fun F hF =>
    star24Col_congr_tree c a b d e t₁ t₂ t₃ w₄ w₅ w₆ 0 0 0
      ⟨fun e' => by rw [e'] at hF; exact absurd hF (by decide), fun e' => by rw [e'] at hF; exact absurd hF (by decide),
        fun e' => by rw [e'] at hF; exact absurd hF (by decide)⟩
  have hcotw := CotW_star24Col hcot w₄ w₅ w₆
  refine net15jAdmissible_of_slots (J := revJ (vertJ (star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆) (starNode star45 n)
      (star45_card _ (starNode_mem _ n)))) (I := revI (vertI (star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆) (starNode star45 n)
      (star45_card _ (starNode_mem _ n)))) (fun m => ?_)
  by_cases ht : treeTet (slotTet (starNode star45 n) (star45_card _ (starNode_mem _ n)) m)
  · rw [slotTriad_iff, revI_vertI_apply]
    rcases ht with e' | e' | e'
    · rw [e', star24Col_1245]
      exact (tetTri_congr_tet _ _ (e'.trans slotTet_root45_2.symm) w₄).2
        ((tetTri_congr_col hfaces _ 2 w₄).2 h4)
    · rw [e', star24Col_1345]
      exact (tetTri_congr_tet _ _ (e'.trans slotTet_root45_3.symm) w₅).2
        ((tetTri_congr_col hfaces _ 3 w₅).2 h5)
    · rw [e', star24Col_2345]
      exact (tetTri_congr_tet _ _ (e'.trans slotTet_root45_4.symm) w₆).2
        ((tetTri_congr_col hfaces _ 4 w₆).2 h6)
  · have := slotTriad_nontree h.hout hcol hcotw n m ht
    exact ⟨isTriad_of_qAdm this.1, isTriad_of_qAdm this.2⟩

/-- A colouring admissible at every node has a channel at each tetrahedron of the root. -/
lemma tetChan_of_hT {c : Finset (Fin 6) → ℕ} {a b d e t₁ t₂ t₃ : ℕ} {w₄ w₅ w₆ : ℕ} (h4 : w₄ ≤ r - 2) (h5 : w₅ ≤ r - 2)
    (h6 : w₆ ≤ r - 2)
    (hT : ∀ n, Net15jAdmissible ((glue45 (star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆)).J n)
      ((glue45 (star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆)).I n)) :
    TetChan r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) 2 ∧ TetChan r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) 3 ∧
      TetChan r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) 4 := by
  have hfaces : ∀ F : Finset (Fin 6), #F = 3 →
      star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆ F = star24Col c a b d e t₁ t₂ t₃ 0 0 0 F := fun F hF =>
    star24Col_congr_tree c a b d e t₁ t₂ t₃ w₄ w₅ w₆ 0 0 0
      ⟨fun e' => by rw [e'] at hF; exact absurd hF (by decide), fun e' => by rw [e'] at hF; exact absurd hF (by decide),
        fun e' => by rw [e'] at hF; exact absurd hF (by decide)⟩
  have key : ∀ (s : Fin 5) (w : ℕ), w ≤ r - 2 →
      star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆
        (slotTet (starNode star45 root45) (star45_card _ (starNode_mem _ root45)) s) = w →
      TetChan r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) s := by
    intro s w hw hI
    refine ⟨w, hw, ?_⟩
    have h1 := slot_triads _ _ (hT root45) s
    have h1' : IsTriad (slotLow (revJ (vertJ (star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆) (starNode star45 root45)
          (star45_card _ (starNode_mem _ root45)))) s).1
        (slotLow (revJ (vertJ (star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆) (starNode star45 root45)
          (star45_card _ (starNode_mem _ root45)))) s).2 w ∧
        IsTriad (slotUp (revJ (vertJ (star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆) (starNode star45 root45)
          (star45_card _ (starNode_mem _ root45)))) s).1
        (slotUp (revJ (vertJ (star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆) (starNode star45 root45)
          (star45_card _ (starNode_mem _ root45)))) s).2 w := by
      rw [← hI]; exact h1
    exact (tetTri_congr_col hfaces _ s w).1
      ((slotTriad_iff (star45_card _ (starNode_mem _ root45)) (star24Col c a b d e t₁ t₂ t₃ w₄ w₅ w₆) s w).1 h1')
  refine ⟨key 2 w₄ h4 ?_, key 3 w₅ h5 ?_, key 4 w₆ h6 ?_⟩
  · rw [slotTet_root45_2, star24Col_1245]
  · rw [slotTet_root45_3, star24Col_1345]
  · rw [slotTet_root45_4, star24Col_2345]

/-- **The slots of the glued tree at the root that carry no glued network, and the networks glued into the root,
have triads at the level**, so that the glued word is a word of the weak kind. -/
lemma weakT_tree45 {c : Finset (Fin 6) → ℕ} {a b d e t₁ t₂ t₃ : ℕ} (h : S45 r c a b d e t₁ t₂ t₃)
    (hcot : CotW r (star24Col c a b d e t₁ t₂ t₃ 0 0 0)) :
    (glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).WeakT r root45 := by
  have hCt := h.le (Nat.zero_le (r - 2)) (Nat.zero_le (r - 2)) (Nat.zero_le (r - 2))
  have hcol : ∀ F, ¬ ({4, 5} : Finset (Fin 6)) ⊆ F → star24Col c a b d e t₁ t₂ t₃ 0 0 0 F = c F :=
    fun F hF => star24Col_of_not_subset c a b d e t₁ t₂ t₃ 0 0 0 hF
  refine ⟨fun m hm => ?_, fun m c' m' xl xu hk m'' hm'' => ?_⟩
  · rw [kid_eq_none_iff] at hm
    have hm2 : (m : ℕ) < 2 := by
      fin_cases m
      · decide
      · decide
      all_goals exact absurd ⟨rfl, by decide⟩ hm
    refine ⟨GlueTree.slotTri_of_qAdm (slotQAdm_lt2 h.hout hcol root45 m hm2), ?_⟩
    show revI (vertI (star24Col c a b d e t₁ t₂ t₃ 0 0 0) (starNode star45 root45)
      (star45_card _ (starNode_mem _ root45))) m ≤ r - 2
    rw [revI_vertI_apply]; exact hCt _
  · have hsome : ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).kid root45 m).isSome := by rw [hk]; rfl
    rw [kid_isSome_iff] at hsome
    obtain ⟨-, hm234⟩ := hsome
    obtain ⟨hkid, htet⟩ := tree45.toGlue_kid star45_card (star24Col c a b d e t₁ t₂ t₃ 0 0 0) (o33 (-1)) hk
    have hcr : c' ≠ root45 := fun e' => hkid.1 (by rw [e']; exact starNode_root45)
    have hm2 : 2 ≤ (m : ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm234
      rcases hm234 with rfl | rfl | rfl <;> decide
    have htree : treeTet (slotTet (starNode star45 c') (star45_card _ (starNode_mem _ c')) m') := by
      rw [htet]; exact (treeTet_slot root45 m).2 (Or.inl ⟨rfl, hm2⟩)
    have hm4 : (m' : ℕ) = 4 := by
      rcases (treeTet_slot c' m').1 htree with h' | h'
      · exact absurd h'.1 hcr
      · rw [h'.2]; rfl
    have hne : ¬ treeTet (slotTet (starNode star45 c') (star45_card _ (starNode_mem _ c')) m'') := by
      intro ht
      rcases (treeTet_slot c' m'').1 ht with h' | h'
      · exact hcr h'.1
      · apply hm''
        apply Fin.ext
        rw [hm4, h'.2]
        rfl
    have hq := slotTriad_nontree h.hout hcol hcot c' m'' hne
    refine ⟨(kid_eq_none_iff _ _ _ _).2 (fun h' => hcr h'.1), GlueTree.slotTri_of_qAdm hq, ?_⟩
    show revI (vertI (star24Col c a b d e t₁ t₂ t₃ 0 0 0) (starNode star45 c')
      (star45_card _ (starNode_mem _ c'))) m'' ≤ r - 2
    rw [revI_vertI_apply]; exact hCt _

/-- **When some tetrahedron of the root has no channel, the glued word is `0`**: the end and the start legs of its
slot fuse into no common colour within the level. -/
lemma closedVal_glue_zero {c : Finset (Fin 6) → ℕ} {a b d e t₁ t₂ t₃ : ℕ} (h : S45 r c a b d e t₁ t₂ t₃)
    (hcot : CotW r (star24Col c a b d e t₁ t₂ t₃ 0 0 0))
    (hall : ¬ (TetChan r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) 2 ∧ TetChan r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) 3 ∧
      TetChan r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) 4)) :
    closedVal ((tree45.toGlue star45_card (star24Col c a b d e t₁ t₂ t₃ 0 0 0) (o33 (-1))).glueWord
        (-(Real.pi / r)) 2 root45) = 0 := by
  have hr : 2 ≤ r := by have := h.hr3; omega
  obtain ⟨s, hs, hnc⟩ : ∃ s : Fin 5, s ∈ ({2, 3, 4} : Finset (Fin 5)) ∧
      ¬ TetChan r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) s := by
    by_contra hcon
    push_neg at hcon
    exact hall ⟨hcon 2 (by decide), hcon 3 (by decide), hcon 4 (by decide)⟩
  have hsome : ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).kid root45 s).isSome := by
    rw [kid_isSome_iff]; exact ⟨rfl, hs⟩
  obtain ⟨⟨c', m', xl, xu⟩, hk⟩ := Option.isSome_iff_exists.1 hsome
  have hfit := tree45.toGlue_fits star45_card (star24Col c a b d e t₁ t₂ t₃ 0 0 0) (o33 (-1))
  have hW := weakT_tree45 h hcot
  have hCt := h.le (Nat.zero_le (r - 2)) (Nat.zero_le (r - 2)) (Nat.zero_le (r - 2))
  have hθ₀ : IsRootAngle r (-(Real.pi / r)) := Or.inr rfl
  have hJ : ∀ n s, (glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).J n s ≤ r - 2 := fun n s => by
    show revJ (vertJ (star24Col c a b d e t₁ t₂ t₃ 0 0 0) (starNode star45 n)
      (star45_card _ (starNode_mem _ n))) s ≤ r - 2
    rw [revJ_vertJ_apply]; exact hCt _
  have hno : ∀ i ∈ chanR r ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).src root45 s).1
        ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).src root45 s).2,
      ∀ j ∈ chanR r ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).tgt root45 s).1
        ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).tgt root45 s).2,
      ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).src root45 s).1 +
          ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).src root45 s).2 - 2 * i ≠
        ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).tgt root45 s).1 +
          ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).tgt root45 s).2 - 2 * j := by
    intro i hi j hj heq
    apply hnc
    simp only [chanR, Finset.mem_filter, Finset.mem_range] at hi hj
    obtain ⟨w, hw⟩ : ∃ w, w = ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).src root45 s).1 +
      ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).src root45 s).2 - 2 * i := ⟨_, rfl⟩
    refine ⟨w, by omega, ?_⟩
    have htri : IsTriad ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).src root45 s).1
          ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).src root45 s).2 w ∧
        IsTriad ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).tgt root45 s).1
          ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).tgt root45 s).2 w := by
      unfold IsTriad; omega
    exact (slotTriad_iff (star45_card _ (starNode_mem _ root45)) (star24Col c a b d e t₁ t₂ t₃ 0 0 0) s w).1
      ((GlueTree.srcTgtTriad_iff root45 s w).1 htri)
  have key : closedVal (((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).kind root45).word
      ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).J root45) (-(Real.pi / r))
      (Function.update ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).glueD (-(Real.pi / r)) 2 root45) s
        ((glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).glueD (-(Real.pi / r)) 2 root45 s))) = 0 :=
    (glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).closedVal_glueSlot_zero hfit hW hθ₀ h.hr3 hJ hk
      (D := fun θ m'' => (glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).glueD θ 2 root45 m'')
      (fun θ m'' _ => (glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).isTLWord_glueD_two hfit hW θ m'')
      (fun m'' _ w => (glue45 (star24Col c a b d e t₁ t₂ t₃ 0 0 0)).entryCont_glueD_two hfit hW hθ₀ hr hJ m'' w) hno
  rw [Function.update_eq_self] at key
  exact key

lemma treeTerm_zero {c : Finset (Fin 6) → ℕ} {a b d e t₁ t₂ t₃ : ℕ} (h : S45 r c a b d e t₁ t₂ t₃)
    (hcot : CotW r (star24Col c a b d e t₁ t₂ t₃ 0 0 0))
    (hall : ¬ (TetChan r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) 2 ∧ TetChan r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) 3 ∧
      TetChan r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) 4))
    {t₄ t₅ t₆ : ℕ} (h4 : t₄ ≤ r - 2) (h5 : t₅ ≤ r - 2) (h6 : t₆ ≤ r - 2) :
    treeTerm r (o33 (-1)) (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) = 0 := by
  by_contra hne
  have hr : 2 ≤ r := by have := h.hr3; omega
  exact hall (tetChan_of_hT h4 h5 h6 (hT_of_weights hr h.hout _ (o33 (-1))
    (fun F hF => star24Col_of_not_subset c a b d e t₁ t₂ t₃ t₄ t₅ t₆ hF) (CotW_star24Col hcot t₄ t₅ t₆) hne))

lemma cancel_phase {P S Q : ℂ} (hP : P ≠ 0) (Y : ℂ) (hY : Y = Q) : Y * S = Q * P⁻¹ * (P * S) := by
  subst hY; field_simp

/-- **Core of the identity.** For fixed colours of the four inner triangles and the three cotree tetrahedra, the sum
over the colours of the three glued tetrahedra of the weight of the star is the weight of the cotree times the inverse
phase times the closed value of the glued word. -/
lemma star45_core (hr3 : 3 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2) (hout : star45OutAdm r c)
    (a b d e t₁ t₂ t₃ : ℕ) (ha : a ≤ r - 2) (hb : b ≤ r - 2) (hd : d ≤ r - 2) (he : e ≤ r - 2) (ht₁ : t₁ ≤ r - 2)
    (ht₂ : t₂ ≤ r - 2) (ht₃ : t₃ ≤ r - 2) :
    ∑ t₆ ∈ range (r - 1), ∑ t₅ ∈ range (r - 1), ∑ t₄ ∈ range (r - 1),
      cyStarW r {4, 5} {4, 5}ᶜ (o33 (-1)) (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) =
    (tlDelta r a : ℂ) * (tlDelta r b : ℂ) * (tlDelta r d : ℂ) * (tlDelta r e : ℂ) *
          (cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 1, 4, 5} : ℂ) *
          (cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 2, 4, 5} : ℂ) *
          (cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 3, 4, 5} : ℂ) *
          (phase45 (-(Real.pi / r)) (star24Col c a b d e t₁ t₂ t₃ 0 0 0))⁻¹ *
          closedVal (BWord.eval (aHalf (-(Real.pi / r))) (star24Col c a b d e t₁ t₂ t₃ 0 0 0)
            ((tree45.toGlue star45_card (star24Col c a b d e t₁ t₂ t₃ 0 0 0) (o33 (-1))).glueBand
              (StarTree.faceLabs star45_card) (StarTree.tetLabs star45_card) 2 root45)) := by
  have h : S45 r c a b d e t₁ t₂ t₃ := ⟨hr3, hc, hout, ha, hb, hd, he, ht₁, ht₂, ht₃⟩
  rw [tree45.eval_glueBand_toGlue star45_card (star24Col c a b d e t₁ t₂ t₃ 0 0 0) (o33 (-1))]
  have hL : ∀ t₄ t₅ t₆ : ℕ, cyStarW r {4, 5} {4, 5}ᶜ (o33 (-1)) (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) =
      ((tlDelta r a : ℂ) * (tlDelta r b : ℂ) * (tlDelta r d : ℂ) * (tlDelta r e : ℂ)) *
        ((cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 1, 4, 5} : ℂ) *
          (cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 2, 4, 5} : ℂ) *
          (cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 3, 4, 5} : ℂ)) *
        treeTerm r (o33 (-1)) (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) := by
    intro t₄ t₅ t₆
    rw [cyStarW_45_eq, star24Col_045, star24Col_145, star24Col_245, star24Col_345,
      star24Col_cot c a b d e t₁ t₂ t₃ t₄ t₅ t₆ 0 0 0 (Or.inl rfl),
      star24Col_cot c a b d e t₁ t₂ t₃ t₄ t₅ t₆ 0 0 0 (Or.inr (Or.inl rfl)),
      star24Col_cot c a b d e t₁ t₂ t₃ t₄ t₅ t₆ 0 0 0 (Or.inr (Or.inr rfl))]
  have hLHS : ∑ t₆ ∈ range (r - 1), ∑ t₅ ∈ range (r - 1), ∑ t₄ ∈ range (r - 1),
      cyStarW r {4, 5} {4, 5}ᶜ (o33 (-1)) (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) =
      (((tlDelta r a : ℂ) * (tlDelta r b : ℂ) * (tlDelta r d : ℂ) * (tlDelta r e : ℂ)) *
        ((cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 1, 4, 5} : ℂ) *
          (cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 2, 4, 5} : ℂ) *
          (cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 3, 4, 5} : ℂ))) *
        ∑ t₆ ∈ range (r - 1), ∑ t₅ ∈ range (r - 1), ∑ t₄ ∈ range (r - 1),
          treeTerm r (o33 (-1)) (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) := by
    simp only [hL]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₆ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₅ _ => ?_
    rw [Finset.mul_sum]
  rw [hLHS]
  by_cases hcot : CotW r (star24Col c a b d e t₁ t₂ t₃ 0 0 0)
  · by_cases hall : TetChan r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) 2 ∧ TetChan r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) 3 ∧
        TetChan r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) 4
    · obtain ⟨⟨w₄, hw4, h4⟩, ⟨w₅, hw5, h5⟩, ⟨w₆, hw6, h6⟩⟩ := hall
      rw [closedVal_glue_pos h hcot hw4 hw5 hw6 (hT_of_chan h hcot h4 h5 h6)]
      exact cancel_phase (phase45_ne_zero _ _) _ (by ring)
    · rw [closedVal_glue_zero h hcot hall, mul_zero]
      have hS : ∑ t₆ ∈ range (r - 1), ∑ t₅ ∈ range (r - 1), ∑ t₄ ∈ range (r - 1),
          treeTerm r (o33 (-1)) (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) = 0 :=
        Finset.sum_eq_zero fun t₆ ht₆ => Finset.sum_eq_zero fun t₅ ht₅ => Finset.sum_eq_zero fun t₄ ht₄ =>
          treeTerm_zero h hcot hall (by have := Finset.mem_range.1 ht₄; omega)
            (by have := Finset.mem_range.1 ht₅; omega) (by have := Finset.mem_range.1 ht₆; omega)
      rw [hS, mul_zero]
  · have hz : cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 1, 4, 5} = 0 ∨
        cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 2, 4, 5} = 0 ∨
        cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 3, 4, 5} = 0 := by
      by_contra hall
      push_neg at hall
      exact hcot ⟨hall.1, hall.2.1, hall.2.2⟩
    rcases hz with hz | hz | hz <;> simp [hz]

end core


/-- **The after side of case 0123 as a glued band word** (statement; proof pending): the local sum of the star of `45`
is the sum over the colours `a, b, d, e` of the inner triangles `045, 145, 245, 345` and `t₁, t₂, t₃` of the cotree
tetrahedra `0145, 0245, 0345` of their loop values and weights, the inverse phase of the crossed slot, and the closed
value of the glued band word of `tree45` at `θ₀ = -π/r`. The tree tetrahedra `1245, 1345, 2345` are summed inside the
glued word; their entries in the colouring are not read. The outer triads are admissible (`star45OutAdm`); where
they are not, every Crane–Yetter vertex of the star vanishes while the glued word need not (its arms use truncated
subtraction), so that case is handled apart. -/
theorem star24Sum_after_eq_glueBand {r : ℕ} (hr3 : 3 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hout : star45OutAdm r c) :
    star33Sum r {4, 5} (-1) c =
      ∑ t₃ ∈ range (r - 1), ∑ t₂ ∈ range (r - 1), ∑ t₁ ∈ range (r - 1),
      ∑ e ∈ range (r - 1), ∑ d ∈ range (r - 1), ∑ b ∈ range (r - 1), ∑ a ∈ range (r - 1),
        (tlDelta r a : ℂ) * (tlDelta r b : ℂ) * (tlDelta r d : ℂ) * (tlDelta r e : ℂ) *
          (cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 1, 4, 5} : ℂ) *
          (cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 2, 4, 5} : ℂ) *
          (cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 3, 4, 5} : ℂ) *
          (phase45 (-(Real.pi / r)) (star24Col c a b d e t₁ t₂ t₃ 0 0 0))⁻¹ *
          closedVal (BWord.eval (aHalf (-(Real.pi / r))) (star24Col c a b d e t₁ t₂ t₃ 0 0 0)
            ((tree45.toGlue star45_card (star24Col c a b d e t₁ t₂ t₃ 0 0 0) (o33 (-1))).glueBand
              (StarTree.faceLabs star45_card) (StarTree.tetLabs star45_card) 2 root45)) := by
  rw [star24Sum_after_unfold]
  refine (sum10_reorder (r - 1) (fun a b d e t₁ t₂ t₃ t₄ t₅ t₆ =>
    cyStarW r {4, 5} {4, 5}ᶜ (o33 (-1)) (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆))).trans ?_
  refine Finset.sum_congr rfl fun t₃ h₃ => Finset.sum_congr rfl fun t₂ h₂ => Finset.sum_congr rfl fun t₁ h₁ =>
    Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun b hb =>
    Finset.sum_congr rfl fun a ha => ?_
  simp only [mem_range] at h₃ h₂ h₁ he hd hb ha
  exact star45_core hr3 c hc hout a b d e t₁ t₂ t₃ (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)

end Lightlike.TV
