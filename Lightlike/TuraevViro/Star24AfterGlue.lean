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

/-- **The ten triads of every node of the star of `45`** at the level, from the outer triads and the weights of the
six tetrahedra. -/
lemma nodeQAdm {r : ℕ} {c col' : Finset (Fin 6) → ℕ} (hout : star45OutAdm r c)
    (hcol : ∀ F, ¬ ({4, 5} : Finset (Fin 6)) ⊆ F → col' F = c F) (h6 : sixW r col') (n : Fin #star45) :
    Net15jQAdm r (revJ (vertJ col' (starNode star45 n) (star45_card _ (starNode_mem _ n))))
      (revI (vertI col' (starNode star45 n) (star45_card _ (starNode_mem _ n)))) := by
  rw [net15jQAdm_iff_slots]
  intro m
  by_cases hm : (m : ℕ) < 2
  · have hsub := slotTet_lt2 n m hm
    obtain ⟨hL, hU, hI⟩ := slot_congr_col (star45_card _ (starNode_mem _ n)) (col := c) (col' := col') m
      (fun F hF => hcol F (fun h45 => hsub (h45.trans hF)))
    rw [hL, hU, hI]
    have ho := hout (starNode star45 n) (starNode_mem _ n)
    fin_cases m
    · exact ⟨ho.1, ho.2.1⟩
    · exact ⟨ho.2.2.1, ho.2.2.2⟩
    all_goals simp at hm
  · have hm2 : 2 ≤ (m : ℕ) := by omega
    have hw0 := h6 _ (slotTet_ge2 n m hm2)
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

end nodeFacts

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

/-- **Core of the identity.** For fixed colours of the four inner triangles and the three cotree tetrahedra, the sum
over the colours of the three glued tetrahedra of the weight of the star is the weight of the cotree times the inverse
phase times the closed value of the glued word. -/
lemma star45_core {r : ℕ} (hr3 : 3 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2) (hout : star45OutAdm r c)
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
  sorry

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
