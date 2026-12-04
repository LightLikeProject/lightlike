import Lightlike.TuraevViro.CraneYetterStarProd

/-!
# The glued word of an edge star as a sum over colourings of its glued tetrahedra

Every glued slot of the glued family of an edge star (`StarTree.toGlue`) sits at a tetrahedron (`StarTree.tetOf`), and
distinct glued slots sit at distinct tetrahedra (`StarTree.tetOf_injOn`), when every tetrahedron lies in at most two
4-simplices of the star. So an assignment of colours to the glued slots is a colouring of the star (`StarTree.colE`:
those colours on the glued tetrahedra, the colours of `col` elsewhere), the slot coefficients are the weights
`cyTetWeight` of the glued tetrahedra in it, and the glued word is the sum over all colours below the level of the
product of these weights times the node values (`StarTree.toGlue_closedVal_eq_rangeSum`).
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {V : Type*} [LinearOrder V] {S : Finset (Finset V)} (T : StarTree S) (hS : ∀ s ∈ S, #s = 5)
  (col : Finset V → ℕ) (o : Finset V → ℤ)

/-- The tetrahedron of a slot. -/
noncomputable def starTet (hS : ∀ s ∈ S, #s = 5) (x : Fin #S × Fin 5) : Finset V :=
  slotTet (starNode S x.1) (hS _ (starNode_mem S x.1)) x.2

/-- **The colouring of an assignment of colours to glued slots**: the assigned colours on their tetrahedra, the
colours of `col` elsewhere. -/
noncomputable def colE (col : Finset V → ℕ) (E : Finset (Fin #S × Fin 5)) (e : Fin #S × Fin 5 → ℕ) (F : Finset V) : ℕ :=
  if h : ∃ x ∈ E, starTet hS x = F then e (Classical.choose h) else col F

namespace StarTree

/-- **The weight of the tetrahedron of a slot** in a colouring with the colours of `col` on the triangles: `Δ_e` over
the theta nets of the start and the end legs of the slot with the colour `e` of the tetrahedron, admissible or not. -/
theorem cyTetWeight_slot {r : ℕ} (n : Fin #S) (m : Fin 5) (col' : Finset V → ℕ)
    (htri : ∀ F : Finset V, #F ≤ 3 → col' F = col F) :
    (cyTetWeight r col' (slotTet (starNode S n) (hS _ (starNode_mem S n)) m) : ℂ) =
      ((tlDelta r (col' (slotTet (starNode S n) (hS _ (starNode_mem S n)) m)) /
        (tlTheta r ((T.toGlue hS col o).src n m).1 ((T.toGlue hS col o).src n m).2
            (col' (slotTet (starNode S n) (hS _ (starNode_mem S n)) m)) *
          tlTheta r ((T.toGlue hS col o).tgt n m).1 ((T.toGlue hS col o).tgt n m).2
            (col' (slotTet (starNode S n) (hS _ (starNode_mem S n)) m))) : ℝ) : ℂ) := by
  have ht4 := card_slotTet (starNode S n) (hS _ (starNode_mem S n)) m
  set t := slotTet (starNode S n) (hS _ (starNode_mem S n)) m with htdef
  have hf : ∀ j : Fin 4, col' (t.erase (t.orderEmbOfFin ht4 j)) =
      col (tetFace (starNode S n) (hS _ (starNode_mem S n)) m j) := by
    intro j
    rw [tetFace_eq]
    refine htri _ ?_
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ _), ht4]
  unfold cyTetWeight
  simp only [ht4, ↓reduceDIte, hf]
  have eJ : (T.toGlue hS col o).J n = revJ (vertJ col (starNode S n) (hS _ (starNode_mem S n))) := rfl
  have th : ∀ a b : ℕ, tlTheta r (col' t) a b = tlTheta r a b (col' t) := fun a b =>
    (tlTheta_swap12 r a (col' t) b).trans (tlTheta_swap23 r a b (col' t))
  have s02 := tlTheta_swap12 r (col (tetFace (starNode S n) (hS _ (starNode_mem S n)) m 0))
    (col (tetFace (starNode S n) (hS _ (starNode_mem S n)) m 2)) (col' t)
  have s13 := tlTheta_swap12 r (col (tetFace (starNode S n) (hS _ (starNode_mem S n)) m 1))
    (col (tetFace (starNode S n) (hS _ (starNode_mem S n)) m 3)) (col' t)
  simp only [GlueTree.src, GlueTree.tgt, NodeKind.slotSrc, NodeKind.slotTgt, eJ, slotLow_vert, slotUp_vert]
  split_ifs <;> simp only [th, s02, s13] <;> push_cast <;> ring


/-- The glued slots below a node are glued. -/
lemma subE_kid : ∀ d (n : Fin #S), ∀ x ∈ (T.toGlue hS col o).subE d n, x.2 ∈ (T.toGlue hS col o).kidSet x.1 := by
  intro d
  induction d with
  | zero => intro n x hx; simp [GlueTree.subE] at hx
  | succ d ih =>
    intro n x hx
    simp only [GlueTree.subE, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hx
    rcases hx with ⟨m, hm, rfl⟩ | ⟨m, -, hx⟩
    · exact hm
    · exact ih _ x hx

variable (hpm : ∀ t : Finset V, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t ⊆ a → t ⊆ b → t ⊆ c → #t = 4 → a = b ∨ a = c ∨ b = c)
include hpm

/-- **Distinct glued slots sit at distinct tetrahedra.** -/
lemma tetOf_injOn {x y : Fin #S × Fin 5} (hx : x.2 ∈ (T.toGlue hS col o).kidSet x.1)
    (hy : y.2 ∈ (T.toGlue hS col o).kidSet y.1) (h : starTet hS x = starTet hS y) : x = y := by
  obtain ⟨n, m⟩ := x
  obtain ⟨n', m'⟩ := y
  simp only at hx hy
  have kx := T.toGlue_child hS col o hx
  have ky := T.toGlue_child hS col o hy
  set c := (T.toGlue hS col o).child n m
  set c' := (T.toGlue hS col o).child n' m'
  unfold starTet at h
  simp only at h
  by_cases hnn : n = n'
  · subst hnn
    rw [slotTet_injective (hS _ (starNode_mem S n)) h]
  · exfalso
    have ht := card_slotTet (starNode S n) (hS _ (starNode_mem S n)) m
    have hsub : ∀ {a b : Fin #S} {ma : Fin 5}, T.IsKid hS a ma b →
        slotTet (starNode S a) (hS _ (starNode_mem S a)) ma ⊆ starNode S b := by
      intro a b ma hk; rw [← hk.2.2]; exact Finset.inter_subset_left
    have hne : ∀ {a b : Fin #S} {ma : Fin 5}, T.IsKid hS a ma b → starNode S b ≠ starNode S a := by
      intro a b ma hk e
      have := hk.2.2
      rw [e, Finset.inter_self] at this
      have h5 := hS _ (starNode_mem S a)
      rw [this, card_slotTet] at h5
      omega
    have tn : slotTet (starNode S n) (hS _ (starNode_mem S n)) m ⊆ starNode S n := Finset.erase_subset _ _
    have tn' : slotTet (starNode S n) (hS _ (starNode_mem S n)) m ⊆ starNode S n' := by
      rw [h]; exact Finset.erase_subset _ _
    have tc := hsub kx
    have tc' : slotTet (starNode S n) (hS _ (starNode_mem S n)) m ⊆ starNode S c' := by rw [h]; exact hsub ky
    -- the child of `n` is `n'`, and the child of `n'` is `n`
    have h1 : starNode S c = starNode S n' := by
      rcases hpm _ _ (starNode_mem S n) _ (starNode_mem S c) _ (starNode_mem S n') tn tc tn' ht with e | e | e
      · exact absurd e.symm (hne kx)
      · exact absurd (starNode_injective S e) hnn
      · exact e
    have h2 : starNode S c' = starNode S n := by
      rcases hpm _ _ (starNode_mem S n') _ (starNode_mem S c') _ (starNode_mem S n) tn' tc' tn ht with e | e | e
      · exact absurd e.symm (hne ky)
      · exact absurd (starNode_injective S e) (Ne.symm hnn)
      · exact e
    have r1 := T.rank_lt _ (starNode_mem S c) kx.1
    have r2 := T.rank_lt _ (starNode_mem S c') ky.1
    rw [kx.2.1, h1] at r1
    rw [ky.2.1, h2] at r2
    omega

omit hpm in
/-- The colouring of an assignment keeps the colours of the triangles. -/
lemma colE_tri (E : Finset (Fin #S × Fin 5)) (e : Fin #S × Fin 5 → ℕ) {F : Finset V} (hF : #F ≤ 3) :
    colE hS col E e F = col F := by
  have hn : ¬ ∃ x ∈ E, starTet hS x = F := by
    rintro ⟨x, -, hx⟩
    have := card_slotTet (starNode S x.1) (hS _ (starNode_mem S x.1)) x.2
    unfold starTet at hx
    rw [hx] at this
    omega
  simp only [colE, hn, ↓reduceDIte]

/-- The colouring of an assignment carries the assigned colour on the tetrahedron of each glued slot. -/
lemma colE_tet {E : Finset (Fin #S × Fin 5)} (hE : ∀ x ∈ E, x.2 ∈ (T.toGlue hS col o).kidSet x.1)
    (e : Fin #S × Fin 5 → ℕ) {x : Fin #S × Fin 5} (hx : x ∈ E) : colE hS col E e (starTet hS x) = e x := by
  have h : ∃ y ∈ E, starTet hS y = starTet hS x := ⟨x, hx, rfl⟩
  simp only [colE, h, ↓reduceDIte]
  have hs := Classical.choose_spec h
  rw [T.tetOf_injOn hS col o hpm (hE _ hs.1) (hE _ hx) hs.2]

/-- **The glued word of an edge star as a sum over the colours of its glued tetrahedra below the level**, at
`θ₀ = -π/r`: the sum over the assignments of colours `< r - 1` to the glued slots of the product of the weights
`cyTetWeight` of the glued tetrahedra in the colouring of the assignment, times the product over all 4-simplices of the
closed nodes on the channel pairs of these colours. -/
theorem toGlue_closedVal_eq_rangeSum
    (hT : ∀ n, Net15jAdmissible ((T.toGlue hS col o).J n) ((T.toGlue hS col o).I n)) {r : ℕ} (hr3 : 3 ≤ r)
    (hJ : ∀ n s, (T.toGlue hS col o).J n s ≤ r - 2) (hI : ∀ n m, (T.toGlue hS col o).I n m ≤ r - 2)
    (n₀ : Fin #S) (hn₀ : starNode S n₀ = T.root) (d : ℕ) (hd : ∀ c : Fin #S, T.depth (starNode S c) < d) :
    closedVal (((T.toGlue hS col o).kind n₀).word ((T.toGlue hS col o).J n₀) (-(Real.pi / r))
        (fun m => if m ∈ (T.toGlue hS col o).kidSet n₀ then (T.toGlue hS col o).glueD (-(Real.pi / r)) d n₀ m
          else (T.toGlue hS col o).nodeDumb (-(Real.pi / r)) n₀ m)) =
      ∑ e ∈ asgn ((T.toGlue hS col o).subE d n₀) (fun _ => Finset.range (r - 1)) 0,
        (∏ x ∈ (T.toGlue hS col o).subE d n₀,
          (cyTetWeight r (colE hS col ((T.toGlue hS col o).subE d n₀) e) (starTet hS x) : ℂ)) *
        ∏ c : Fin #S, T.vVal hS col o (-(Real.pi / r))
          (fun x => if x ∈ (T.toGlue hS col o).subE d n₀ then (T.toGlue hS col o).pairOf x (e x) else (0, 0)) c := by
  have hr : 2 ≤ r := by omega
  set E := (T.toGlue hS col o).subE d n₀ with hEdef
  have hE : ∀ x ∈ E, x.2 ∈ (T.toGlue hS col o).kidSet x.1 := T.subE_kid hS col o d n₀
  rw [T.toGlue_closedVal_eq_colSum hS col o hpm hT hr3 hJ hI n₀ hn₀ d hd]
  refine (Finset.sum_congr rfl fun e he => ?_).trans (sum_asgn_widen E 0
    (fun x _ => by rw [GlueTree.colSet_eq _ hr]; exact Finset.filter_subset _ _) _ ?_)
  · congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    have hmem := asgn_on he hx
    rw [GlueTree.colSet_eq _ hr, Finset.mem_filter] at hmem
    have htri : ∀ F : Finset V, #F ≤ 3 → colE hS col E e F = col F := fun F hF => colE_tri hS col E e hF
    exact T.ecoef_star hS col o hr (hE x hx) _ htri (T.colE_tet hS col o hpm hE e hx) hmem.2.1 hmem.2.2
  · intro e he hne
    obtain ⟨x, hx, hbad⟩ : ∃ x ∈ E, e x ∉ (T.toGlue hS col o).colSet r x := by
      by_contra hall
      push Not at hall
      apply hne
      simp only [asgn, Fintype.mem_piFinset] at he ⊢
      intro y
      by_cases hy : y ∈ E
      · simp only [hy, ↓reduceIte]; exact hall y hy
      · have := he y; simp only [hy, ↓reduceIte] at this ⊢; exact this
    have hrange := asgn_on he hx
    rw [GlueTree.colSet_eq _ hr, Finset.mem_filter] at hbad
    have hnot : ¬ (qAdm r ((T.toGlue hS col o).src x.1 x.2).1 ((T.toGlue hS col o).src x.1 x.2).2 (e x) ∧
        qAdm r ((T.toGlue hS col o).tgt x.1 x.2).1 ((T.toGlue hS col o).tgt x.1 x.2).2 (e x)) :=
      fun h => hbad ⟨hrange, h⟩
    have hw : (cyTetWeight r (colE hS col E e) (starTet hS x) : ℂ) = 0 := by
      have := T.cyTetWeight_slot hS col o (r := r) x.1 x.2 (colE hS col E e) (fun F hF => colE_tri hS col E e hF)
      unfold starTet
      rw [this]
      have hc := T.colE_tet hS col o hpm hE e hx
      unfold starTet at hc
      rw [hc]
      rcases not_and_or.1 hnot with h | h
      · simp [tlTheta, h]
      · simp [tlTheta, h]
    rw [Finset.prod_eq_zero hx hw, zero_mul]

end StarTree

end Lightlike.TV
