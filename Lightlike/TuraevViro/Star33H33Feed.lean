import Lightlike.TuraevViro.Star33BeforeCY

/-!
# The 3-3 local identity around `012` from the identity of the glued sums

The local identity `h33` of the 3-3 move with core `σ = 012` on a complex on `Fin 6` (`craneYetter_move_of_locals`)
follows from the identity of the two sums of glued hosts (`star33_h33_of_glued`). The glued sums describe the local
sums for colourings within the level (`star33Sum_after`, `star33Sum_before_one`). The local sums read the outer
colouring only on the triangles and tetrahedra of the 4-simplices of the star (`star33Sum_congr34`), and an outer colour
above the level on one of them makes the vertex of that 4-simplex vanish (`cyVertexAt_eq_zero_of_big`), and then the
local sums on both sides of the move: every such face that is not a face of the star of `012` lies in a 4-simplex of the
star of `345` and is not a face of that star (`star33_relevant_both`). So the outer colouring needs no bound.
-/

open Finset Lightlike.FourD Complex4

namespace Lightlike.TV

variable {r : ℕ}

/-- Every colour of an admissible coloured 4-simplex is within the level. -/
theorem net15jQAdm_bound {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ} (h : Net15jQAdm r J I) :
    (∀ F : Finset (Fin 5), #F = 3 → J F ≤ r - 2) ∧ ∀ m, I m ≤ r - 2 := by
  obtain ⟨q3b, q0b, q1b, q3t, q0t, q1t, q2b, q2t, q4b, q4t⟩ := h
  unfold qAdm Lightlike.Pentagon.Tri at *
  refine ⟨fun F hF => ?_, fun m => ?_⟩
  · have hm : F ∈ (univ : Finset (Fin 5)).powersetCard 3 := mem_powersetCard.mpr ⟨subset_univ _, hF⟩
    rw [show (univ : Finset (Fin 5)).powersetCard 3 = {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4},
      {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}} by decide] at hm
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] <;> omega

/-- The vertex reads the colouring only on the triangles and tetrahedra of its 4-simplex. -/
theorem cyVertexAt_congr34 {col col' : Finset (Fin 6) → ℕ} {s : Finset (Fin 6)} (o : ℤ)
    (hcol : ∀ f ⊆ s, (#f = 3 ∨ #f = 4) → col f = col' f) : cyVertexAt r col s o = cyVertexAt r col' s o := by
  unfold cyVertexAt
  by_cases h : #s = 5
  · rw [dif_pos h, dif_pos h]
    dsimp only
    have hI : (fun m => col (s.erase ((s.orderEmbOfFin h) m))) =
        (fun m => col' (s.erase ((s.orderEmbOfFin h) m))) := by
      funext m
      refine hcol _ (erase_subset _ _) (Or.inr ?_)
      rw [card_erase_of_mem (orderEmbOfFin_mem s h m), h]
    have hJ : ∀ F : Finset (Fin 5), #F = 3 →
        col (F.map (s.orderEmbOfFin h).toEmbedding) = col' (F.map (s.orderEmbOfFin h).toEmbedding) := by
      intro F hF
      refine hcol _ ?_ (Or.inl (by rw [card_map, hF]))
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact orderEmbOfFin_mem s h i
    rw [hI, cyVertexLoc_congr _ hJ]
  · rw [dif_neg h, dif_neg h]

/-- **An outer colour above the level on a triangle or tetrahedron of a 4-simplex makes its vertex vanish.** -/
theorem cyVertexAt_eq_zero_of_big {col : Finset (Fin 6) → ℕ} {s F : Finset (Fin 6)} (hs : #s = 5) (o : ℤ)
    (hFs : F ⊆ s) (hF : #F = 3 ∨ #F = 4) (hbig : r - 2 < col F) : cyVertexAt r col s o = 0 := by
  unfold cyVertexAt
  rw [dif_pos hs]
  have hz : cyVertexLoc r (fun F => col (F.map (s.orderEmbOfFin hs).toEmbedding))
      (fun m => col (s.erase ((s.orderEmbOfFin hs) m))) = 0 := by
    apply cyVertexLoc_eq_zero_of_not_qAdm
    intro hq
    obtain ⟨hJ, hI⟩ := net15jQAdm_bound hq
    have hrange : ∀ x ∈ s, ∃ i, s.orderEmbOfFin hs i = x := fun x hx => by
      have : x ∈ Set.range (s.orderEmbOfFin hs) := by rw [range_orderEmbOfFin]; exact hx
      exact this
    rcases hF with h3 | h4
    · set F' := (univ : Finset (Fin 5)).filter (fun i => s.orderEmbOfFin hs i ∈ F) with hF'
      have hmap : F'.map (s.orderEmbOfFin hs).toEmbedding = F := by
        ext x
        simp only [mem_map, mem_filter, mem_univ, true_and, F', RelEmbedding.coe_toEmbedding]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          obtain ⟨i, rfl⟩ := hrange x (hFs hx)
          exact ⟨i, hx, rfl⟩
      have hc3 : #F' = 3 := by rw [← card_map (s.orderEmbOfFin hs).toEmbedding, hmap, h3]
      have := hJ F' hc3
      simp only [hmap] at this
      omega
    · obtain ⟨u, hu⟩ : ∃ u, s \ F = {u} := card_eq_one.mp (by rw [card_sdiff, inter_eq_left.mpr hFs, hs, h4])
      have hus : u ∈ s := (mem_sdiff.mp (hu ▸ mem_singleton_self u)).1
      have huF : u ∉ F := (mem_sdiff.mp (hu ▸ mem_singleton_self u)).2
      obtain ⟨m, hm⟩ := hrange u hus
      have hEq : s.erase u = F := by
        refine (eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
        · exact mem_erase.mpr ⟨fun h => huF (h ▸ hx), hFs hx⟩
        · rw [card_erase_of_mem hus, hs, h4]
      have := hI m
      simp only [hm, hEq] at this
      omega
  simp only [hz, map_zero, ite_self]

/-- The weight of a tetrahedron reads the colouring only on it and its triangles. -/
theorem cyTetWeight_congr34 {col col' : Finset (Fin 6) → ℕ} {t : Finset (Fin 6)}
    (hcol : ∀ f ⊆ t, (#f = 3 ∨ #f = 4) → col f = col' f) : cyTetWeight r col t = cyTetWeight r col' t := by
  unfold cyTetWeight
  by_cases h : #t = 4
  · rw [dif_pos h, dif_pos h]
    have ht := hcol t subset_rfl (Or.inr h)
    have he : ∀ i, col (t.erase (t.orderEmbOfFin h i)) = col' (t.erase (t.orderEmbOfFin h i)) := fun i =>
      hcol _ (erase_subset _ _) (Or.inl (by rw [card_erase_of_mem (orderEmbOfFin_mem t h i), h]))
    simp only [ht, he]
  · rw [dif_neg h, dif_neg h]

/-- **The local sum of the 3-3 star reads the outer colouring only on the triangles and tetrahedra of its 4-simplices
that are not faces of the star.** -/
theorem star33Sum_congr34 (S : Finset (Fin 6)) (ε : ℤˣ) {c c' : Finset (Fin 6) → ℕ}
    (h : ∀ F, (#F = 3 ∨ #F = 4) → (∃ v ∉ S, F ⊆ univ.erase v) → F ∉ starCol S Sᶜ → c F = c' F) :
    star33Sum r S ε c = star33Sum r S ε c' := by
  unfold star33Sum cyStarLocal
  refine sum_congr rfl fun d _ => ?_
  have hg : ∀ F, (#F = 3 ∨ #F = 4) → (∃ v ∉ S, F ⊆ univ.erase v) →
      glueCol ∅ (starCol S Sᶜ) c (Lightlike.PR.extS (starCol S Sᶜ) d) F =
        glueCol ∅ (starCol S Sᶜ) c' (Lightlike.PR.extS (starCol S Sᶜ) d) F := by
    intro F h34 hv
    unfold glueCol
    split_ifs with hF
    · rfl
    · exact h F h34 hv hF
  set g := glueCol ∅ (starCol S Sᶜ) c (Lightlike.PR.extS (starCol S Sᶜ) d) with hgdef
  set g' := glueCol ∅ (starCol S Sᶜ) c' (Lightlike.PR.extS (starCol S Sᶜ) d) with hg'def
  have hA : (∏ f ∈ starFaces S Sᶜ 3, (tlDelta r (g f) : ℂ)) = ∏ f ∈ starFaces S Sᶜ 3, (tlDelta r (g' f) : ℂ) := by
    refine prod_congr rfl fun f hf => ?_
    have : f ∈ starCol S Sᶜ := mem_union_left _ hf
    simp only [hgdef, hg'def, glueCol, if_pos this]
  have hB : (∏ t ∈ starFaces S Sᶜ 4, (cyTetWeight r g t : ℂ)) = ∏ t ∈ starFaces S Sᶜ 4, (cyTetWeight r g' t : ℂ) := by
    refine prod_congr rfl fun t ht => ?_
    refine congrArg _ (cyTetWeight_congr34 fun f hft h34 => ?_)
    by_cases hf : f ∈ starCol S Sᶜ
    · simp only [hgdef, hg'def, glueCol, if_pos hf]
    · refine hg f h34 ?_
      -- a tetrahedron of the star lies in a 4-simplex `univ.erase v` with `v ∉ S`
      have hS : S ⊆ t := by
        simp only [starFaces, mem_filter, mem_image] at ht
        obtain ⟨⟨τ', -, rfl⟩, -⟩ := ht
        exact subset_union_left
      have h4 : #t = 4 := by simp only [starFaces, mem_filter] at ht; exact ht.2
      obtain ⟨v, hvt⟩ : ∃ v, v ∉ t := by
        by_contra hall
        push_neg at hall
        rw [eq_univ_of_forall hall] at h4
        simp at h4
      exact ⟨v, fun hvS => hvt (hS hvS), fun x hx => mem_erase.mpr ⟨fun hxv => hvt (hxv ▸ hft hx), mem_univ _⟩⟩
  have hC : (∏ v ∈ Sᶜ, cyVertexAt r g ((S ∪ Sᶜ).erase v) (o33 ε ((S ∪ Sᶜ).erase v))) =
      ∏ v ∈ Sᶜ, cyVertexAt r g' ((S ∪ Sᶜ).erase v) (o33 ε ((S ∪ Sᶜ).erase v)) := by
    refine prod_congr rfl fun v hv => ?_
    refine cyVertexAt_congr34 _ fun f hfs h34 => hg f h34 ⟨v, mem_compl.mp hv, ?_⟩
    rw [union_compl] at hfs
    exact hfs
  unfold cyStarW
  rw [hA, hB, hC]

/-- **An outer colour above the level on a triangle or tetrahedron of a 4-simplex of the star, not a face of the star,
makes the local sum vanish.** -/
theorem star33Sum_eq_zero_of_big (S : Finset (Fin 6)) (ε : ℤˣ) {c : Finset (Fin 6) → ℕ} {F : Finset (Fin 6)}
    {v : Fin 6} (hv : v ∉ S) (hF : F ⊆ univ.erase v) (h34 : #F = 3 ∨ #F = 4) (hnot : F ∉ starCol S Sᶜ)
    (hbig : r - 2 < c F) : star33Sum r S ε c = 0 := by
  unfold star33Sum cyStarLocal
  refine sum_eq_zero fun d _ => ?_
  unfold cyStarW
  rw [prod_eq_zero (mem_compl.mpr hv), mul_zero]
  rw [union_compl]
  exact cyVertexAt_eq_zero_of_big (card_erase_univ v) _ hF h34 (by simp only [glueCol, if_neg hnot]; exact hbig)

/-- **The relevant faces of the two stars agree**: a triangle or tetrahedron of a 4-simplex of the star of `012` that is
not a face of that star lies in a 4-simplex of the star of `345` and is not a face of that star, and conversely. -/
lemma star33_relevant_iff : ∀ F : Finset (Fin 6),
    ((∃ v ∉ ({0, 1, 2} : Finset (Fin 6)), F ⊆ univ.erase v) ∧ F ∉ starCol ({0, 1, 2} : Finset (Fin 6)) {0, 1, 2}ᶜ ↔
      (∃ v ∉ ({3, 4, 5} : Finset (Fin 6)), F ⊆ univ.erase v) ∧
        F ∉ starCol ({3, 4, 5} : Finset (Fin 6)) {3, 4, 5}ᶜ) ∨ ¬ (#F = 3 ∨ #F = 4) := by
  rw [starCol_012, starCol_345]
  decide

/-- **The 3-3 local identity around `012` from the identity of the glued sums.** On a complex on `Fin 6` with the 3-3
move of core `012`, oriented by `o33 1` on the star before and by `o33 (-1)` on the star after the move, the local sums
agree for every outer colouring if the sums of glued hosts after (`star33Sum_after`) and before (`star33Sum_before`)
agree
for every colouring within the level. No bound is needed on the outer colouring: on the faces the local sums read it is
within the level or both local sums vanish. -/
theorem star33_h33_of_glued' (r : ℕ) {K : Complex4 (Fin 6)} {τ : Finset (Fin 6)} (hτ : τ = {3, 4, 5})
    (h : IsMove K {0, 1, 2} τ)
    {o o' : Finset (Fin 6) → ℤ} (ho : ∀ v ∉ ({0, 1, 2} : Finset (Fin 6)), o (univ.erase v) = o33 1 (univ.erase v))
    (ho' : ∀ v ∉ ({3, 4, 5} : Finset (Fin 6)), o' (univ.erase v) = o33 (-1) (univ.erase v))
    (hG : ∀ c : Finset (Fin 6) → ℕ, (∀ F, c F ≤ r - 2) →
      ∑ x ∈ range (r - 1), ∑ w ∈ range (r - 1),
          (tlDelta r w : ℂ) * (cyTetWeight r (star33Col1 c x w) {2, 3, 4, 5} : ℂ) * star33GAfter r (star33Col1 c x w) =
        ∑ x ∈ range (r - 1), ∑ w ∈ range (r - 1),
          (tlDelta r w : ℂ) * (cyTetWeight r (star33ColB1 c x w) {0, 1, 2, 3} : ℂ) *
            star33GBefore r (star33ColB1 c x w))
    (c : Finset (Fin 6) → ℕ) :
    cyLocal r (move K h) τ {0, 1, 2} o' c = cyLocal r K {0, 1, 2} τ o c := by
  subst hτ
  have keyB : ∀ (T : Finset (Fin 6)) (hT : T = {0, 1, 2}ᶜ) (hk : IsMove K {0, 1, 2} T),
      cyLocal r K {0, 1, 2} T o c = star33Sum r {0, 1, 2} 1 c := by
    intro T hT hk; subst hT; exact cyLocal_eq_star33Sum hk r 1 ho c
  have keyA : ∀ (T : Finset (Fin 6)) (hT : T = {3, 4, 5}ᶜ) (hm : IsMove (move K h) {3, 4, 5} T),
      cyLocal r (move K h) {3, 4, 5} T o' c = star33Sum r {3, 4, 5} (-1) c := by
    intro T hT hm; subst hT; exact cyLocal_eq_star33Sum hm r (-1) ho' c
  rw [keyB _ compl_012.symm h, keyA _ compl_345.symm h.symm]
  by_cases hb : ∀ F, (#F = 3 ∨ #F = 4) → (∃ v ∉ ({0, 1, 2} : Finset (Fin 6)), F ⊆ univ.erase v) →
      F ∉ starCol ({0, 1, 2} : Finset (Fin 6)) {0, 1, 2}ᶜ → c F ≤ r - 2
  · set c' : Finset (Fin 6) → ℕ := fun F => if c F ≤ r - 2 then c F else 0 with hc'
    have hc'le : ∀ F, c' F ≤ r - 2 := fun F => by
      simp only [hc']; split_ifs with h0
      · exact h0
      · omega
    have hB : star33Sum r {0, 1, 2} 1 c = star33Sum r {0, 1, 2} 1 c' :=
      star33Sum_congr34 _ _ fun F h34 hv hn => by simp only [hc', if_pos (hb F h34 hv hn)]
    have hA : star33Sum r {3, 4, 5} (-1) c = star33Sum r {3, 4, 5} (-1) c' :=
      star33Sum_congr34 _ _ fun F h34 hv hn => by
        rcases star33_relevant_iff F with hiff | hn34
        · obtain ⟨hv', hn'⟩ := hiff.mpr ⟨hv, hn⟩
          simp only [hc', if_pos (hb F h34 hv' hn')]
        · exact absurd h34 hn34
    have hconj : star33Sum r {3, 4, 5} (-1) c' = (starRingEnd ℂ) (star33Sum r {3, 4, 5} 1 c') := by
      rw [star33Sum_conj, Complex.conj_conj]
    rw [hA, hB, hconj, star33Sum_after r c' hc'le, star33Sum_before_one r c' hc'le, hG c' hc'le]
  · push_neg at hb
    obtain ⟨F, h34, ⟨v, hv, hFv⟩, hn, hbig⟩ := hb
    rcases star33_relevant_iff F with hiff | hn34
    · obtain ⟨⟨v', hv', hFv'⟩, hn'⟩ := hiff.mp ⟨⟨v, hv, hFv⟩, hn⟩
      rw [star33Sum_eq_zero_of_big _ _ hv' hFv' h34 hn' hbig, star33Sum_eq_zero_of_big _ _ hv hFv h34 hn hbig]
    · exact absurd h34 hn34

/-- **The 3-3 local identity around `012` from the identity of the glued sums**, for the move `IsMove K {0, 1, 2}
{0, 1, 2}ᶜ` of `craneYetter_move_of_locals`. -/
theorem star33_h33_of_glued (r : ℕ) {K : Complex4 (Fin 6)} (h : IsMove K {0, 1, 2} {0, 1, 2}ᶜ)
    {o o' : Finset (Fin 6) → ℤ} (ho : ∀ v ∉ ({0, 1, 2} : Finset (Fin 6)), o (univ.erase v) = o33 1 (univ.erase v))
    (ho' : ∀ v ∉ ({3, 4, 5} : Finset (Fin 6)), o' (univ.erase v) = o33 (-1) (univ.erase v))
    (hG : ∀ c : Finset (Fin 6) → ℕ, (∀ F, c F ≤ r - 2) →
      ∑ x ∈ range (r - 1), ∑ w ∈ range (r - 1),
          (tlDelta r w : ℂ) * (cyTetWeight r (star33Col1 c x w) {2, 3, 4, 5} : ℂ) * star33GAfter r (star33Col1 c x w) =
        ∑ x ∈ range (r - 1), ∑ w ∈ range (r - 1),
          (tlDelta r w : ℂ) * (cyTetWeight r (star33ColB1 c x w) {0, 1, 2, 3} : ℂ) *
            star33GBefore r (star33ColB1 c x w))
    (c : Finset (Fin 6) → ℕ) :
    cyLocal r (move K h) {0, 1, 2}ᶜ {0, 1, 2} o' c = cyLocal r K {0, 1, 2} {0, 1, 2}ᶜ o c :=
  star33_h33_of_glued' r compl_012 h ho ho' hG c

end Lightlike.TV
