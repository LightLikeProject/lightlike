import Lightlike.TuraevViro.CraneYetterRelabel
import Lightlike.TuraevViro.CraneYetterVertexReversal

/-!
# The Crane–Yetter state sum under a reversal of the vertex order

For a map `f` injective on the vertices of a 4-complex `K` that reverses their order, the state sum of the relabelled
complex, with the transported orientation, is the state sum of `K` (`craneYetter_relabel_of_strictAntiOn`).

* A 4-simplex: the sorted vertices of `s.image f` are those of `s` reversed (`oef_image_of_strictAntiOn`), so its local
  colouring is `(revJ J, revI I)` and `cyVertexLoc_rev` gives the same vertex. The reversal of five points is an even
  permutation (ten inversions), so `tSign f s = 1` (`tSign_of_strictAntiOn_five`) and the orientation is `o s`.
* A tetrahedron: the reversal swaps the two thetas of `cyTetWeight`, up to the order of their last two arguments
  (`tlTheta_swap23`).
* Triangles: the loop value does not depend on the order.
* The sum: `craneYetter_relabel_eq_sum` turns the relabelled sum into a sum over the colourings of `K`.
-/

open Finset Lightlike.FourD

namespace Lightlike.TV

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

/-- The sorted vertices of the image under an order-reversing map are the images of the sorted vertices in reverse. -/
lemma oef_image_of_strictAntiOn {f : V → W} {s : Finset V} (hf : StrictAntiOn f s) {n : ℕ} (h : #s = n)
    (h' : #(s.image f) = n) (i : Fin n) : (s.image f).orderEmbOfFin h' i = f (s.orderEmbOfFin h (Fin.rev i)) := by
  have hm : ∀ i, f (s.orderEmbOfFin h (Fin.rev i)) ∈ s.image f := fun i =>
    mem_image_of_mem f (orderEmbOfFin_mem s h _)
  have hsm : StrictMono fun i => f (s.orderEmbOfFin h (Fin.rev i)) := fun i j hij =>
    hf (orderEmbOfFin_mem s h _) (orderEmbOfFin_mem s h _) ((s.orderEmbOfFin h).strictMono (Fin.rev_lt_rev.2 hij))
  exact (congrFun (Finset.orderEmbOfFin_unique h' (f := fun i => f (s.orderEmbOfFin h (Fin.rev i))) hm hsm) i).symm

/-- An order-reversing relabelling of five points has sign `1`: the reversal has ten inversions. -/
theorem tSign_of_strictAntiOn_five (f : V → W) {s : Finset V} (hf : StrictAntiOn f s) (h : #s = 5) :
    tSign f s = 1 := by
  unfold tSign invZ
  have hind : ∀ a ∈ s, ∀ b ∈ s, ind (a < b ∧ f b < f a) = ind (a < b) := by
    intro a ha b hb
    unfold ind
    exact if_congr ⟨fun hab => hab.1, fun hab => ⟨hab, hf ha hb hab⟩⟩ rfl rfl
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => hind a ha b hb]
  rw [← map_orderEmbOfFin_univ s h, sum_map]
  simp only [sum_map, RelEmbedding.coe_toEmbedding, (s.orderEmbOfFin h).lt_iff_lt]
  rw [show (∑ i : Fin 5, ∑ j : Fin 5, ind (i < j)) = 0 by decide]
  rfl

/-- **The weight of a tetrahedron** under a relabelling that reverses its order. -/
lemma cyTetWeight_relabel_of_strictAntiOn (r : ℕ) {K : Complex4 V} {f : V → W} (hf : Set.InjOn f K.verts)
    (col : Finset V → ℕ) {t : Finset V} (ht : t ∈ K.tets) (hat : StrictAntiOn f (t : Set V)) :
    cyTetWeight r (pushCol K f col) (t.image f) = cyTetWeight r col t := by
  have hface : ∀ {x : Finset V} {k : ℕ}, x ∈ K.faces k → ∀ y ⊆ x, #y = 3 → y ∈ K.tris :=
    fun hx y hyx hy => tri_of_sub_face hx hyx hy
  have h4 : #t = 4 := K.card_of_mem_faces ht
  have hit : Set.InjOn f t := hf.mono (faces_sub_verts ht)
  have h4' : #(t.image f) = 4 := by rw [card_image_of_injOn hit, h4]
  unfold cyTetWeight
  rw [dite_eq_left h4', dite_eq_left h4]
  simp only [oef_image_of_strictAntiOn hat h4 h4', ← image_erase_injOn f hit (orderEmbOfFin_mem t h4 _)]
  have hf3 : ∀ i : Fin 4, t.erase (t.orderEmbOfFin h4 i) ∈ Lightlike.SpinFoam.colFaces K := fun i =>
    mem_colFaces_of_tri (hface ht _ (erase_subset _ _) (by rw [card_erase_of_mem (orderEmbOfFin_mem t h4 i), h4]))
  rw [pushCol_image hf col (mem_colFaces_of_tet ht), pushCol_image hf col (hf3 _), pushCol_image hf col (hf3 _),
    pushCol_image hf col (hf3 _), pushCol_image hf col (hf3 _)]
  rw [show (Fin.rev 0 : Fin 4) = 3 from rfl, show (Fin.rev 1 : Fin 4) = 2 from rfl,
    show (Fin.rev 2 : Fin 4) = 1 from rfl, show (Fin.rev 3 : Fin 4) = 0 from rfl,
    tlTheta_swap23 r (col t) (col (t.erase (t.orderEmbOfFin h4 3))),
    tlTheta_swap23 r (col t) (col (t.erase (t.orderEmbOfFin h4 2)))]
  ring

/-- **The vertex of a 4-simplex** under a relabelling that reverses its order, with the orientation transported. -/
lemma cyVertexAt_relabel_of_strictAntiOn {r : ℕ} (hr : 2 ≤ r) {K : Complex4 V} {f : V → W}
    (hf : Set.InjOn f K.verts) (o : Finset V → ℤ) (col : Finset V → ℕ) {s : Finset V} (hs : s ∈ K.simps)
    (has : StrictAntiOn f (s : Set V)) :
    cyVertexAt r (pushCol K f col) (s.image f) (transport K f o (s.image f)) = cyVertexAt r col s (o s) := by
  have hface : ∀ {x : Finset V} {k : ℕ}, x ∈ K.faces k → ∀ y ⊆ x, #y = 3 → y ∈ K.tris :=
    fun hx y hyx hy => tri_of_sub_face hx hyx hy
  have h5 : #s = 5 := K.card_eq s hs
  have hss : ∀ v ∈ s, v ∈ K.verts := fun v hv => Complex4.mem_verts.2 ⟨s, hs, hv⟩
  have his : Set.InjOn f s := hf.mono hss
  have h5' : #(s.image f) = 5 := by rw [card_image_of_injOn his, h5]
  rw [transport_image hf o hs, tSign_of_strictAntiOn_five f has h5, mul_one]
  have key : cyVertexLoc r (fun F => pushCol K f col (F.map ((s.image f).orderEmbOfFin h5').toEmbedding))
      (fun m => pushCol K f col ((s.image f).erase ((s.image f).orderEmbOfFin h5' m))) =
      cyVertexLoc r (fun F => col (F.map (s.orderEmbOfFin h5).toEmbedding))
        (fun m => col (s.erase (s.orderEmbOfFin h5 m))) := by
    refine Eq.trans ?_ (cyVertexLoc_rev hr _ _)
    have hJ : ∀ F : Finset (Fin 5), #F = 3 →
        pushCol K f col (F.map ((s.image f).orderEmbOfFin h5').toEmbedding) =
          revJ (fun F => col (F.map (s.orderEmbOfFin h5).toEmbedding)) F := by
      intro F hF
      have hsub : (F.map Fin.revPerm.toEmbedding).map (s.orderEmbOfFin h5).toEmbedding ⊆ s := by
        intro v hv; obtain ⟨i, _, rfl⟩ := mem_map.1 hv; exact orderEmbOfFin_mem s h5 i
      have : F.map ((s.image f).orderEmbOfFin h5').toEmbedding =
          ((F.map Fin.revPerm.toEmbedding).map (s.orderEmbOfFin h5).toEmbedding).image f := by
        ext y
        simp only [mem_map, mem_image, RelEmbedding.coe_toEmbedding, oef_image_of_strictAntiOn has h5 h5',
          Equiv.coe_toEmbedding, Fin.revPerm_apply]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
      unfold revJ
      rw [this, pushCol_image hf col]
      refine mem_colFaces_of_tri (hface (k := 4) (by rw [Complex4.faces_four]; exact hs) _ hsub ?_)
      rw [card_map, card_map, hF]
    rw [cyVertexLoc_congr_J r _ hJ]
    congr 1
    funext m
    rw [oef_image_of_strictAntiOn has h5 h5', ← image_erase_injOn f his (orderEmbOfFin_mem s h5 _),
      pushCol_image hf col]
    · rfl
    exact mem_colFaces_of_tet (Complex4.mem_faces.2 ⟨s, hs, erase_subset _ _, by
      rw [card_erase_of_mem (orderEmbOfFin_mem s h5 _), h5]⟩)
  unfold cyVertexAt
  rw [dite_eq_left h5', dite_eq_left h5]
  dsimp only
  rw [key]

/-- **A relabelling that reverses the order on every 4-simplex keeps the weight of every colouring.** -/
theorem craneYetterWeight_relabel_of_strictAntiOn_simps (r : ℕ) (hr : 2 ≤ r) {K : Complex4 V} {f : V → W}
    (hf : Set.InjOn f K.verts) (ha : ∀ s ∈ K.simps, StrictAntiOn f (s : Set V)) (o : Finset V → ℤ)
    (col : Finset V → ℕ) :
    craneYetterWeight r (K.relabel f hf) (transport K f o) (pushCol K f col) = craneYetterWeight r K o col := by
  unfold craneYetterWeight
  have hinj : ∀ k, Set.InjOn (Finset.image f) (K.faces k : Set (Finset V)) := fun k x hx y hy h =>
    image_injOn_faces hf hx hy h
  have htris : (K.relabel f hf).tris = K.tris.image (Finset.image f) := faces_relabel K hf 2
  have htets : (K.relabel f hf).tets = K.tets.image (Finset.image f) := faces_relabel K hf 3
  have hsimps : (K.relabel f hf).simps = K.simps.image (Finset.image f) := rfl
  rw [htris, htets, hsimps, prod_image (hinj 2), prod_image (hinj 3),
    prod_image (fun x hx y hy h => image_injOn_faces hf (k := 4) (l := 4) (by rw [Complex4.faces_four]; exact hx)
      (by rw [Complex4.faces_four]; exact hy) h)]
  congr 1
  congr 1
  · refine prod_congr rfl fun x hx => ?_
    rw [pushCol_image hf col (mem_colFaces_of_tri hx)]
  · exact prod_congr rfl fun t ht => by
      rw [cyTetWeight_relabel_of_strictAntiOn r hf col ht (by
        obtain ⟨s, hs, hts, -⟩ := Complex4.mem_faces.1 ht
        exact (ha s hs).mono (coe_subset.2 hts))]
  · exact prod_congr rfl fun s hs => cyVertexAt_relabel_of_strictAntiOn hr hf o col hs (ha s hs)

/-- **A relabelling that reverses the order on every 4-simplex keeps the state sum.** -/
theorem craneYetter_relabel_of_strictAntiOn_simps (r : ℕ) (hr : 2 ≤ r) {K : Complex4 V} {f : V → W}
    (hf : Set.InjOn f K.verts) (ha : ∀ s ∈ K.simps, StrictAntiOn f (s : Set V)) (o : Finset V → ℤ) :
    craneYetter r (K.relabel f hf) (transport K f o) = craneYetter r K o := by
  rw [craneYetter_relabel_eq_sum]
  unfold craneYetter
  congr 1
  exact sum_congr rfl fun c _ => craneYetterWeight_relabel_of_strictAntiOn_simps r hr hf ha o _

/-- **An order-reversing relabelling keeps the weight of every colouring.** -/
theorem craneYetterWeight_relabel_of_strictAntiOn (r : ℕ) (hr : 2 ≤ r) {K : Complex4 V} {f : V → W}
    (hf : Set.InjOn f K.verts) (ha : StrictAntiOn f K.verts) (o : Finset V → ℤ) (col : Finset V → ℕ) :
    craneYetterWeight r (K.relabel f hf) (transport K f o) (pushCol K f col) = craneYetterWeight r K o col :=
  craneYetterWeight_relabel_of_strictAntiOn_simps r hr hf
    (fun s hs => ha.mono fun _ hv => Complex4.mem_verts.2 ⟨s, hs, hv⟩) o col

/-- **An order-reversing relabelling keeps the state sum**: reversing the vertex order of `K`, with the orientation
transported, does not change the Crane–Yetter state sum. -/
theorem craneYetter_relabel_of_strictAntiOn (r : ℕ) (hr : 2 ≤ r) {K : Complex4 V} {f : V → W}
    (hf : Set.InjOn f K.verts) (ha : StrictAntiOn f K.verts) (o : Finset V → ℤ) :
    craneYetter r (K.relabel f hf) (transport K f o) = craneYetter r K o :=
  craneYetter_relabel_of_strictAntiOn_simps r hr hf
    (fun s hs => ha.mono fun _ hv => Complex4.mem_verts.2 ⟨s, hs, hv⟩) o

end Lightlike.TV
