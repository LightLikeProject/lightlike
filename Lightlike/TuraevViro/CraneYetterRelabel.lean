import Lightlike.FourD.Relabel
import Lightlike.TuraevViro.CraneYetter

/-!
# The Crane–Yetter state sum of a relabelled complex

For a map `f` injective on the vertices of `K`, the faces of `K.relabel f` are the images of the faces of `K`
(`faces_relabel`), and a colouring of `K` pushes forward to `K.relabel f` (`pushCol`, the colour of the unique face with
the given image). The state sum of the relabelled complex is the sum over the colourings of `K` of the weight of the
pushed colouring (`craneYetter_relabel_eq_sum`). When `f` preserves the order of the vertices the weights agree, so the
state sum does not change (`craneYetter_relabel_of_strictMonoOn`).
-/

open Finset Lightlike.FourD

namespace Lightlike.TV

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

omit [LinearOrder V] [LinearOrder W] in
/-- The `m`-subsets of the image of `s` are the images of the `m`-subsets of `s`. -/
lemma powersetCard_image_injOn [DecidableEq V] [DecidableEq W] {f : V → W} {s : Finset V} (hf : Set.InjOn f s) (m : ℕ) :
    (s.image f).powersetCard m = (s.powersetCard m).image (Finset.image f) := by
  ext x'
  simp only [mem_powersetCard, mem_image]
  constructor
  · rintro ⟨hx', hc⟩
    refine ⟨s.filter fun v => f v ∈ x', ⟨filter_subset _ _, ?_⟩, ?_⟩
    · rw [← hc, ← card_image_of_injOn (hf.mono (filter_subset _ _))]
      congr 1
      ext y
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
      · intro hy
        obtain ⟨v, hv, rfl⟩ := mem_image.1 (hx' hy)
        exact ⟨v, ⟨hv, hy⟩, rfl⟩
    · ext y
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
      · intro hy
        obtain ⟨v, hv, rfl⟩ := mem_image.1 (hx' hy)
        exact ⟨v, ⟨hv, hy⟩, rfl⟩
  · rintro ⟨x, ⟨hxs, hc⟩, rfl⟩
    exact ⟨image_subset_image hxs, by rw [card_image_of_injOn (hf.mono hxs), hc]⟩

/-- **The faces of the relabelled complex** are the images of the faces. -/
theorem faces_relabel (K : Complex4 V) {f : V → W} (hf : Set.InjOn f K.verts) (k : ℕ) :
    (K.relabel f hf).faces k = (K.faces k).image (Finset.image f) := by
  unfold Complex4.faces Complex4.relabel
  simp only
  rw [biUnion_image, image_biUnion]
  refine biUnion_congr rfl fun s hs => ?_
  exact powersetCard_image_injOn (injOn_of_mem_simps hf hs) (k + 1)

/-- Faces with the same image are equal. -/
lemma image_injOn_faces {K : Complex4 V} {f : V → W} (hf : Set.InjOn f K.verts) {x y : Finset V} {k l : ℕ}
    (hx : x ∈ K.faces k) (hy : y ∈ K.faces l) (h : x.image f = y.image f) : x = y := by
  obtain ⟨s, hs, hxs, -⟩ := Complex4.mem_faces.1 hx
  obtain ⟨t, ht, hyt, -⟩ := Complex4.mem_faces.1 hy
  have hxv : ∀ v ∈ x, v ∈ K.verts := fun v hv => Complex4.mem_verts.2 ⟨s, hs, hxs hv⟩
  have hyv : ∀ v ∈ y, v ∈ K.verts := fun v hv => Complex4.mem_verts.2 ⟨t, ht, hyt hv⟩
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu, huv⟩ := mem_image.1 (h ▸ mem_image_of_mem f hv)
    rwa [hf (hyv u hu) (hxv v hv) huv] at hu
  · intro hv
    obtain ⟨u, hu, huv⟩ := mem_image.1 (h.symm ▸ mem_image_of_mem f hv)
    rwa [hf (hxv u hu) (hyv v hv) huv] at hu

local notation "CF" => Lightlike.SpinFoam.colFaces

lemma colFaces_relabel (K : Complex4 V) {f : V → W} (hf : Set.InjOn f K.verts) :
    CF (K.relabel f hf) = (CF K).image (Finset.image f) := by
  unfold Lightlike.SpinFoam.colFaces
  change (K.relabel f hf).faces 2 ∪ (K.relabel f hf).faces 3 = (K.faces 2 ∪ K.faces 3).image (Finset.image f)
  rw [faces_relabel, faces_relabel, image_union]

lemma mem_colFaces_faces {K : Complex4 V} {x : Finset V} (hx : x ∈ CF K) : ∃ k, x ∈ K.faces k := by
  unfold Lightlike.SpinFoam.colFaces at hx
  rcases mem_union.1 hx with h | h
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩

/-- **The pushed colouring**: the colour of the face of `K` with image `x'`, and `0` if there is none. -/
def pushCol (K : Complex4 V) (f : V → W) (col : Finset V → ℕ) (x' : Finset W) : ℕ :=
  ∑ x ∈ (CF K).filter (fun x => x.image f = x'), col x

lemma pushCol_image {K : Complex4 V} {f : V → W} (hf : Set.InjOn f K.verts) (col : Finset V → ℕ) {x : Finset V}
    (hx : x ∈ CF K) : pushCol K f col (x.image f) = col x := by
  unfold pushCol
  rw [show (CF K).filter (fun y => y.image f = x.image f) = {x} from ?_, sum_singleton]
  ext y
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hy, h⟩
    obtain ⟨k, hk⟩ := mem_colFaces_faces hy
    obtain ⟨l, hl⟩ := mem_colFaces_faces hx
    exact image_injOn_faces hf hk hl h
  · rintro rfl; exact ⟨hx, rfl⟩

lemma pushCol_of_not_mem {K : Complex4 V} {f : V → W} (hf : Set.InjOn f K.verts) (col : Finset V → ℕ) {x' : Finset W}
    (hx' : x' ∉ CF (K.relabel f hf)) : pushCol K f col x' = 0 := by
  unfold pushCol
  rw [sum_eq_zero]
  intro x hx
  obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
  subst hx2
  exact absurd (show x.image f ∈ CF (K.relabel f hf) by rw [colFaces_relabel]; exact mem_image_of_mem _ hx1) hx'

lemma extS_mem {S : Finset (Finset V)} (c : ∀ x ∈ S, ℕ) {x : Finset V} (h : x ∈ S) :
    Lightlike.PR.extS S c x = c x h := by
  unfold Lightlike.PR.extS; rw [dite_eq_left h]

lemma extS_not_mem {S : Finset (Finset V)} (c : ∀ x ∈ S, ℕ) {x : Finset V} (h : x ∉ S) :
    Lightlike.PR.extS S c x = 0 := by
  unfold Lightlike.PR.extS; rw [dite_eq_right h]

/-- **The state sum of the relabelled complex** as a sum over the colourings of `K`. -/
theorem craneYetter_relabel_eq_sum (r : ℕ) (K : Complex4 V) {f : V → W} (hf : Set.InjOn f K.verts)
    (o' : Finset W → ℤ) :
    craneYetter r (K.relabel f hf) o' = (cyN r : ℂ) ^ (((K.faces 0).card : ℤ) - (K.faces 1).card) *
      ∑ c ∈ (CF K).pi (fun _ => range (r - 1)),
        craneYetterWeight r (K.relabel f hf) o' (pushCol K f (Lightlike.PR.extS (CF K) c)) := by
  unfold craneYetter
  have hinj : ∀ k, Set.InjOn (Finset.image f) (K.faces k : Set (Finset V)) := fun k x hx y hy h =>
    image_injOn_faces hf hx hy h
  rw [faces_relabel, faces_relabel, card_image_of_injOn (hinj 0), card_image_of_injOn (hinj 1)]
  refine congrArg (fun z => (cyN r : ℂ) ^ (((K.faces 0).card : ℤ) - (K.faces 1).card) * z) ?_
  have hCS' := colFaces_relabel K hf
  have hmem' : ∀ x ∈ CF K, x.image f ∈ CF (K.relabel f hf) := fun x hx => by
    rw [hCS']; exact mem_image_of_mem _ hx
  refine Finset.sum_nbij' (fun c' x hx => c' (x.image f) (hmem' x hx))
    (fun c x' _ => pushCol K f (Lightlike.PR.extS (CF K) c) x') ?_ ?_ ?_ ?_ ?_
  · intro c' hc'
    rw [Finset.mem_pi] at hc' ⊢
    exact fun x hx => hc' _ _
  · intro c hc
    rw [Finset.mem_pi] at hc ⊢
    intro x' hx'
    rw [hCS'] at hx'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    rw [pushCol_image hf _ hx, extS_mem c hx]
    exact hc x hx
  · intro c' _
    funext x' hx'
    have hx'' := hx'
    rw [hCS'] at hx''
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx''
    rw [pushCol_image hf _ hx, extS_mem _ hx]
  · intro c _
    funext x hx
    show pushCol K f (Lightlike.PR.extS (CF K) c) (x.image f) = c x hx
    rw [pushCol_image hf _ hx, extS_mem c hx]
  · intro c' _
    congr 1
    funext x'
    by_cases hx' : x' ∈ CF (K.relabel f hf)
    · rw [extS_mem _ hx']
      have hx'' := hx'
      rw [hCS'] at hx''
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hx''
      rw [pushCol_image hf _ hx, extS_mem _ hx]
    · rw [extS_not_mem _ hx', pushCol_of_not_mem hf _ hx']

/-! ### An order-preserving relabelling -/

/-- The vertex reads the triangle colours only on the 3-element sets. -/
lemma cyVertexLoc_congr_J (r : ℕ) {J J' : Finset (Fin 5) → ℕ} (I : Fin 5 → ℕ) (h : ∀ F, #F = 3 → J F = J' F) :
    cyVertexLoc r J I = cyVertexLoc r J' I := by
  simp only [cyVertexLoc]
  rw [h {2, 3, 4} (by decide), h {1, 2, 3} (by decide), h {0, 1, 2} (by decide), h {0, 1, 4} (by decide),
    h {0, 3, 4} (by decide), h {1, 2, 4} (by decide), h {1, 3, 4} (by decide), h {0, 1, 3} (by decide),
    h {0, 2, 3} (by decide), h {0, 2, 4} (by decide)]

/-- The sorted vertices of the image under an order-preserving map. -/
lemma oef_image_of_strictMonoOn {f : V → W} {s : Finset V} (hf : StrictMonoOn f s) {n : ℕ} (h : #s = n)
    (h' : #(s.image f) = n) (i : Fin n) : (s.image f).orderEmbOfFin h' i = f (s.orderEmbOfFin h i) := by
  have hm : ∀ i, f (s.orderEmbOfFin h i) ∈ s.image f := fun i => mem_image_of_mem f (orderEmbOfFin_mem s h i)
  have hsm : StrictMono fun i => f (s.orderEmbOfFin h i) := fun i j hij =>
    hf (orderEmbOfFin_mem s h i) (orderEmbOfFin_mem s h j) ((s.orderEmbOfFin h).strictMono hij)
  exact (congrFun (Finset.orderEmbOfFin_unique h' (f := fun i => f (s.orderEmbOfFin h i)) hm hsm) i).symm

lemma faces_sub_verts {K : Complex4 V} {x : Finset V} {k : ℕ} (hx : x ∈ K.faces k) : ∀ v ∈ x, v ∈ K.verts := by
  obtain ⟨s, hs, hxs, -⟩ := Complex4.mem_faces.1 hx
  exact fun v hv => Complex4.mem_verts.2 ⟨s, hs, hxs hv⟩

lemma mem_colFaces_of_tri {K : Complex4 V} {x : Finset V} (hx : x ∈ K.tris) : x ∈ CF K := mem_union_left _ hx

lemma mem_colFaces_of_tet {K : Complex4 V} {x : Finset V} (hx : x ∈ K.tets) : x ∈ CF K := mem_union_right _ hx

/-- A triangle inside a face of the complex is a triangle of the complex. -/
lemma tri_of_sub_face {K : Complex4 V} {x : Finset V} {k : ℕ} (hx : x ∈ K.faces k) {y : Finset V} (hyx : y ⊆ x)
    (hy : #y = 3) : y ∈ K.tris := by
  obtain ⟨s, hs, hxs, -⟩ := Complex4.mem_faces.1 hx
  exact Complex4.mem_faces.2 ⟨s, hs, hyx.trans hxs, hy⟩

/-- **The weight of a tetrahedron** under a relabelling that preserves its order. -/
lemma cyTetWeight_relabel (r : ℕ) {K : Complex4 V} {f : V → W} (hf : Set.InjOn f K.verts) (col : Finset V → ℕ)
    {t : Finset V} (ht : t ∈ K.tets) (hmt : StrictMonoOn f (t : Set V)) :
    cyTetWeight r (pushCol K f col) (t.image f) = cyTetWeight r col t := by
  have hface : ∀ {x : Finset V} {k : ℕ}, x ∈ K.faces k → ∀ y ⊆ x, #y = 3 → y ∈ K.tris :=
    fun hx y hyx hy => tri_of_sub_face hx hyx hy
  have h4 : #t = 4 := K.card_of_mem_faces ht
  have hit : Set.InjOn f t := hf.mono (faces_sub_verts ht)
  have h4' : #(t.image f) = 4 := by rw [card_image_of_injOn hit, h4]
  unfold cyTetWeight
  rw [dite_eq_left h4', dite_eq_left h4]
  simp only [oef_image_of_strictMonoOn hmt h4 h4', ← image_erase_injOn f hit (orderEmbOfFin_mem t h4 _)]
  have hf3 : ∀ i : Fin 4, t.erase (t.orderEmbOfFin h4 i) ∈ CF K := fun i =>
    mem_colFaces_of_tri (hface ht _ (erase_subset _ _) (by rw [card_erase_of_mem (orderEmbOfFin_mem t h4 i), h4]))
  rw [pushCol_image hf col (mem_colFaces_of_tet ht), pushCol_image hf col (hf3 0), pushCol_image hf col (hf3 1),
    pushCol_image hf col (hf3 2), pushCol_image hf col (hf3 3)]

/-- **The vertex of a 4-simplex** under a relabelling that preserves its order, with the orientation transported. -/
lemma cyVertexAt_relabel (r : ℕ) {K : Complex4 V} {f : V → W} (hf : Set.InjOn f K.verts) (o : Finset V → ℤ)
    (col : Finset V → ℕ) {s : Finset V} (hs : s ∈ K.simps) (hms : StrictMonoOn f (s : Set V)) :
    cyVertexAt r (pushCol K f col) (s.image f) (transport K f o (s.image f)) = cyVertexAt r col s (o s) := by
  have hface : ∀ {x : Finset V} {k : ℕ}, x ∈ K.faces k → ∀ y ⊆ x, #y = 3 → y ∈ K.tris :=
    fun hx y hyx hy => tri_of_sub_face hx hyx hy
  have h5 : #s = 5 := K.card_eq s hs
  have hss : ∀ v ∈ s, v ∈ K.verts := fun v hv => Complex4.mem_verts.2 ⟨s, hs, hv⟩
  have his : Set.InjOn f s := hf.mono hss
  have h5' : #(s.image f) = 5 := by rw [card_image_of_injOn his, h5]
  rw [transport_image hf o hs, tSign_of_strictMonoOn f hms, mul_one]
  unfold cyVertexAt
  rw [dite_eq_left h5', dite_eq_left h5]
  simp only [oef_image_of_strictMonoOn hms h5 h5']
  have hJ : ∀ F : Finset (Fin 5), #F = 3 →
      pushCol K f col (F.map ⟨fun i => f (s.orderEmbOfFin h5 i), fun i j hij =>
        (s.orderEmbOfFin h5).injective (his (orderEmbOfFin_mem s h5 i) (orderEmbOfFin_mem s h5 j) hij)⟩) =
        col (F.map (s.orderEmbOfFin h5).toEmbedding) := by
    intro F hF
    have : F.map ⟨fun i => f (s.orderEmbOfFin h5 i), fun i j hij =>
        (s.orderEmbOfFin h5).injective (his (orderEmbOfFin_mem s h5 i) (orderEmbOfFin_mem s h5 j) hij)⟩ =
        (F.map (s.orderEmbOfFin h5).toEmbedding).image f := by
      ext y; simp [mem_map, mem_image]; exact Iff.rfl
    rw [this, pushCol_image hf col]
    refine mem_colFaces_of_tri (hface (k := 4) (by rw [Complex4.faces_four]; exact hs) _ ?_ (by rw [card_map, hF]))
    intro v hv; obtain ⟨i, _, rfl⟩ := mem_map.1 hv; exact orderEmbOfFin_mem s h5 i
  have hI : ∀ m : Fin 5, pushCol K f col ((s.image f).erase (f (s.orderEmbOfFin h5 m))) =
      col (s.erase (s.orderEmbOfFin h5 m)) := by
    intro m
    rw [← image_erase_injOn f his (orderEmbOfFin_mem s h5 m), pushCol_image hf col]
    exact mem_colFaces_of_tet (Complex4.mem_faces.2 ⟨s, hs, erase_subset _ _, by
      rw [card_erase_of_mem (orderEmbOfFin_mem s h5 m), h5]⟩)
  have hmapE : ∀ F : Finset (Fin 5), F.map ((s.image f).orderEmbOfFin h5').toEmbedding =
      F.map ⟨fun i => f (s.orderEmbOfFin h5 i), fun i j hij =>
        (s.orderEmbOfFin h5).injective (his (orderEmbOfFin_mem s h5 i) (orderEmbOfFin_mem s h5 j) hij)⟩ := by
    intro F; ext y; simp only [mem_map, RelEmbedding.coe_toEmbedding, oef_image_of_strictMonoOn hms h5 h5']; rfl
  simp only [hmapE, hI]
  rw [cyVertexLoc_congr_J r _ (fun F hF => hJ F hF)]

/-- **A relabelling that preserves the order on every 4-simplex keeps the weight of every colouring.** -/
theorem craneYetterWeight_relabel_of_strictMonoOn_simps (r : ℕ) {K : Complex4 V} {f : V → W}
    (hf : Set.InjOn f K.verts) (hm : ∀ s ∈ K.simps, StrictMonoOn f (s : Set V)) (o : Finset V → ℤ)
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
      rw [cyTetWeight_relabel r hf col ht (by
        obtain ⟨s, hs, hts, -⟩ := Complex4.mem_faces.1 ht
        exact (hm s hs).mono (coe_subset.2 hts))]
  · exact prod_congr rfl fun s hs => cyVertexAt_relabel r hf o col hs (hm s hs)

/-- **A relabelling that preserves the order on every 4-simplex keeps the state sum.** -/
theorem craneYetter_relabel_of_strictMonoOn_simps (r : ℕ) {K : Complex4 V} {f : V → W} (hf : Set.InjOn f K.verts)
    (hm : ∀ s ∈ K.simps, StrictMonoOn f (s : Set V)) (o : Finset V → ℤ) :
    craneYetter r (K.relabel f hf) (transport K f o) = craneYetter r K o := by
  rw [craneYetter_relabel_eq_sum]
  unfold craneYetter
  congr 1
  exact sum_congr rfl fun c _ => craneYetterWeight_relabel_of_strictMonoOn_simps r hf hm o _

/-- **An order-preserving relabelling keeps the weight of every colouring.** -/
theorem craneYetterWeight_relabel_of_strictMonoOn (r : ℕ) {K : Complex4 V} {f : V → W} (hf : Set.InjOn f K.verts)
    (hm : StrictMonoOn f K.verts) (o : Finset V → ℤ) (col : Finset V → ℕ) :
    craneYetterWeight r (K.relabel f hf) (transport K f o) (pushCol K f col) = craneYetterWeight r K o col :=
  craneYetterWeight_relabel_of_strictMonoOn_simps r hf
    (fun s hs => hm.mono fun _ hv => Complex4.mem_verts.2 ⟨s, hs, hv⟩) o col

/-- **An order-preserving relabelling keeps the state sum.** -/
theorem craneYetter_relabel_of_strictMonoOn (r : ℕ) {K : Complex4 V} {f : V → W} (hf : Set.InjOn f K.verts)
    (hm : StrictMonoOn f K.verts) (o : Finset V → ℤ) :
    craneYetter r (K.relabel f hf) (transport K f o) = craneYetter r K o :=
  craneYetter_relabel_of_strictMonoOn_simps r hf (fun s hs => hm.mono fun _ hv => Complex4.mem_verts.2 ⟨s, hs, hv⟩) o

end Lightlike.TV
