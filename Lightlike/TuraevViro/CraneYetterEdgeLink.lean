import Lightlike.PonzanoRegge.Manifold
import Lightlike.PonzanoRegge.SphereRecognition
import Lightlike.TuraevViro.CraneYetterEdgeStar

/-!
# Complexes whose edge links are 2-spheres

The class of complexes on which the local identity of the edge stars is expected: every edge `{a, b}` of a 4-simplex has
as link (the triangles `s \ {a, b}` of the 4-simplices `s` through it) a combinatorial 2-sphere `IsSphere2` of
`PonzanoRegge/` (reached from the boundary of a tetrahedron by 2-dimensional bistellar moves; by `isSphere2_iff` the
PL 2-spheres). This is the edge part of the definition of a combinatorial 4-manifold. The class is closed under
relabellings injective on the vertices (`EdgeLinkSpheres.relabel`): the bistellar moves, hence the combinatorial
2-spheres, are carried along by every embedding of the vertices (`Move2.map_emb`, `IsSphere2.map_emb`), and the intrinsic
2-spheres pull back along embeddings (`IsSurfaceSphere.of_image_emb`), so a combinatorial 2-sphere is carried along by
every map injective on its vertices (`IsSphere2.image_of_injOn`). Ordering
independence on this class then follows from the local identity of its edge stars
(`craneYetter_relabel_of_edgeLinkSpheres`); that identity is not proved here.
-/

open Finset Lightlike.FourD Complex4

namespace Lightlike.TV

section transport

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The image of a family of vertex sets under an embedding of the vertices. -/
def mapTris (e : V ↪ W) (L : Finset (Finset V)) : Finset (Finset W) := L.image (Finset.image e)

omit [DecidableEq V] in
/-- The image under an embedding is injective on vertex sets. -/
lemma image_emb_injective (e : V ↪ W) : Function.Injective (Finset.image e) :=
  Finset.image_injective e.injective

/-- The image of an inserted vertex set. -/
lemma mapTris_insert (e : V ↪ W) (τ : Finset V) (L : Finset (Finset V)) :
    mapTris e (insert τ L) = insert (τ.image e) (mapTris e L) := by
  simp [mapTris, image_insert]

/-- The image of an erased vertex set. -/
lemma mapTris_erase (e : V ↪ W) (τ : Finset V) (L : Finset (Finset V)) :
    mapTris e (L.erase τ) = (mapTris e L).erase (τ.image e) := by
  rw [mapTris, image_erase (image_emb_injective e), mapTris]

omit [DecidableEq V] in
/-- Membership in the image. -/
lemma mem_mapTris (e : V ↪ W) {τ : Finset V} {L : Finset (Finset V)} :
    τ.image e ∈ mapTris e L ↔ τ ∈ L := by
  rw [mapTris, mem_image]
  exact ⟨fun ⟨σ, hσ, h⟩ => image_emb_injective e h ▸ hσ, fun h => ⟨τ, h, rfl⟩⟩

/-- The vertices of the image. -/
lemma verts2_mapTris (e : V ↪ W) (L : Finset (Finset V)) (x : V) :
    e x ∈ Lightlike.PR.verts2 (mapTris e L) ↔ x ∈ Lightlike.PR.verts2 L := by
  simp only [Lightlike.PR.mem_verts2, mapTris, mem_image]
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, hx⟩
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hx
    exact ⟨σ, hσ, e.injective hyx ▸ hy⟩
  · rintro ⟨σ, hσ, hx⟩
    exact ⟨_, ⟨σ, hσ, rfl⟩, mem_image_of_mem e hx⟩

/-- The image of a triangle. -/
lemma image_triple (e : V ↪ W) (a b c : V) : ({a, b, c} : Finset V).image e = {e a, e b, e c} := by
  simp [image_insert]

/-- The image of an edge. -/
lemma image_pair (e : V ↪ W) (a b : V) : ({a, b} : Finset V).image e = {e a, e b} := by
  simp [image_insert]

/-- An edge of the image lies in an image triangle iff the edge lies in the triangle. -/
lemma pair_subset_image (e : V ↪ W) (a b : V) (σ : Finset V) :
    ({e a, e b} : Finset W) ⊆ σ.image e ↔ ({a, b} : Finset V) ⊆ σ := by
  rw [← image_pair, image_subset_image_iff e.injective]

/-- **A bistellar move is carried along by an embedding of the vertices.** -/
theorem Move2.map_emb (e : V ↪ W) {L L' : Finset (Finset V)} (h : Lightlike.PR.Move2 L L') :
    Lightlike.PR.Move2 (mapTris e L) (mapTris e L') := by
  cases h with
  | sub13 hbc hbd hcd hτ hx =>
    rename_i b c d x
    rw [mapTris_insert, mapTris_insert, mapTris_insert, mapTris_erase, image_triple, image_triple, image_triple,
      image_triple]
    exact Lightlike.PR.Move2.sub13 (e.injective.ne hbc) (e.injective.ne hbd) (e.injective.ne hcd)
      (by rw [← image_triple, mem_mapTris]; exact hτ) (by rw [verts2_mapTris]; exact hx)
  | flip22 hbc hbd hbe hcd hce hde h₁ h₂ hstar hfresh =>
    rename_i b c d e'
    rw [mapTris_insert, mapTris_insert, mapTris_erase, mapTris_erase, image_triple, image_triple, image_triple,
      image_triple]
    refine Lightlike.PR.Move2.flip22 (e.injective.ne hbc) (e.injective.ne hbd) (e.injective.ne hbe)
      (e.injective.ne hcd) (e.injective.ne hce) (e.injective.ne hde)
      (by rw [← image_triple, mem_mapTris]; exact h₁) (by rw [← image_triple, mem_mapTris]; exact h₂) ?_ ?_
    · intro τ hτ hsub
      obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hτ
      rw [pair_subset_image] at hsub
      rcases hstar σ hσ hsub with rfl | rfl
      · exact Or.inl (image_triple e _ _ _)
      · exact Or.inr (image_triple e _ _ _)
    · intro τ hτ hsub
      obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hτ
      rw [pair_subset_image] at hsub
      exact hfresh σ hσ hsub

/-- **A combinatorial 2-sphere is carried along by an embedding of the vertices.** -/
theorem IsSphere2.map_emb (e : V ↪ W) {L : Finset (Finset V)} (h : Lightlike.PR.IsSphere2 L) :
    Lightlike.PR.IsSphere2 (mapTris e L) := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hchain⟩ := h
  have key : ∀ {L₁ L₂ : Finset (Finset V)}, Relation.EqvGen Lightlike.PR.Move2 L₁ L₂ →
      Relation.EqvGen Lightlike.PR.Move2 (mapTris e L₁) (mapTris e L₂) := by
    intro L₁ L₂ h
    induction h with
    | rel _ _ hm => exact .rel _ _ (Move2.map_emb e hm)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  refine ⟨e a, e b, e c, e d, e.injective.ne hab, e.injective.ne hac, e.injective.ne had, e.injective.ne hbc,
    e.injective.ne hbd, e.injective.ne hcd, ?_⟩
  have hb : mapTris e (Lightlike.PR.bdry a b c d) = Lightlike.PR.bdry (e a) (e b) (e c) (e d) := by
    simp [mapTris, Lightlike.PR.bdry, image_insert]
  rw [← hb]
  exact key hchain

end transport

section pull

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

open Lightlike.PR

omit [DecidableEq X] [DecidableEq Y] in
/-- A path of a relation on `Y` between images pulls back to `X` when every step into an image comes from a step in
`X`. -/
lemma reflTransGen_pull (φ : X ↪ Y) {R : X → X → Prop} {R' : Y → Y → Prop}
    (hR : ∀ y x, R' y (φ x) → ∃ x₀, y = φ x₀ ∧ R x₀ x) {u w : X}
    (h : Relation.ReflTransGen R' (φ u) (φ w)) : Relation.ReflTransGen R u w := by
  suffices key : ∀ y, Relation.ReflTransGen R' (φ u) y → ∀ w, y = φ w → Relation.ReflTransGen R u w from
    key _ h w rfl
  intro y hy
  induction hy with
  | refl => intro w hw; rw [φ.injective hw]
  | tail _ hbc ih =>
    intro w hw
    subst hw
    obtain ⟨x₀, rfl, hx⟩ := hR _ _ hbc
    exact (ih x₀ rfl).tail hx

/-- The vertices of the image. -/
lemma verts2_image_emb (φ : X ↪ Y) (L : Finset (Finset X)) :
    verts2 (L.image (Finset.image φ)) = (verts2 L).image φ := by
  ext y
  simp only [mem_verts2, mem_image]
  constructor
  · rintro ⟨_, ⟨τ, hτ, rfl⟩, hy⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact ⟨x, ⟨τ, hτ, hx⟩, rfl⟩
  · rintro ⟨x, ⟨τ, hτ, hx⟩, rfl⟩
    exact ⟨_, ⟨τ, hτ, rfl⟩, mem_image_of_mem φ hx⟩

omit [DecidableEq X] in
/-- A set of vertices inside an image triangle is the image of a set inside the triangle. -/
lemma exists_of_subset_image_emb (φ : X ↪ Y) {τ : Finset X} {e : Finset Y} (h : e ⊆ τ.image φ) :
    ∃ e₀ ⊆ τ, e = e₀.image φ := by
  refine ⟨τ.filter (fun x => φ x ∈ e), filter_subset _ _, ?_⟩
  ext y
  simp only [mem_image, mem_filter]
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (h hy)
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx

/-- The edges of the image. -/
lemma edges2_image_emb (φ : X ↪ Y) (L : Finset (Finset X)) :
    edges2 (L.image (Finset.image φ)) = (edges2 L).image (Finset.image φ) := by
  ext e
  simp only [mem_edges2, mem_image]
  constructor
  · rintro ⟨_, ⟨τ, hτ, rfl⟩, he, h2⟩
    obtain ⟨e₀, he₀, rfl⟩ := exists_of_subset_image_emb φ he
    rw [card_image_of_injective _ φ.injective] at h2
    exact ⟨e₀, ⟨τ, hτ, he₀, h2⟩, rfl⟩
  · rintro ⟨e₀, ⟨τ, hτ, he₀, h2⟩, rfl⟩
    exact ⟨_, ⟨τ, hτ, rfl⟩, image_subset_image he₀, by rw [card_image_of_injective _ φ.injective, h2]⟩

/-- **An intrinsic triangulated 2-sphere pulls back along an embedding of the vertices.** -/
theorem IsSurfaceSphere.of_image_emb (φ : X ↪ Y) {L : Finset (Finset X)}
    (h : IsSurfaceSphere (L.image (Finset.image φ))) : IsSurfaceSphere L := by
  have hinj : Function.Injective (Finset.image φ : Finset X → Finset Y) := Finset.image_injective φ.injective
  have hmem : ∀ {τ : Finset X}, τ ∈ L → τ.image φ ∈ L.image (Finset.image φ) := fun hτ => mem_image_of_mem _ hτ
  have hmem' : ∀ {τ : Finset X}, τ.image φ ∈ L.image (Finset.image φ) → τ ∈ L := fun hτ => by
    obtain ⟨σ, hσ, he⟩ := mem_image.1 hτ; exact hinj he ▸ hσ
  have hsub : ∀ {a b : Finset X}, a.image φ ⊆ b.image φ ↔ a ⊆ b := image_subset_image_iff φ.injective
  refine ⟨fun τ hτ => ?_, fun f hf => ?_, fun v hv => ?_, fun u hu w hw => ?_, ?_⟩
  · rw [← h.card _ (hmem hτ), card_image_of_injective _ φ.injective]
  · have hf' : f.image φ ∈ edges2 (L.image (Finset.image φ)) := by
      rw [edges2_image_emb]; exact mem_image_of_mem _ hf
    rw [← h.closed _ hf', filter_image, card_image_of_injective _ hinj]
    congr 1
    exact filter_congr fun τ _ => hsub.symm
  · have hv' : φ v ∈ verts2 (L.image (Finset.image φ)) := by
      rw [verts2_image_emb]; exact mem_image_of_mem φ hv
    have hc := h.link _ hv'
    intro p hp q hq
    have hfw : ∀ {e : Finset X}, e ∈ lk2 L v → e.image φ ∈ lk2 (L.image (Finset.image φ)) (φ v) := fun he => by
      rw [mem_lk2] at he ⊢
      refine ⟨fun hmv => he.1 ?_, ?_⟩
      · obtain ⟨x, hx, hxv⟩ := mem_image.1 hmv; exact φ.injective hxv ▸ hx
      · rw [← image_insert]; exact hmem he.2
    have hpv : ∀ {p : X}, p ∈ verts2 (lk2 L v) → φ p ∈ verts2 (lk2 (L.image (Finset.image φ)) (φ v)) := fun hp => by
      obtain ⟨e, he, hpe⟩ := mem_verts2.1 hp
      exact mem_verts2.2 ⟨_, hfw he, mem_image_of_mem φ hpe⟩
    refine reflTransGen_pull φ (fun y x hyx => ?_) (hc _ (hpv hp) _ (hpv hq))
    rw [mem_lk2] at hyx
    obtain ⟨τ, hτ, hτe⟩ := mem_image.1 hyx.2
    have hy : y ∈ τ.image φ := by rw [hτe]; simp
    obtain ⟨y₀, -, rfl⟩ := mem_image.1 hy
    refine ⟨y₀, rfl, ?_⟩
    rw [mem_lk2]
    have hT : τ = insert v {y₀, x} := hinj (by rw [hτe]; simp [image_insert])
    refine ⟨fun hmv => hyx.1 ?_, hT ▸ hτ⟩
    rw [show ({φ y₀, φ x} : Finset Y) = ({y₀, x} : Finset X).image φ by simp [image_insert]]
    exact mem_image_of_mem φ hmv
  · have hu' : φ u ∈ verts2 (L.image (Finset.image φ)) := by rw [verts2_image_emb]; exact mem_image_of_mem φ hu
    have hw' : φ w ∈ verts2 (L.image (Finset.image φ)) := by rw [verts2_image_emb]; exact mem_image_of_mem φ hw
    refine reflTransGen_pull φ (fun y x hyx => ?_) (h.connected _ hu' _ hw')
    rw [edges2_image_emb] at hyx
    obtain ⟨e, he, hee⟩ := mem_image.1 hyx
    have hy : y ∈ e.image φ := by rw [hee]; simp
    obtain ⟨y₀, -, rfl⟩ := mem_image.1 hy
    refine ⟨y₀, rfl, ?_⟩
    have : e = {y₀, x} := hinj (by rw [hee]; simp [image_insert])
    exact this ▸ he
  · have he := h.euler
    unfold euler2 at he ⊢
    rwa [verts2_image_emb, edges2_image_emb, card_image_of_injective _ φ.injective,
      card_image_of_injective _ hinj, card_image_of_injective _ hinj] at he

end pull

section transportInj

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

open Lightlike.PR

/-- **A combinatorial 2-sphere is carried along by every map that is injective on its vertices.** -/
theorem IsSphere2.image_of_injOn {L : Finset (Finset V)} (h : IsSphere2 L) {g : V → W}
    (hg : Set.InjOn g (verts2 L)) : IsSphere2 (L.image (Finset.image g)) := by
  set U := verts2 L with hU
  -- the triangles of `L` as sets of vertices of `U`
  set LU : Finset (Finset U) := L.image (fun τ => τ.subtype (· ∈ U)) with hLU
  have hτU : ∀ τ ∈ L, τ ⊆ U := fun τ hτ x hx => mem_verts2.2 ⟨τ, hτ, hx⟩
  have hback : ∀ τ ∈ L, (τ.subtype (· ∈ U)).image (Function.Embedding.subtype (· ∈ U)) = τ := fun τ hτ => by
    rw [← map_eq_image, subtype_map, filter_true_of_mem fun x hx => hτU τ hτ hx]
  have hL : LU.image (Finset.image (Function.Embedding.subtype (· ∈ U))) = L := by
    rw [hLU, image_image]
    conv_rhs => rw [← image_id (s := L)]
    exact image_congr fun τ hτ => hback τ hτ
  let gU : U ↪ W := ⟨fun x => g x, fun x y hxy => Subtype.ext (hg x.2 y.2 hxy)⟩
  have hLg : LU.image (Finset.image gU) = L.image (Finset.image g) := by
    rw [hLU, image_image]
    refine image_congr fun τ hτ => ?_
    show (τ.subtype (· ∈ U)).image gU = τ.image g
    conv_rhs => rw [← hback τ hτ]
    rw [image_image]
    rfl
  have hS : IsSurfaceSphere LU := IsSurfaceSphere.of_image_emb (Function.Embedding.subtype (· ∈ U)) (hL ▸ h.isSurfaceSphere)
  rw [← hLg]
  exact IsSphere2.map_emb gU hS.isSphere2

end transportInj

section links

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

/-- **The link of the edge `{a, b}`**: the triangles `s \ {a, b}` of the 4-simplices `s` through `a` and `b`. -/
def edgeLink (K : Complex4 V) (a b : V) : Finset (Finset V) :=
  (K.simps.filter (fun s => a ∈ s ∧ b ∈ s)).image (fun s => (s.erase a).erase b)

/-- **Every edge link is a combinatorial 2-sphere.** -/
def EdgeLinkSpheres (K : Complex4 V) : Prop :=
  ∀ s ∈ K.simps, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Lightlike.PR.IsSphere2 (edgeLink K a b)

/-- The vertices of an edge link are vertices of the complex. -/
lemma verts2_edgeLink_subset (K : Complex4 V) (a b : V) : ∀ x ∈ Lightlike.PR.verts2 (edgeLink K a b), x ∈ K.verts := by
  intro x hx
  obtain ⟨τ, hτ, hxτ⟩ := Lightlike.PR.mem_verts2.1 hx
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hτ
  exact Complex4.mem_verts.2 ⟨s, (mem_filter.1 hs).1, mem_of_mem_erase (mem_of_mem_erase hxτ)⟩

/-- The link of an edge of a relabelled complex, for a relabelling injective on the vertices. -/
lemma edgeLink_relabel (K : Complex4 V) {g : V → W} (hg : Set.InjOn g K.verts) {a b : V} (ha : a ∈ K.verts)
    (hb : b ∈ K.verts) : edgeLink (K.relabel g hg) (g a) (g b) = (edgeLink K a b).image (Finset.image g) := by
  have hsv : ∀ s ∈ K.simps, ∀ v ∈ s, v ∈ K.verts := fun s hs v hv => Complex4.mem_verts.2 ⟨s, hs, hv⟩
  have hmemg : ∀ s ∈ K.simps, ∀ x ∈ K.verts, (g x ∈ s.image g ↔ x ∈ s) := fun s hs x hx => by
    constructor
    · intro h; obtain ⟨y, hy, hyx⟩ := mem_image.1 h; exact hg (hsv s hs y hy) hx hyx ▸ hy
    · exact mem_image_of_mem g
  have herase : ∀ t : Finset V, (∀ v ∈ t, v ∈ K.verts) → ∀ x ∈ K.verts, (t.image g).erase (g x) = (t.erase x).image g :=
      fun t ht x hx => by
    ext y
    rw [mem_erase, mem_image, mem_image]
    constructor
    · rintro ⟨hy, z, hz, rfl⟩; exact ⟨z, mem_erase.2 ⟨fun hzx => hy (hzx ▸ rfl), hz⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hzx, hz⟩ := mem_erase.1 hz
      exact ⟨fun h => hzx (hg (ht z hz) hx h), z, hz, rfl⟩
  unfold edgeLink
  rw [show (K.relabel g hg).simps = K.simps.image (Finset.image g) from rfl, filter_image, image_image, image_image]
  have hfilt : K.simps.filter (fun s => g a ∈ s.image g ∧ g b ∈ s.image g) = K.simps.filter (fun s => a ∈ s ∧ b ∈ s) :=
    filter_congr fun s hs => by rw [hmemg s hs a ha, hmemg s hs b hb]
  simp only [Function.comp_def]
  rw [hfilt]
  refine image_congr fun s hs => ?_
  have hs' := (mem_filter.1 hs).1
  rw [herase s (hsv s hs') a ha, herase (s.erase a) (fun v hv => hsv s hs' v (mem_of_mem_erase hv)) b hb]

/-- **Every relabelling injective on the vertices keeps the edge links 2-spheres.** -/
theorem EdgeLinkSpheres.relabel {K : Complex4 V} (h : EdgeLinkSpheres K) {g : V → W} (hg : Set.InjOn g K.verts) :
    EdgeLinkSpheres (K.relabel g hg) := by
  intro s' hs' a' ha' b' hb' hab'
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
  obtain ⟨a, ha, rfl⟩ := mem_image.1 ha'
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hb'
  have hav : a ∈ K.verts := Complex4.mem_verts.2 ⟨s, hs, ha⟩
  have hbv : b ∈ K.verts := Complex4.mem_verts.2 ⟨s, hs, hb⟩
  rw [edgeLink_relabel K hg hav hbv]
  exact IsSphere2.image_of_injOn (h s hs a ha b hb fun hab => hab' (hab ▸ rfl))
    (hg.mono fun x hx => verts2_edgeLink_subset K a b x hx)

/-- **Ordering independence for complexes whose edge links are 2-spheres, from their edge stars**: if the local sum of
every edge star is unchanged by the transposition of its two values on the complexes whose edge links are combinatorial
2-spheres, then the state sum of an oriented complex in which every tetrahedron lies in exactly two 4-simplices and every
edge link is a combinatorial 2-sphere is unchanged by every injective relabelling, with the orientation transported. -/
theorem craneYetter_relabel_of_edgeLinkSpheres (r : ℕ)
    (h : EdgeStarInvarianceOn r fun _ K => EdgeLinkSpheres K) (K : Complex4 V) {o : Finset V → ℤ}
    (ho : K.IsOrientation o) (hcl : ∀ t ∈ K.tets, #(K.star t) = 2) (hK : EdgeLinkSpheres K) {f : V → W}
    (hf : Set.InjOn f K.verts) :
    craneYetter r (K.relabel f hf) (transport K f o) = craneYetter r K o :=
  craneYetter_relabel_of_edgeStarsOn r (fun _ _ σ hK => hK.relabel σ.injective.injOn) h K ho hcl
    (fun _ _ hg => hK.relabel hg) hf

end links

end Lightlike.TV
