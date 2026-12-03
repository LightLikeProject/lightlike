import Lightlike.PonzanoRegge.Manifold
import Lightlike.TuraevViro.CraneYetterEdgeStar

/-!
# Complexes whose edge links are 2-spheres

The class of complexes on which the local identity of the edge stars is expected: every edge `{a, b}` of a 4-simplex has
as link (the triangles `s \ {a, b}` of the 4-simplices `s` through it) a combinatorial 2-sphere `IsSphere2` of
`PonzanoRegge/` (reached from the boundary of a tetrahedron by 2-dimensional bistellar moves; by `isSphere2_iff` the
PL 2-spheres). This is the edge part of the definition of a combinatorial 4-manifold. The class is closed under
permutations of the vertices (`edgeLinkSpheres_relabel_perm`): the bistellar moves, hence the combinatorial 2-spheres,
are carried along by every equivalence of the vertices (`Move2.map_equiv`, `IsSphere2.map_equiv`). Ordering
independence on this class then follows from the local identity of its edge stars
(`craneYetter_relabel_of_edgeLinkSpheres`); that identity is not proved here.
-/

open Finset Lightlike.FourD Complex4

namespace Lightlike.TV

section transport

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The image of a family of vertex sets under an equivalence of the vertices. -/
def mapTris (e : V ≃ W) (L : Finset (Finset V)) : Finset (Finset W) := L.image (Finset.image e)

omit [DecidableEq V] in
/-- The image under an equivalence is injective on vertex sets. -/
lemma image_equiv_injective (e : V ≃ W) : Function.Injective (Finset.image e) :=
  Finset.image_injective e.injective

/-- The image of an inserted vertex set. -/
lemma mapTris_insert (e : V ≃ W) (τ : Finset V) (L : Finset (Finset V)) :
    mapTris e (insert τ L) = insert (τ.image e) (mapTris e L) := by
  simp [mapTris, image_insert]

/-- The image of an erased vertex set. -/
lemma mapTris_erase (e : V ≃ W) (τ : Finset V) (L : Finset (Finset V)) :
    mapTris e (L.erase τ) = (mapTris e L).erase (τ.image e) := by
  rw [mapTris, image_erase (image_equiv_injective e), mapTris]

omit [DecidableEq V] in
/-- Membership in the image. -/
lemma mem_mapTris (e : V ≃ W) {τ : Finset V} {L : Finset (Finset V)} :
    τ.image e ∈ mapTris e L ↔ τ ∈ L := by
  rw [mapTris, mem_image]
  exact ⟨fun ⟨σ, hσ, h⟩ => image_equiv_injective e h ▸ hσ, fun h => ⟨τ, h, rfl⟩⟩

/-- The vertices of the image. -/
lemma verts2_mapTris (e : V ≃ W) (L : Finset (Finset V)) (x : V) :
    e x ∈ Lightlike.PR.verts2 (mapTris e L) ↔ x ∈ Lightlike.PR.verts2 L := by
  simp only [Lightlike.PR.mem_verts2, mapTris, mem_image]
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, hx⟩
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hx
    exact ⟨σ, hσ, e.injective hyx ▸ hy⟩
  · rintro ⟨σ, hσ, hx⟩
    exact ⟨_, ⟨σ, hσ, rfl⟩, mem_image_of_mem e hx⟩

/-- The image of a triangle. -/
lemma image_triple (e : V ≃ W) (a b c : V) : ({a, b, c} : Finset V).image e = {e a, e b, e c} := by
  simp [image_insert]

/-- The image of an edge. -/
lemma image_pair (e : V ≃ W) (a b : V) : ({a, b} : Finset V).image e = {e a, e b} := by
  simp [image_insert]

/-- An edge of the image lies in an image triangle iff the edge lies in the triangle. -/
lemma pair_subset_image (e : V ≃ W) (a b : V) (σ : Finset V) :
    ({e a, e b} : Finset W) ⊆ σ.image e ↔ ({a, b} : Finset V) ⊆ σ := by
  rw [← image_pair, image_subset_image_iff e.injective]

/-- **A bistellar move is carried along by an equivalence of the vertices.** -/
theorem Move2.map_equiv (e : V ≃ W) {L L' : Finset (Finset V)} (h : Lightlike.PR.Move2 L L') :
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

/-- **A combinatorial 2-sphere is carried along by an equivalence of the vertices.** -/
theorem IsSphere2.map_equiv (e : V ≃ W) {L : Finset (Finset V)} (h : Lightlike.PR.IsSphere2 L) :
    Lightlike.PR.IsSphere2 (mapTris e L) := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hchain⟩ := h
  have key : ∀ {L₁ L₂ : Finset (Finset V)}, Relation.EqvGen Lightlike.PR.Move2 L₁ L₂ →
      Relation.EqvGen Lightlike.PR.Move2 (mapTris e L₁) (mapTris e L₂) := by
    intro L₁ L₂ h
    induction h with
    | rel _ _ hm => exact .rel _ _ (Move2.map_equiv e hm)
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

section links

variable {V : Type*} [LinearOrder V]

/-- **The link of the edge `{a, b}`**: the triangles `s \ {a, b}` of the 4-simplices `s` through `a` and `b`. -/
def edgeLink (K : Complex4 V) (a b : V) : Finset (Finset V) :=
  (K.simps.filter (fun s => a ∈ s ∧ b ∈ s)).image (fun s => (s.erase a).erase b)

/-- **Every edge link is a combinatorial 2-sphere.** -/
def EdgeLinkSpheres (K : Complex4 V) : Prop :=
  ∀ s ∈ K.simps, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Lightlike.PR.IsSphere2 (edgeLink K a b)

/-- The link of an edge of a relabelled complex, for an equivalence of the vertices. -/
lemma edgeLink_relabel_equiv {n : ℕ} (K : Complex4 (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1))) (a b : Fin (n + 1)) :
    edgeLink (K.relabel σ σ.injective.injOn) (σ a) (σ b) = mapTris σ (edgeLink K a b) := by
  unfold edgeLink mapTris
  rw [show (K.relabel σ σ.injective.injOn).simps = K.simps.image (Finset.image σ) from rfl, filter_image, image_image,
    image_image]
  have hp : ∀ s : Finset (Fin (n + 1)), (σ a ∈ s.image σ ∧ σ b ∈ s.image σ) ↔ (a ∈ s ∧ b ∈ s) := fun s => by
    simp only [mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  simp only [Function.comp_def, hp]
  refine image_congr fun s _ => ?_
  rw [image_erase σ.injective, image_erase σ.injective]

/-- **The class of complexes whose edge links are 2-spheres is closed under permutations of the vertices.** -/
theorem edgeLinkSpheres_relabel_perm {n : ℕ} (K : Complex4 (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (h : EdgeLinkSpheres K) : EdgeLinkSpheres (K.relabel σ σ.injective.injOn) := by
  intro s' hs' a' ha' b' hb' hab'
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
  obtain ⟨a, ha, rfl⟩ := mem_image.1 ha'
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hb'
  rw [edgeLink_relabel_equiv]
  exact IsSphere2.map_equiv σ (h s hs a ha b hb fun hab => hab' (hab ▸ rfl))

/-- **Ordering independence for complexes whose edge links are 2-spheres, from their edge stars**: if the local sum of
every edge star is unchanged by the transposition of its two values on the complexes whose edge links are combinatorial
2-spheres, then the state sum of an oriented complex in which every tetrahedron lies in exactly two 4-simplices, and whose
relabellings onto `Fin (m + 1)` have 2-spheres as edge links, is unchanged by every injective relabelling, with the
orientation transported. -/
theorem craneYetter_relabel_of_edgeLinkSpheres (r : ℕ)
    (h : EdgeStarInvarianceOn r fun _ K => EdgeLinkSpheres K) {W : Type*} [LinearOrder W] (K : Complex4 V)
    {o : Finset V → ℤ} (ho : K.IsOrientation o) (hcl : ∀ t ∈ K.tets, #(K.star t) = 2)
    (hK : ∀ m (g : V → Fin (m + 1)) (hg : Set.InjOn g K.verts), EdgeLinkSpheres (K.relabel g hg)) {f : V → W}
    (hf : Set.InjOn f K.verts) :
    craneYetter r (K.relabel f hf) (transport K f o) = craneYetter r K o :=
  craneYetter_relabel_of_edgeStarsOn r (fun _ K σ hK => edgeLinkSpheres_relabel_perm K σ hK) h K ho hcl hK hf

end links

end Lightlike.TV
