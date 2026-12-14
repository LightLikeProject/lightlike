import Lightlike.Surfaces.Relabel
import Lightlike.PL.PachnerPL

/-!
# Classification of closed combinatorial surfaces up to PL homeomorphism

Two closed combinatorial surfaces are PL homeomorphic exactly when they have the same
orientability and Euler characteristic, and every closed surface is PL homeomorphic to exactly one
standard model, a sphere with handles or a connected sum of projective planes.

The statement composes `pachner_plHomeomorphic` (Pachner's theorem in PL form, for closed
combinatorial manifolds in every dimension) with the classification up to 2D bistellar moves of
`Lightlike/Surfaces/Classify.lean`. The moves need new vertices; a surface on any vertex type `V`
is first moved into `V ⊕ ℕ` (`IsSurface.mapTri`, `plHomeomorphic_mapTri`).

## Main results

* `plHomeomorphic_iff`: PL homeomorphic closed surfaces have the same orientability and Euler
  characteristic, and conversely.
* `exists_plHomeomorphic_stdModel`: a closed surface is PL homeomorphic to a standard model.
* `stdModel_eq_of_plHomeomorphic`: PL homeomorphic standard models are equal.
-/

open Finset Lightlike.PR Lightlike.PL Lightlike.PL.SComplex

namespace Lightlike.Surfaces

variable {V : Type*} [DecidableEq V]

lemma IsSurface.nonempty_vertices {L : Finset (Finset V)} (hS : IsSurface L) : Nonempty V := by
  obtain ⟨t, ht⟩ := hS.nonempty
  obtain ⟨x, hx⟩ : t.Nonempty := card_pos.1 (by rw [hS.card t ht]; norm_num)
  exact ⟨x⟩

/-- PL homeomorphic closed surfaces on an infinite vertex type have the same orientability and
Euler characteristic (`invariants_of_plHomeomorphic` drops the infinite vertex type). -/
theorem invariants_of_plHomeomorphic_of_infinite [Infinite V] {L L' : Finset (Finset V)}
    (hS : IsSurface L) (hS' : IsSurface L') (h : PLHomeomorphic (closure L) (closure L')) :
    (IsOrientable L ↔ IsOrientable L') ∧ euler2 L = euler2 L' := by
  have := hS.nonempty_vertices
  have h0 : (∅ : Finset V) ∈ closure L := by
    obtain ⟨t, ht⟩ := hS.nonempty
    exact mem_closure.2 ⟨t, ht, empty_subset _⟩
  have h0' : (∅ : Finset V) ∈ closure L' := by
    obtain ⟨t, ht⟩ := hS'.nonempty
    exact mem_closure.2 ⟨t, ht, empty_subset _⟩
  have hb := (pachner_plHomeomorphic hS.isClosedCombManifold h0 h0').1 h
  have hst := hb.stellarEquiv
  have hchain := eqvGen_move2_of_stellarEquiv hS hst hS'.card
  refine ⟨?_, ?_⟩
  · rw [← isOrientable_mapTri_iff (Function.Embedding.inl : V ↪ V ⊕ ℕ),
      ← isOrientable_mapTri_iff (Function.Embedding.inl : V ↪ V ⊕ ℕ)]
    exact isOrientable_iff_of_eqvGen hchain
  · have := euler2_eq_of_eqvGen hchain
    rwa [euler2_mapTri, euler2_mapTri] at this

/-- A standard model placed in `V` is PL homeomorphic to the model. -/
lemma plHomeomorphic_liftK {K : Finset (Finset ℕ)} (f : ℕ ↪ V) :
    PLHomeomorphic (closure K) (closure (liftK f K)) := by
  have : closure (liftK f K) = (closure K).map f := (map_closure K f).symm
  rw [this]
  exact PLHomeomorphic.map _ f

/-- Closed surfaces on an infinite vertex type with the same orientability and Euler characteristic
are PL homeomorphic (`plHomeomorphic_of_invariants` drops the infinite vertex type). -/
theorem plHomeomorphic_of_invariants_of_infinite [Infinite V] {L L' : Finset (Finset V)}
    (hS : IsSurface L) (hS' : IsSurface L') (ho : IsOrientable L ↔ IsOrientable L')
    (he : euler2 L = euler2 L') :
    PLHomeomorphic (closure L) (closure L') := by
  obtain ⟨b, n, f, h⟩ := classify hS
  have hoL : IsOrientable L ↔ b = true :=
    (isOrientable_iff_of_eqvGen h).trans (isOrientable_liftK_stdModel f b n)
  have heL : euler2 L = euler2 (stdModel b n) := by rw [euler2_eq_of_eqvGen h, euler2_liftK]
  obtain ⟨f', h'⟩ := (exists_eqvGen_stdModel_iff hS' b n).2 ⟨ho.symm.trans hoL, he ▸ heL⟩
  have e₁ : PLHomeomorphic (closure L) (closure (liftK f (stdModel b n))) :=
    PLHomeomorphic.of_stellarEquiv ((stellarEquiv_of_eqvGen_move2 h).2 hS.card)
  have e₂ : PLHomeomorphic (closure L') (closure (liftK f' (stdModel b n))) :=
    PLHomeomorphic.of_stellarEquiv ((stellarEquiv_of_eqvGen_move2 h').2 hS'.card)
  exact e₁.trans ((plHomeomorphic_liftK f).symm.trans ((plHomeomorphic_liftK f').trans e₂.symm))

/-- A closed surface on an infinite vertex type is PL homeomorphic to a standard model. -/
theorem exists_plHomeomorphic_stdModel_of_infinite [Infinite V] {L : Finset (Finset V)}
    (hS : IsSurface L) :
    ∃ (b : Bool) (n : ℕ), PLHomeomorphic (closure L) (closure (stdModel b n)) := by
  obtain ⟨b, n, f, h⟩ := classify hS
  exact ⟨b, n, (PLHomeomorphic.of_stellarEquiv ((stellarEquiv_of_eqvGen_move2 h).2 hS.card)).trans
    (plHomeomorphic_liftK f).symm⟩

/-! ## Any vertex type: transport to an infinite one -/

section Transport

variable {W : Type*} [DecidableEq W]

/-- Edge connectivity is carried along a vertex embedding. -/
lemma reflTransGen_map_edges (f : V ↪ W) {S : Finset (Finset V)} {u w : V}
    (h : Relation.ReflTransGen (fun p q => ({p, q} : Finset V) ∈ S) u w) :
    Relation.ReflTransGen (fun p q => ({p, q} : Finset W) ∈ S.image (Finset.map f)) (f u) (f w) :=
  h.lift f fun p q hpq => Finset.mem_image.2 ⟨{p, q}, hpq, by simp [Finset.map_insert]⟩

lemma isConnEdges_image_map (f : V ↪ W) {S : Finset (Finset V)} (h : IsConnEdges S) :
    IsConnEdges (S.image (Finset.map f)) := by
  intro u hu w hw
  have hv : verts2 (S.image (Finset.map f)) = (verts2 S).map f := verts2_mapTri f S
  rw [hv, Finset.mem_map] at hu hw
  obtain ⟨u, hu, rfl⟩ := hu
  obtain ⟨w, hw, rfl⟩ := hw
  exact reflTransGen_map_edges f (h u hu w hw)

lemma lk2_mapTri (f : V ↪ W) (L : Finset (Finset V)) (v : V) :
    lk2 (mapTri L f) (f v) = mapTri (lk2 L v) f := by
  ext e
  simp only [mem_lk2, mem_mapTri]
  constructor
  · rintro ⟨hv, t, ht, he⟩
    have hvt : v ∈ t := by
      have : f v ∈ t.map f := by rw [he]; exact mem_insert_self _ _
      simpa using this
    refine ⟨t.erase v, ⟨by simp, by rwa [insert_erase hvt]⟩, ?_⟩
    rw [Finset.map_erase, he, erase_insert hv]
  · rintro ⟨t, ⟨hv, ht⟩, rfl⟩
    exact ⟨by simpa using hv, insert v t, ht, by simp [Finset.map_insert]⟩

/-- **A closed surface stays a closed surface under a relabelling of its vertices.** -/
theorem IsSurface.mapTri (f : V ↪ W) {L : Finset (Finset V)} (hS : IsSurface L) :
    IsSurface (mapTri L f) where
  nonempty := hS.nonempty.image _
  card τ hτ := by
    obtain ⟨t, ht, rfl⟩ := mem_mapTri.1 hτ
    rw [card_map]; exact hS.card t ht
  closed e he := by
    rw [edges2_mapTri, Finset.mem_image] at he
    obtain ⟨e, he, rfl⟩ := he
    have : (Surfaces.mapTri L f).filter (e.map f ⊆ ·) =
        (L.filter (e ⊆ ·)).image (Finset.map f) := by
      ext s
      simp only [mem_filter, Finset.mem_image, Surfaces.mem_mapTri]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hs⟩
        exact ⟨t, ⟨ht, (map_subset_map).1 hs⟩, rfl⟩
      · rintro ⟨t, ⟨ht, hs⟩, rfl⟩
        exact ⟨⟨t, ht, rfl⟩, (map_subset_map).2 hs⟩
    rw [this, card_image_of_injective _ (map_injective f)]
    exact hS.closed e he
  link v hv := by
    rw [verts2_mapTri, Finset.mem_map] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    rw [lk2_mapTri]
    exact isConnEdges_image_map f (hS.link v hv)
  connected u hu w hw := by
    rw [verts2_mapTri, Finset.mem_map] at hu hw
    obtain ⟨u, hu, rfl⟩ := hu
    obtain ⟨w, hw, rfl⟩ := hw
    rw [edges2_mapTri]
    exact reflTransGen_map_edges f (hS.connected u hu w hw)

/-- A complex is PL homeomorphic to its relabelling. -/
lemma plHomeomorphic_mapTri (f : V ↪ W) (L : Finset (Finset V)) :
    PLHomeomorphic (closure L) (closure (mapTri L f)) := by
  rw [mapTri, ← map_closure]
  exact PLHomeomorphic.map _ f

end Transport

/-- **PL homeomorphic closed surfaces have the same orientability and Euler characteristic**, on
any vertex type. -/
theorem invariants_of_plHomeomorphic {L L' : Finset (Finset V)} (hS : IsSurface L)
    (hS' : IsSurface L') (h : PLHomeomorphic (closure L) (closure L')) :
    (IsOrientable L ↔ IsOrientable L') ∧ euler2 L = euler2 L' := by
  have := hS.nonempty_vertices
  let f : V ↪ V ⊕ ℕ := Function.Embedding.inl
  have key := invariants_of_plHomeomorphic_of_infinite (hS.mapTri f) (hS'.mapTri f)
    ((plHomeomorphic_mapTri f L).symm.trans (h.trans (plHomeomorphic_mapTri f L')))
  rwa [isOrientable_mapTri_iff, isOrientable_mapTri_iff, euler2_mapTri, euler2_mapTri] at key

/-- **Closed surfaces with the same orientability and Euler characteristic are PL homeomorphic**,
on any vertex type: the surfaces are moved into `V ⊕ ℕ`, where the moves find new vertices. -/
theorem plHomeomorphic_of_invariants {L L' : Finset (Finset V)} (hS : IsSurface L)
    (hS' : IsSurface L') (ho : IsOrientable L ↔ IsOrientable L') (he : euler2 L = euler2 L') :
    PLHomeomorphic (closure L) (closure L') := by
  have := hS.nonempty_vertices
  let f : V ↪ V ⊕ ℕ := Function.Embedding.inl
  have key := plHomeomorphic_of_invariants_of_infinite (hS.mapTri f) (hS'.mapTri f)
    (by rwa [isOrientable_mapTri_iff, isOrientable_mapTri_iff])
    (by rwa [euler2_mapTri, euler2_mapTri])
  exact (plHomeomorphic_mapTri f L).trans (key.trans (plHomeomorphic_mapTri f L').symm)

/-- **A closed surface is PL homeomorphic to a standard model**, on any vertex type. -/
theorem exists_plHomeomorphic_stdModel {L : Finset (Finset V)} (hS : IsSurface L) :
    ∃ (b : Bool) (n : ℕ), PLHomeomorphic (closure L) (closure (stdModel b n)) := by
  let f : V ↪ V ⊕ ℕ := Function.Embedding.inl
  obtain ⟨b, n, h⟩ := exists_plHomeomorphic_stdModel_of_infinite (hS.mapTri f)
  exact ⟨b, n, (plHomeomorphic_mapTri f L).trans h⟩

/-- **Classification of closed combinatorial surfaces up to PL homeomorphism.** Two closed
surfaces, on any vertex type, are PL homeomorphic exactly when they have the same
orientability and the same Euler characteristic.

**Differences from the cited sources.** The PL homeomorphism here is a PL bijection of the
realisations, not Lickorish's simplicial isomorphism of subdivisions, and the equivalence of the two
definitions is not formalised; the moves of a chain need new vertices, so the proof first moves the
surfaces into `V ⊕ ℕ` (`plHomeomorphic_mapTri`); the proof composes the PL form of Pachner's
theorem with the classification
by moves of the surface API, and is not Moise's. Lickorish, Theorem 5.9, has not been compared with
the statement word for word, and the theorem number of the Moise chapter on the classification of
compact connected 2-manifolds has not been verified (only the chapter is located). The comparison
with the cited sources is pending. -/
theorem plHomeomorphic_iff {L L' : Finset (Finset V)} (hS : IsSurface L)
    (hS' : IsSurface L') :
    PLHomeomorphic (closure L) (closure L') ↔
      (IsOrientable L ↔ IsOrientable L') ∧ euler2 L = euler2 L' :=
  ⟨invariants_of_plHomeomorphic hS hS', fun ⟨ho, he⟩ => plHomeomorphic_of_invariants hS hS' ho he⟩

/-- **PL homeomorphic standard models are equal.** -/
theorem stdModel_eq_of_plHomeomorphic {b b' : Bool} {n n' : ℕ}
    (h : PLHomeomorphic (closure (stdModel b n)) (closure (stdModel b' n'))) :
    b = b' ∧ n = n' := by
  have hS : IsSurface (stdModel b n) := by
    simpa [liftK_refl] using isSurface_liftK_stdModel (Function.Embedding.refl ℕ) b n
  have hS' : IsSurface (stdModel b' n') := by
    simpa [liftK_refl] using isSurface_liftK_stdModel (Function.Embedding.refl ℕ) b' n'
  obtain ⟨ho, he⟩ := invariants_of_plHomeomorphic hS hS' h
  have o₁ := isOrientable_liftK_stdModel (Function.Embedding.refl ℕ) b n
  have o₂ := isOrientable_liftK_stdModel (Function.Embedding.refl ℕ) b' n'
  simp only [liftK_refl] at o₁ o₂
  exact stdModel_eq_of_inv ((o₁.symm.trans ho).trans o₂) he

/-- **Every closed surface is PL homeomorphic to exactly one standard model.** -/
theorem existsUnique_plHomeomorphic_stdModel {L : Finset (Finset V)}
    (hS : IsSurface L) :
    ∃! p : Bool × ℕ, PLHomeomorphic (closure L) (closure (stdModel p.1 p.2)) := by
  obtain ⟨b, n, h⟩ := exists_plHomeomorphic_stdModel hS
  refine ⟨(b, n), h, fun q hq => ?_⟩
  obtain ⟨hb, hn⟩ := stdModel_eq_of_plHomeomorphic (h.symm.trans hq)
  exact Prod.ext hb.symm hn.symm

end Lightlike.Surfaces
