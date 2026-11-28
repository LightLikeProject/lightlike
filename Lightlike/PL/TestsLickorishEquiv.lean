import Lightlike.PL.LickorishEquiv
import Lightlike.PL.TestsVertexRelabel

/-!
# Trust checks for Lickorish's relation

* Non-vacuity: the boundary of the triangle on `Fin 4` and its relabelling by the transposition of
  `0` and `3` are related by one isomorphism step, and `pachner_lickorish` makes them PL homeomorphic.
* The empty-face hypotheses of `pachner_lickorish` are needed: the void complex (no faces) is
  vacuously a closed combinatorial manifold and is PL homeomorphic to `{∅}`, but it is not related to
  `{∅}` by Lickorish's relation (no bistellar move applies to it, and its relabellings are void).
-/

open Finset

namespace Lightlike.PL

open SComplex

/-- The transposition of `0` and `3` in `Fin 4`. -/
abbrev swap03 : Fin 4 → Fin 4 := Equiv.swap 0 3

example : LickorishEquiv triangle4 (triangle4.image swap03) := by
  refine Relation.EqvGen.rel _ _ (Or.inr ⟨Sum.map swap03 id, injOn_sumMap
    (fun _ _ _ _ h => (Equiv.swap 0 3).injective h), ?_⟩)
  rw [lift_image]

example : PLHomeomorphic triangle4 (triangle4.image swap03) := by
  have hK := isClosedCombManifold_triangle4
  have h₀ : (∅ : Finset (Fin 4)) ∈ triangle4 := by rw [mem_boundary]; decide
  refine (lickorishEquiv_iff_plHomeomorphic hK h₀ (image_mem_image h₀)).1 ?_
  refine Relation.EqvGen.rel _ _ (Or.inr ⟨Sum.map swap03 id, injOn_sumMap
    (fun _ _ _ _ h => (Equiv.swap 0 3).injective h), ?_⟩)
  rw [lift_image]

/-- The void complex on `ℕ`. -/
def lickVoid : SComplex ℕ := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _)⟩

lemma lickorishStep_void_iff {K L : SComplex (ℕ ⊕ ℕ)} (h : LickorishStep K L) :
    K.faces = ∅ ↔ L.faces = ∅ := by
  rcases h with h | ⟨f, -, rfl⟩
  · cases h with
    | @bistellar A B h =>
      refine iff_of_false (fun hK => ?_) (fun hL => ?_)
      · have := h.mem
        change _ ∈ K.faces at this
        rw [hK] at this; exact Finset.notMem_empty _ this
      · have hB : B ∈ K.bistellar A B h := by
          rw [mem_bistellar]
          exact .inr ⟨∅, Finset.ssubset_iff_subset_ne.2 ⟨empty_subset _, h.nonempty_left.ne_empty.symm⟩,
            by simp⟩
        change _ ∈ (K.bistellar A B h).faces at hB
        rw [hL] at hB; exact Finset.notMem_empty _ hB
  · change K.faces = ∅ ↔ K.faces.image _ = ∅
    rw [Finset.image_eq_empty]

/-- The empty-face hypotheses are needed: the void complex is a closed combinatorial manifold and
PL homeomorphic to `{∅}`, but not related to it by Lickorish's relation. -/
example : IsClosedCombManifold 1 lickVoid ∧ PLHomeomorphic lickVoid (simplex (∅ : Finset ℕ)) ∧
    ¬ LickorishEquiv lickVoid (simplex (∅ : Finset ℕ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    exfalso
    obtain ⟨s, hs, -⟩ := mem_verts.1 hv
  · refine ⟨id, ⟨lickVoid.real, IsSubdivision.refl (isGeom_real _), fun s hs => absurd hs (by
      change s ∉ (lickVoid.real).faces; exact Finset.notMem_empty _)⟩, isGeom_real _, ?_⟩
    have h1 : lickVoid.real.space = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false, mem_space_real]
      rintro ⟨-, h, -⟩; exact Finset.notMem_empty _ h
    have h2 : (simplex (∅ : Finset ℕ)).real.space = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false, mem_space_real, mem_simplex, subset_empty,
        Finsupp.support_eq_empty]
      rintro ⟨-, rfl, h⟩; simp at h
    rw [h1, h2]; exact Set.bijOn_empty _
  · intro h
    have key : ∀ K L : SComplex (ℕ ⊕ ℕ), Relation.EqvGen LickorishStep K L → (K.faces = ∅ ↔ L.faces = ∅) := by
      intro K L hKL
      induction hKL with
      | rel _ _ h => exact lickorishStep_void_iff h
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have := (key _ _ h).1 rfl
    have h0 : (∅ : Finset (ℕ ⊕ ℕ)) ∈ (simplex (∅ : Finset ℕ)).lift := mem_map.2 ⟨∅, by simp, by simp⟩
    change _ ∈ (simplex (∅ : Finset ℕ)).lift.faces at h0
    rw [this] at h0; exact Finset.notMem_empty _ h0

end Lightlike.PL
