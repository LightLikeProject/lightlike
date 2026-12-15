import Lightlike.PL.PachnerMain
import Lightlike.PL.Boundary

/-!
# Stellar moves at interior faces of manifolds with boundary are bistellar

Lickorish (*Simplicial moves on complexes and manifolds*, 1999), Corollary 5.8: for a combinatorial
`n`-manifold `M`, a face `A ∈ M − ∂M` whose link is shellable and a vertex `a` not in `M`,
`M ≈ (A, a) M` (bistellar equivalence, Definition 5.6).

Here `M` is any combinatorial `n`-manifold, closed or with boundary (`IsMfdIn true n M`), `A` any face
of `M` outside its boundary `M.bd` (the faces lying in a face whose link is a PL ball, Lickorish §3),
and no shellability hypothesis is made: the stellar subdivision `(A, a) M` is reached from `M` by
bistellar moves alone, without simplicial isomorphisms. The proof is that of the closed case
`bistellarEquivIn_starAt`: the link of an interior face is a PL sphere (`IsMfdIn.mem_bd_iff`), and the
exchange machinery only uses the link of `A`.

## Main results

* `bistellarEquivIn_starAt_of_link`: a stellar move at a face whose link is a PL sphere is a
  composite of bistellar moves (no manifold hypothesis).
* `bistellarEquivIn_starAt_of_notMem_bd`: Corollary 5.8 for every interior face of a combinatorial
  manifold with boundary.
-/

open Finset

namespace Lightlike.PL

namespace SComplex

variable {V : Type*} [DecidableEq V]

/-- **A stellar move at a face with a PL-sphere link is a composite of bistellar moves** (inside an
infinite vertex type): no manifold hypothesis on `K`, only that `lk(A, K)` is stellar equivalent to
the boundary of a simplex. -/
theorem bistellarEquivIn_starAt_of_link [Infinite V] {K : SComplex V} {A : Finset V} (hA : A ∈ K)
    (hne : A.Nonempty) (hsph : ∃ D₁ : Finset V, D₁.Nonempty ∧ StellarEquivIn (K.link A) (boundary D₁))
    {a : V} (ha : a ∉ K.verts) : BistellarEquivIn K (K.starAt A a) := by
  obtain ⟨D₁, -, hsph⟩ := hsph
  have h := isExch_starAt hA hne ha
  have he : (stdJoin ([] : List (Finset V))).join (K.link A) = K.link A := simplex_empty_join _
  have h' : IsExch K A {a} ((stdJoin ([] : List (Finset V))).join (K.link A)) := by
    rw [he]; exact h
  have hL : Disjoint (K.link A).verts (A ∪ {a} ∪ suppList ([] : List (Finset V))) := by
    simp only [suppList, union_empty]
    exact disjoint_union_right.2 ⟨(disjoint_verts_link K A).symm,
      disjoint_singleton_right.2 fun h'' => ha (verts_link_subset K A h'')⟩
  obtain ⟨D₂, r, hD₂, hch⟩ := exists_chain_of_stellarEquivIn_boundary hsph hL
  have := exchStmt #D₂ r [] (K.link A) K A {a} D₂ trivial rfl (by simp [suppList]) hch h'
  rwa [exch_congr rfl he h' h, exch_eq_starAt hA hne ha] at this

/-- **Lickorish's Corollary 5.8 for manifolds with boundary**: for a combinatorial `n`-manifold `K`,
closed or with boundary, every face `A` of `K` outside the boundary `K.bd` and a vertex `a` not in
`K`, the stellar subdivision `(A, a) K` is a composite of bistellar moves from `K` (inside an infinite
vertex type). No shellability of `lk(A, K)` is assumed. -/
theorem bistellarEquivIn_starAt_of_notMem_bd [Infinite V] {n : ℕ} {K : SComplex V}
    (hK : IsMfdIn true n K) {A : Finset V} (hA : A ∈ K) (hint : A ∉ K.bd) {a : V}
    (ha : a ∉ K.verts) : BistellarEquivIn K (K.starAt A a) := by
  classical
  have hne : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with rfl | h
    · exact absurd (mem_bd.2 ⟨hA, .inl rfl⟩) hint
    · exact h
  obtain ⟨m, hm, hSB⟩ := (isMfdIn_main true n).1 K hK A hA hne
  have hn : ¬ IsBallIn (K.link A) := fun h => hint ((hK.mem_bd_iff hA hne).2 h)
  rcases hSB.isSB_false_of_not_isBallIn hn with ⟨D₁, hD₁, hsph⟩ | ⟨hb, -⟩
  · exact bistellarEquivIn_starAt_of_link hA hne ⟨D₁, card_pos.1 (by omega), hsph⟩ ha
  · exact absurd hb (by decide)

/-! ### Non-vacuity -/

/-- Two triangles `{0,1,2}`, `{1,2,3}` glued along the edge `{1,2}`: the stellar subdivision of the
triangle `{0,1,3}` at its edge `{0,3}` with apex `2`. -/
def twoTriangles : SComplex ℕ := (simplex {0, 1, 3}).starAt {0, 3} 2

lemma isMfdIn_twoTriangles : IsMfdIn true 2 twoTriangles :=
  (isMfdIn_main true 2).2 _ (.inr ⟨rfl, {0, 1, 3}, by decide,
    (Relation.EqvGen.rel _ _ (StellarStep.starAt (by decide) (by decide) (by decide))).symm⟩)

/-- **Non-vacuity at an interior face that is not a top face**: the edge `{1,2}` of
`twoTriangles` is not in its boundary (its link `{0}, {3}` is a PL `0`-sphere), so
`bistellarEquivIn_starAt_of_notMem_bd` applies; the boundary of `twoTriangles` is nonempty, the edge
`{0,1}` lies in it (control: the theorem does not apply there). -/
theorem bistellarEquivIn_starAt_of_notMem_bd_nonvacuous :
    ({1, 2} : Finset ℕ) ∉ twoTriangles.bd ∧ ({0, 1} : Finset ℕ) ∈ twoTriangles.bd ∧
      BistellarEquivIn twoTriangles (twoTriangles.starAt {1, 2} 4) := by
  have hK := isMfdIn_twoTriangles
  have hlk : twoTriangles.link {1, 2} = boundary {0, 3} := SComplex.ext (by decide)
  have hlk' : twoTriangles.link {0, 1} = simplex {2} := SComplex.ext (by decide)
  have h12 : ({1, 2} : Finset ℕ) ∉ twoTriangles.bd := by
    rw [hK.mem_bd_iff (by decide) (by decide), hlk]
    exact IsSB.not_isBallIn (m := 1) (by decide) (Relation.EqvGen.refl _)
  refine ⟨h12, ?_, bistellarEquivIn_starAt_of_notMem_bd hK (by decide) h12 (by decide)⟩
  rw [hK.mem_bd_iff (by decide) (by decide), hlk']
  exact ⟨0, {2}, by decide, Relation.EqvGen.refl _⟩

/-- **Non-vacuity at a top face** (Lickorish's Lemma 5.7 with one simplex): the triangle `{0,1,2}` is
an interior face of itself. -/
theorem bistellarEquivIn_starAt_simplex_top :
    BistellarEquivIn (simplex ({0, 1, 2} : Finset ℕ)) ((simplex {0, 1, 2}).starAt {0, 1, 2} 3) := by
  have hK : IsMfdIn true 2 (simplex ({0, 1, 2} : Finset ℕ)) :=
    (isMfdIn_main true 2).2 _ (.inr ⟨rfl, {0, 1, 2}, by decide, Relation.EqvGen.refl _⟩)
  have hlk : (simplex ({0, 1, 2} : Finset ℕ)).link {0, 1, 2} = boundary {5} := SComplex.ext (by decide)
  refine bistellarEquivIn_starAt_of_notMem_bd hK (by decide) ?_ (by decide)
  rw [hK.mem_bd_iff (by decide) (by decide), hlk]
  exact IsSB.not_isBallIn (m := 0) (by decide) (Relation.EqvGen.refl _)

end SComplex

end Lightlike.PL
