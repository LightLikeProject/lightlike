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
    (hne : A.Nonempty) (hsph : ∃ D₁ : Finset V, StellarEquivIn (K.link A) (boundary D₁)) {a : V}
    (ha : a ∉ K.verts) : BistellarEquivIn K (K.starAt A a) := by
  sorry

/-- **Lickorish's Corollary 5.8 for manifolds with boundary**: for a combinatorial `n`-manifold `K`,
closed or with boundary, every face `A` of `K` outside the boundary `K.bd` and a vertex `a` not in
`K`, the stellar subdivision `(A, a) K` is a composite of bistellar moves from `K` (inside an infinite
vertex type). No shellability of `lk(A, K)` is assumed. -/
theorem bistellarEquivIn_starAt_of_notMem_bd [Infinite V] {n : ℕ} {K : SComplex V}
    (hK : IsMfdIn true n K) {A : Finset V} (hA : A ∈ K) (hint : A ∉ K.bd) {a : V}
    (ha : a ∉ K.verts) : BistellarEquivIn K (K.starAt A a) := by
  sorry

end SComplex

end Lightlike.PL
