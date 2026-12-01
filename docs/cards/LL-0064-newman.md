# Statement card: Newman's theorem, PL homeomorphic complexes are stellar equivalent (LL-0064)

| | |
|---|---|
| Result | `Lightlike.PL.SComplex.StellarEquiv.of_plHomeomorphic`, entry LL-0064 (`main: true`, area PL, since 0.2.0) |
| File | `Lightlike/PL/Newman.lean`, line 31 |
| Source | W. B. R. Lickorish, *Simplicial moves on complexes and manifolds*, Geometry & Topology Monographs 2 (1999), arXiv:math/9911256, Theorem 4.5 (p. 311; proof pp. 311-312) |
| Card written | 1 Dec 2026, from the text of the paper (read: Definition 2.1, the definitions of subdivision, piecewise linear homeomorphism and starring on pp. 301-303, Lemmas 4.2 and 4.4, Theorem 4.5 and its whole proof, pp. 309-312) and the Lean files named below (the statements and definitions read, not the proof) |

## 1. The source theorem, word for word

> **Theorem 4.5** Two n–dimensional simplicial complexes are piecewise linearly homeomorphic if and only if they are stellar equivalent.

The statements it depends on, also verbatim (the PDF text extraction drops superscripts: `R^N` appears as `RN`):

> **Definition 2.1** A (finite) simplicial complex K is a finite collection of simplexes, contained (linearly) in some R^N, such that (1) B ∈ K and A ≤ B implies that A ∈ K, (2) A ∈ K and B ∈ K implies that A ∩ B is a face of both A and B. (p. 301)

> The notation A ≤ B will mean that a simplex A is a face of simplex B; the empty simplex ∅ is a face of every simplex. (p. 301)

> A simplicial isomorphism between two complexes is a bijection between their vertices that induces a bijection between their simplexes. The polyhedron |K| underlying the simplicial complex K is defined to be ∪A∈K A and K is called a triangulation of |K|. (pp. 301-302)

> A simplicial complex K′ is a subdivision of the simplicial complex K if |K′| = |K| and each simplex of K′ is contained linearly in some simplex of K. Two simplicial complexes K and L are piecewise linearly homeomorphic if they have subdivisions K′ and L′ that are simplicially isomorphic. […] (More generally, a piecewise linear map from K to L is a simplicial map from some subdivision of K to some subdivision of L.) (p. 302)

> Suppose that A is any simplex in a simplicial complex K. The operation (A, a), of starring K at a point a in the interior of A, is the operation that changes K to K′ by removing st (A, K) and replacing it with a ⋆ ∂A ⋆ lk (A, K). This is written K′ = (A, a)K […]. In the abstract setting a is just a vertex not in K. This type of operation is called a stellar subdivision, the inverse operation (A, a)^−1 that changes K′ to K is called a stellar weld. If simplicial complexes K1 and K2 are related by a sequence of starring operations (subdivisions or welds) and simplicial isomorphisms, they are called stellar equivalent, written K1 ∼ K2. (p. 303)

The proof of Theorem 4.5 begins: "Clearly, stellar equivalent complexes are piecewise linearly homeomorphic. Thus it is sufficient to prove that if αK is a simplicial subdivision of any n–dimensional simplicial complex K, then αK ∼ K." The rest is an induction on n and on the number r of slicings by affine hyperplanes, with Lemma 4.4 ("Let K be an n dimensional simplicial complex and let αK be a simplicial subdivision of K with the property that, for each simplex A in K, the subdivision αA is a stellar ball. Then αK ∼ K.") starting it, and a general-position choice of hyperplanes (p. 312) making the given subdivision αK a slice subdivision. The paper does not say whether a simplicial complex may be empty; by Definition 2.1 and the remark that ∅ is a face of every simplex, a complex has ∅ as a face exactly when it has a simplex.

## 2. The Lean statement, verbatim

```lean
theorem StellarEquiv.of_plHomeomorphic {K L : SComplex V} (h0 : ∅ ∈ K ↔ ∅ ∈ L)
    (h : PLHomeomorphic K L) : StellarEquiv K L
```

in `namespace Lightlike.PL.SComplex` with `variable {V : Type*} [DecidableEq V]`. Its docstring: "**Newman's theorem.** PL homeomorphic simplicial complexes are stellar equivalent (Lickorish, Theorem 4.5), where the two complexes either both contain the empty face or both do not."

The converse, the "clearly" half of Lickorish's proof, is a separate theorem in `Lightlike/PL/StellarHomeo.lean`, line 310:

```lean
theorem PLHomeomorphic.of_stellarEquivIn {K L : SComplex V} (h : StellarEquivIn K L) :
    PLHomeomorphic K L
```

No declaration states the "if and only if" in one piece.

## 3. Dictionary

| Lean | Meaning | Lickorish |
|---|---|---|
| `V`, `[DecidableEq V]` | the vertex type, with decidable equality | the vertices of an abstract simplicial complex |
| `SComplex V` | a structure: `faces : Finset (Finset V)` closed under subsets (`down`); the empty set is a face of every non-void complex | an abstract simplicial complex (Def 2.1, without the embedding in R^N) |
| `K.real` | `K.map (vertexEmb V)`: the vertices `v` sent to the basis vectors `single v 1` of `V →₀ ℝ` (`Lightlike/PL/Realisation.lean`, line 176) | a geometric realisation |
| `K.real.space` | the union of the convex hulls of the faces; its points are the nonnegative finitely supported `x : V →₀ ℝ` with `x.support ∈ K` and values summing to 1 (`mem_space_real`) | the polyhedron \|K\| |
| `IsGeom K` | every face affinely independent and two faces meet in the convex hull of their common vertices | Def 2.1 (1)-(2) |
| `IsSubdivision K' K` | `K'` and `K` geometric, `K'.space = K.space`, every simplex of `K'` lies in a simplex of `K` (`Realisation.lean`, line 95) | subdivision (p. 302) |
| `IsPLMap K f` | some subdivision `K'` of `K` has `f` agreeing with an affine map on every simplex of `K'` (line 119) | a piecewise linear map (p. 302), here affine on the pieces instead of simplicial |
| `IsPLHomeo K L f` | `f` is a PL map on `K`, `L` is geometric, and `f` is a bijection from `K.space` onto `L.space` (line 135) | a piecewise linear homeomorphism |
| `PLHomeomorphic K L` | some `f` is an `IsPLHomeo` from `K.real` to `L.real` (line 254) | piecewise linearly homeomorphic (p. 302) |
| `K.starAt A a` | faces of `K` not containing `A`, plus the cone from `a` over the faces `s` with `¬ A ⊆ s` and `A ∪ s ∈ K` (`Stellar.lean`, line 69) | (A, a)K |
| `StellarStep K L` | `L = K.starAt A a` with `A ∈ K` nonempty and `a ∉ K.verts` (line 403) | one starring |
| `StellarEquivIn K L` | `Relation.EqvGen StellarStep`: subdivisions and welds with new vertices in `V` (line 411) | stellar equivalent, without the isomorphism steps |
| `K.lift` | `K` with its vertices put into `V ⊕ ℕ` by `Sum.inl`: an unlimited supply of new vertices (`Complex.lean`, line 470) | none (Lickorish: "a is just a vertex not in K") |
| `StellarEquiv K L` | `StellarEquivIn K.lift L.lift` (line 416) | K ∼ L |
| `h0 : ∅ ∈ K ↔ ∅ ∈ L` | both complexes have a face, or both have none | not stated (see difference 3) |

## 4. Differences from the source

1. **One direction only** (kind: weaker, for this declaration; the other half is proved separately). Lickorish's Theorem 4.5 is an "if and only if". LL-0064 states only "PL homeomorphic implies stellar equivalent", the half the proof spends its length on. The other half is `PLHomeomorphic.of_stellarEquivIn` (stellar equivalence inside `V` implies PL homeomorphic); for `StellarEquiv`, which is measured after lifting, it is applied to the lifts and `PLHomeomorphic.lift`, as `PachnerPL.lean` does at line 40. No single declaration states the equivalence.
2. **No dimension hypothesis** (stronger; nothing to approve). Lickorish's complexes are both n-dimensional. The Lean statement has no `n`: it holds for any two complexes, and the dimension is not assumed equal. (Equal dimension is a consequence of PL homeomorphism; the Lean statement does not use it.)
3. **The empty face** (kind: convention). A complex with no faces at all (the void complex) and the complex whose only face is `∅` have the same underlying set, and Lean's `SComplex` allows both. Lickorish's complexes are collections of simplexes, and ∅ is a face of every simplex, so ∅ ∈ K exactly when K has a simplex; the n-dimensional complexes of the theorem always have ∅. Lean needs `h0` because the void complex and `{∅}` are PL homeomorphic but not stellar equivalent (`not_stellarEquiv_void_null`, `TestsNewman.lean`). `h0` is a hypothesis that Lickorish's setting satisfies automatically.
4. **Piecewise linear homeomorphism** (kind: representation). Lickorish: K and L have simplicially isomorphic subdivisions. Lean: some map, piecewise linear on the realisation of `K` (affine on every simplex of some subdivision), maps `|K|` bijectively onto `|L|`; the map is not required to be simplicial, and its inverse is not required to be piecewise linear. Lickorish's hypothesis implies Lean's: an isomorphism of subdivisions is a simplicial map, so affine on each simplex, and it is a bijection of the polyhedra. This implication is written out here from the two definitions; it is not a Lean theorem, so the card does not claim that the two relations coincide, only that the Lean hypothesis is the weaker one and the Lean theorem is therefore at least as strong on this point. Also: Lickorish's complexes are geometric complexes in some R^N, Lean's are abstract complexes realised by barycentric coordinates in `V →₀ ℝ`; a PL homeomorphism between two other realisations is transported through the canonical affine identification of the realisations, which is not a Lean theorem either.
5. **No isomorphism steps in stellar equivalence** (kind: representation). Lickorish's "stellar equivalent" allows simplicial isomorphisms among the moves; Lean's `StellarEquiv` has only subdivisions and welds, with new vertices from `V ⊕ ℕ`. Both complexes sit over the same vertex type `V`. The conclusion in Lean is therefore, on its face, a stronger relation than Lickorish's; whether a renaming of vertices is derivable inside it is not part of this theorem and is not checked here.
6. **Finite complexes.** Every `SComplex` has a finite set of faces. Lickorish's are finite too (Definition 2.1). `V` itself may be infinite.
7. **Proof shape.** Not a difference of statement. The file's header says every geometric subdivision is stellar equivalent to the complex it subdivides (`subdivStellar`), by induction on the dimension, and the catalogue note adds that a subdivision is cut out by finitely many affine functionals and the slicings of the two complexes are isomorphic (`stellarEquiv_of_cutting`); that outline matches Lickorish's induction on n and on the number of slicings. The proof itself was not read for this card, and the paper's general-position choice of hyperplanes (p. 312) was not compared with it.

## 5. Why each hypothesis is needed

- **`h : PLHomeomorphic K L`.** The statement is about PL homeomorphic complexes; without it `StellarEquiv` fails (stellar equivalence preserves the Euler characteristic, `not_plHomeomorphic_of_euler_ne`).
- **`h0`.** Needed, as shown by the void complex against `{∅}` (difference 3): both have empty underlying set, they are PL homeomorphic, and they are not stellar equivalent.
- **No `n`, no `Infinite V`.** The lifts to `V ⊕ ℕ` supply new vertices, so `V` need not have spare vertices; no dimension is assumed (difference 2).
- **`[DecidableEq V]`.** Needed to form `Finset (Finset V)` unions and filters in the definitions; no mathematical content.

## 6. Trust checks

- **Axioms.** MEASURED (1 Dec 2026, `lake env lean` on a file importing `Lightlike.PL.TestsNewman`, run in the main checkout at `ee7247e95` through the build queue): `#print axioms` on `StellarEquiv.of_plHomeomorphic`, `PLHomeomorphic.of_stellarEquivIn`, `not_stellarEquiv_void_null`, `stellarEquiv_edge_edgeSub` and `not_plHomeomorphic_boundary_simplex` all give `[propext, Classical.choice, Quot.sound]`. The repository's axiom audit covers every changed module.
- **Hypothesis `h0` is sharp.** `TestsNewman.lean` proves `not_stellarEquiv_void_null`: the void complex and the complex `{∅}` are geometric, one subdivides the other, and they are not stellar equivalent.
- **A known value.** `stellarEquiv_edge_edgeSub`: an edge and its subdivision at an inserted vertex, related by the explicit PL homeomorphism `starMap`, are stellar equivalent through `of_plHomeomorphic`.
- **A wrong input is rejected.** `not_plHomeomorphic_boundary_simplex`: the boundary of a triangle (Euler characteristic 0) and the triangle (Euler characteristic 1) are not PL homeomorphic, through `not_plHomeomorphic_of_euler_ne`, the contrapositive of the theorem plus invariance of the Euler characteristic.
- **Non-vacuity.** `TestsNewman.lean` also shows that a single point is geometric and contains the empty face, and `StellarEquiv` holds for a complex and itself.
- **Not done by this card.** The theorem is a main theorem of the PL area, not a comparator proof task; the card did not re-run the library build or the gate, and read the statements and definitions on the Lean side, not the proof of the theorem. It did not formalise the implication of difference 4, and it read no source for the equivalence of Lean's `PLHomeomorphic` with Lickorish's definition beyond the definitions on p. 302.

## 7. One question for the reviewer

Is Lean's `PLHomeomorphic` (a map piecewise linear and affine on the pieces, bijective onto the other polyhedron, with no condition on the inverse) the same relation as Lickorish's "isomorphic subdivisions", given that one direction is immediate (a simplicial isomorphism of subdivisions is such a map) and the other is the standard fact that a piecewise linear bijection of polyhedra has a piecewise linear inverse and induces isomorphic subdivisions, which the library does not formalise? If the answer is yes, difference 4 is a pure representation difference; if the library should state it, a theorem `PLHomeomorphic ↔ ∃ K' L', IsSubdivision K' K.real ∧ IsSubdivision L' L.real ∧ (K' ≅ L')` would close it.
