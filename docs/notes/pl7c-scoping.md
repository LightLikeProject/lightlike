# PL7c scoping: is the statement right, and how big is it?

**PL7c as stated: needs restating.** As written (`PachnerForwardHyp` for triangulations of one closed
combinatorial 3-manifold on `Complex3`, with no condition on the vertex type) it is **false** for a
finite vertex type (MEASURED, §1.3). With the vertex type infinite (or the common complex taken over
`V ⊕ ℕ`) it is **unknown**: the source paper gives common *stellar* subdivisions, and turning them
into a common *forward* descendant needs two lemmas about forward moves that no source proves and
the library does not have (§1.4). The milestone's route ("Theorems 1.1 and 1.3 with PL7a's p4") is
therefore incomplete, not just long.

Scope of this note: a read-and-report scoping of milestone PL7c (issue 436), 28 Nov 2026. Nothing in
the library, the task files or the catalogue is changed by it.

Tags: MEASURED = computed or checked (Lean declaration on `main` 9e332f621, or the computation in the
appendix); PROXY = inferred from reading, with the reasoning given; unverified = not checked.

## Inputs read

- K. Adiprasito and I. Pak, *All triangulations have a common stellar subdivision*,
  arXiv:2404.05930v2 (23 Apr 2024): read in full, §§1–7 and the references (14 pages, text extracted
  from the PDF; the figures were not visible in the extraction). The accepted journal version was not
  available; a later author copy linked from a web search returned "not found". Every statement
  about "the paper" below is about v2.
- `docs/tasks/tasks.yaml` (T-PL7c, its two checks), the PL7c row in `docs/tasks/milestones.md`,
  `docs/tasks/checklists.yaml` (PL7a's p4).
- `Lightlike/PonzanoRegge/TriangulationIndependence/{Main,Moves,StellarForward,StellarEdge,Relabel}.lean`,
  `Lightlike/PonzanoRegge/Amplitude.lean` (`IsMove23`, `move23`), `Move14.lean` (`IsMove14`, `move14`).
- LL-0522 and LL-0591 in `docs/results.yaml`.
- `Lightlike/PL/`: `Realisation`, `CommonSub`, `Carrier`, `CellGeom`, `CellPolytope`, `DerivedGeom`,
  `Convex`, `Newman`, `StellarHomeo`, `SliceStellar`, `SliceSubdiv`, `Slicing`, `Starring`,
  `RealGeom`, `RadialCell`, `RadialSphere`, `RadialGauge`, `Barycentric`, `PachnerMoves` (module
  docstrings and the statements named below).

## What PL7c asks

`PachnerForwardHyp Same := ∀ K K', Same K K' → CommonForward K K'` (`Main.lean`), where
`CommonForward K K'` means that both reach one `K'' : Complex3 V` by chains of 2-3 and 1-4 moves
(`ForwardMoves`). PL7c is done when it is proven for `Same` = "triangulate one closed combinatorial
3-manifold", so that LL-0522 (`triangulation_independence_of_pachner`, conditional) holds without the
hypothesis. MEASURED: no relation `Same` of this kind (a `PLSame`) is defined on `main`; the milestone
leaves it to be fixed. Below, `Same K K'` means `IsCombManifold K`, `K.tets.Nonempty` and
`PLHomeomorphic (ofComplex3 K) (ofComplex3 K')`.

Two facts frame everything (both MEASURED, Lean on `main`):

- Forward moves never delete an edge: `ForwardStep.edges_subset`, `ForwardMoves.edges_subset`
  (`StellarForward.lean`). So a common forward descendant of `K` and `K'` contains every edge of
  both, **with their labels**.
- Forward moves never rename or delete a vertex. A 1-4 move needs a label not used by the complex
  (`IsMove14.fresh`).

## 1. Is the statement right?

### 1.1 The paper's result

Theorem 1.1 (§1, proof in §5.3): every two triangulations of a geometric complex in `ℝ^d` have a
common stellar subdivision. A stellar subdivision at a point `z` replaces every face containing `z`
by the cone from `z` over its boundary (§1, §2). Theorem 1.3 (§1, proof in §6): every two PL
homeomorphic simplicial complexes have *combinatorially isomorphic* stellar subdivisions. Only
subdivisions are used, never their inverses (welds).

In dimension 3 the face carrying `z` is a vertex, an edge, a triangle or a tetrahedron (PROXY:
carriers of points of a 3-complex). Starring at a vertex changes nothing geometrically; abstractly
(`SComplex.starAt K {v} a`) it renames `v` to `a`.

### 1.2 One stellar subdivision, case by case

| Starring at | As forward moves? | Status |
|---|---|---|
| a tetrahedron | **yes**, one 1-4 move | proved, MEASURED: `Lightlike.PR.ofComplex3_move14_eq_starAt` (`StellarForward.lean`) |
| a triangle (in exactly two tetrahedra, as in a closed 3-manifold) | **yes**, a 1-4 move and then one 2-3 move | proved, MEASURED: `Lightlike.PR.ForwardMoves.exists_starAt_triangle` |
| an edge | **no**: starring at an edge deletes it, and forward moves keep every edge | proved false, MEASURED: `Lightlike.PR.not_forwardMoves_starAt_edge` |
| an edge, common descendant | **yes**: for an edge `AB` of degree `n` with link cycle `c₀ … c_{n-1}` and a fresh apex `a`, `K` reaches `M` by one 1-4 move and `n - 2` 2-3 moves, and the star reaches `M` by one 2-3 move (on `{a, c_{n-1}, c₀}` with apexes `A`, `B`) | proved, MEASURED: `Lightlike.PR.commonForward_starAt_edge` (`StellarEdge.lean`), non-vacuity `commonForward_starAt_edge_bdry4` |
| a vertex | a renaming of one vertex, not a forward move | it is absorbed by the isomorphism in Theorem 1.3; see 1.4 (G2) |

All four statements are in the library; none is in the paper, which never mentions Pachner or
bistellar moves except in §7.4 and §7.6. Literature (one extended search, 28 Nov 2026, for forward-only
Pachner moves or a common descendant under 2-3 and 1-4 moves): **no source found**. The results found
(Pachner-graph and simplification papers, the connectivity of triangulations under 1-4, 2-3, 3-2 and
4-1 moves, and under 2-3 and 3-2 moves for one-vertex triangulations) all use the inverse moves. So
"known in the literature" applies to none of the cases. The tetrahedron and triangle cases are
elementary; the edge case is the library's own.

The milestone's second check ("an edge subdivision is not itself a forward descendant") is
`not_forwardMoves_starAt_edge`, already on `main`.

### 1.3 Finite vertex types: the statement is false

MEASURED (appendix, exhaustive search): `V = Fin 7`, `K = C₃ ⋆ C₄`, the join of a 3-cycle `{0,1,2}`
and a 4-cycle `{3,4,5,6}`: 12 tetrahedra, 19 edges, every vertex link a 2-sphere (MEASURED), a
join of two circles, hence a triangulation of `S³` (PROXY). All 7 labels are used, so no 1-4 move applies, and 2-3 moves add edges, so they terminate. `K`
has 12 one-step 2-3 descendants; **in 42 of the 66 pairs, the two descendants have disjoint sets of
forward descendants.** One example: the 2-3 move on `{0,2,5}` (new edge `46`) and the one on
`{0,2,4}` (new edge `35`). Both descendants are bistellar equivalent to `K`, hence PL homeomorphic to
each other (PROXY: a 2-3 move is a bistellar move, so `BistellarEquiv.stellarEquiv` and
`PLHomeomorphic.of_stellarEquiv` apply to the lifted complexes). So `PachnerForwardHyp Same` is false over
`Fin 7`. The other 24 pairs do share a descendant, which shows the search can find one (control).

With fresh labels the same pair is joined (MEASURED, bounded search, fresh vertices compared up to
renaming): no common descendant within 2 or 3 moves per side, and **2 common descendants within 4
moves per side using at most 2 fresh vertices**. So the obstruction is the lack of labels, and the
statement has to be made for an infinite vertex type, or with the common complex over `V ⊕ ℕ`
(PL7a's plan does the latter for the amplitude). **This is a narrower range than the milestone text**
(not all `V`). For the amplitude it costs nothing, since `ampValues_subset_mapComplex3`
(`Relabel.lean`) carries values along `V ↪ V ⊕ ℕ`. It is a change of the milestone's statement all
the same, and needs the maintainers' decision.

### 1.4 Infinite vertex types: unknown, and what is missing

Theorem 1.3 and 1.2 give, for `Same K K'`, chains of single stellar subdivisions `K ◁ ⋯ ◁ R` and
`K' ◁ ⋯ ◁ R'` with `R'` a relabelling of `R`, each step having a common forward descendant. Getting
from there to `CommonForward K K'` needs (PROXY, the argument is spelled out below):

- **(G1) Forward confluence.** If `X` is a closed combinatorial 3-manifold (infinite `V`),
  `ForwardMoves X Y₁` and `ForwardMoves X Y₂`, then `CommonForward Y₁ Y₂`. **Open.** No source found
  (search above). The library's PL7a plan records a bounded measurement: on the suspended octahedron,
  208 of 1128 pairs of one-step moves are not joined within 2 steps per side. That is evidence of
  non-local joins, not a counterexample. Forward moves do not terminate, so local confluence would
  not suffice anyway (Newman's lemma needs termination); a decreasing-diagram argument would be
  needed. §1.3 shows G1 is false over a finite type.
- **(G2) Renaming.** For `X` a closed combinatorial 3-manifold and `φ` a relabelling injective on its
  vertices, `CommonForward X (φ X)`. **Open.** PL7a's plan reduces it to splitting a vertex link into
  two tree-shellable discs, which forces a Hamiltonian cycle in that link, and then to reaching, by
  forward moves, a link vertex adjacent to all other link vertices. It found no measure that
  terminates.

With G1, starring chains compose: if `K →F M` and `S →F M`, and `S ◁ S'` with `S →F N` and `S' →F N`
(1.2), then G1 at `S` joins `M` and `N` in some `Z`, and `K →F Z` and `S' →F Z`. With G1 and G2 the two
sides meet: `K →F M₁ ←F R`, `R →F M₂ ←F R'` (G2), `R' →F M₃ ←F K'`, and two uses of G1 at `R` and
`R'` plus one at `M₂` give one complex reached by both `K` and `K'`. So, PROXY:

> Theorem 1.3 (for Lightlike's complexes) + 1.2 + G1 + G2 ⟹ `PachnerForwardHyp Same` over an infinite
> vertex type.

Neither G1 nor G2 follows from the paper; the paper does not discuss moves of this kind. **The forward
form does not follow from the paper.**

### 1.5 The strongest statements the paper does support

Both are **weaker than PL7c**, and are listed so that a restatement can be weighed. Neither is
proposed as the answer to question 1.

- **(W1) Stellar Pachner for `Complex3`, without welds.** For `Same K K'` (infinite `V`), there are
  chains of stellar subdivisions (`StellarStep.starAt` only) from `ofComplex3 K` to `R` and from
  `ofComplex3 K'` to `R'`, and `R'` is a relabelling of `R` (`IsRelabelling`, `VertexRelabel.lean`).
  This is Theorem 1.3 for the library's complexes. It is stronger than Newman's theorem on `main`
  (`StellarEquiv.of_plHomeomorphic`, which allows welds), and weaker than PL7c because it is not a
  forward statement.
- **(W2) A zigzag of common forward descendants.** With 1.2: `K = Z₀, Z₁, …, Z_m = R` with
  `CommonForward Z_j Z_{j+1}` for each `j`, the same from `K'` to `R'`, and `R' = φ R`. For the
  amplitude this gives `ampValues Z_j ⊆ ampValues M_j ⊇ ampValues Z_{j+1}`: alternating inclusions,
  not one complex realising the values of both ends. It is weaker than PL7c by exactly G1 and G2.

The plain, non-forward form is already proved: Newman's theorem with `pachner3` (`PachnerMoves.lean`)
connects `Same` complexes by 2-3, 3-2, 1-4 and 4-1 moves on their copies over `V ⊕ ℕ` (MEASURED,
statements on `main`).

## 2. Which complexes does the paper cover, and which does PL7c need?

- Theorem 1.1 is for **geometric** complexes in `ℝ^d` (§1; §2: "until Section 6, we exclusively work
  in the geometric setting"). Theorem 1.3 is for **abstract** complexes up to PL homeomorphism (§1,
  §6), and its conclusion is "combinatorially isomorphic stellar subdivisions", not one common
  subdivision.
- **PL7c needs Theorem 1.3**: `Same` is PL homeomorphism of the abstract complexes `ofComplex3 K`,
  and their realisations are not given as subsets of one `ℝ³`.
- **Dimension.** Theorem 1.1 cannot be used in dimension 3 only. A closed 3-manifold does not embed in
  `ℝ³`. The proof of Theorem 1.1 also puts the complex inside a simplex of possibly larger dimension
  (§5.1, Lemma 5.1) and runs there. The FinStar algorithm (§5.3) then recurses on the dimension
  through the horizons. PROXY: PL7c needs Theorem 1.1 **in every dimension**, in practice at least
  that of the realisation `real K ⊆ V →₀ ℝ` (the number of vertices minus one).
- **The step from geometric to abstract** (§6) goes through Lightlike's definitions, PROXY, with
  these pieces. `real K` is a geometric complex with vertices at basis vectors (`isGeom_real`,
  `Realisation.lean`). `PLHomeomorphic K L` is `IsPLHomeo K.real L.real f`. `IsPLMap` is by
  definition "affine on every simplex of some subdivision", which is the pull-back subdivision `A'`
  of §6. Then:
  1. a *stellar* subdivision `A''` of `real A` refining `A'` (the paper's Lemma 3.5; not on `main`);
  2. `φ(A'')` is a geometric complex with `|φ(A'')| = |real B|` (not on `main`, short);
  3. Theorem 1.1 for `φ(A'')` and `real B`;
  4. a geometric stellar subdivision at a point `z` is the abstract `starAt` at the carrier of `z`,
     with new vertex `z` (not on `main`). This turns geometric chains back into `StellarStep` chains,
     and the isomorphism `A'' ≅ φ(A'')` into a relabelling.

  One simplification is available, PROXY: `real B` is a subcomplex of the full simplex on its
  vertices, so Bing's extension (Lemma 5.1) is needed only for `φ(A'')`, not for `real B`.

## 3. Dependency map

(a) on `main` (declaration named), (b) a short addition to existing files, (c) new infrastructure
with a size, (d) a result cited from outside the paper that would itself need formalizing. Sizes are
the library's (S, M, L, R; `docs/tasks/milestones.md`). "XL" is not on that scale; where a piece is
beyond L but not research it is marked "L+".

### The paper (Theorem 1.3 via Theorem 1.1)

| Step (paper location) | Class | Library / note |
|---|---|---|
| Geometric complex, triangulation, refinement `S < T` (§2) | (a) | `IsGeom`, `IsSubdivision` (`Realisation.lean`) |
| Star, link, antistar `T − F` (§2) | (a) | abstract `SComplex` star, `link`, faces not containing `F` |
| Carrier of a point (§1, used throughout) | (a) | `IsGeom.existsUnique_carrier` (`Carrier.lean`) |
| Stellar subdivision at a point, iterated `◁` (§1, §2) | (c) M | define `starAt K (carrier z) z`, prove `IsGeom`, same underlying set, `IsSubdivision`; no geometric stellar subdivision exists on `main` (grep: no `starAt` together with `IsGeom`, `space` or carriers) |
| Planar case (§3, Theorem 3.1, Lemma 3.2) | not needed | the general proof (§§4–5) does not use it; useful only as a test |
| Lemma 3.5: stellar subdivisions of `B` until it refines `A` (§3.3, Remark 3.4) | (d) L | cited as [Zee63, Lemma 4, p. 8] and [Gla70]. The library's slicing (`SliceStellar.lean`, `stellarEquiv_slice`) gives stellar *equivalence* with welds, not subdivisions only. Needed twice: in FinStar ("we may assume that B refines A", §5.3) and in §6 |
| Anchor, horizon `hr_v(T)`, fin, stripe, scaled fin (§4.1) | (c) M | radial projection from `v`; convexity tools in `Convex.lean`, `RadialCell.lean` |
| Exposed/directed vertex, shedding, semishedding, sheddable (§4.2) | (c) M | |
| Example 4.1, Proposition 4.2: a sheddable scaled fin is a stellar subdivision of its stripe | (c) M | proof is two lines in the paper: starring at the shedding vertices in order |
| Shellability (§4.2) | (c) S | no shelling on `main` (grep) |
| Lemma 4.3: a stellar subdivision of a triangulated simplex is shellable with fins at every stage | (d) R | two cited inputs: [AI15] (enough stellar subdivisions make a triangulation regular, i.e. liftable to a convex surface) and [BM71] (line shellings, "launch a rocket", [Zie95, §8.2]). Alternative route: [AB17, Thm A] (two barycentric subdivisions give shellability), but the star-shaped property it needs is "not explicitly stated" there (Remark 4.4). Needs convex-polytope face theory and regular triangulations, which Mathlib does not have (unverified beyond a module search) |
| Lemma 5.1, Bing's extension lemma (§5.1) | (d) L | [Bing83, §I.2]; the paper says Bing states it for 3-dimensional complexes only and "his proof works in general". Not read (unverified). The library's slicing (`SliceGeom`, `SliceSubdiv`) subdivides `X` rather than keeping it as a subcomplex, so it does not give this directly |
| Restriction from the simplex back to `X` (proof of Theorem 1.1, end of §5.3) | (b)/(c) S | not written in the paper; PROXY: starring at `z ∉ X` leaves `X` alone, and starring at `z ∈ X` restricts to starring `X` at `z` |
| Lemma 5.3, ray-centric subdivision (§5.2) | (c) M | |
| Proposition 5.2, Scaling Algorithm: upper stellation subroutine, Steps 1–3, partial and upward scalings, halfstars and halffins, Lemma 5.4 (§5.2) | (c) L+ | the core of the paper |
| FinStar Algorithm, Steps 1–3 (§5.3) | (c) L+ | induction on dimension and on the shelling order |
| Theorem 1.1, the field `K` part (§5.3) | not needed | |
| Theorem 1.3 from Theorem 1.1 (§6), after [AM03] | (b)+(c) M | items 1–4 of §2 above. [AM03] is an announcement; the paper supplies the proof |

### From the paper to PL7c

| Step | Class | Library / note |
|---|---|---|
| A starring of `ofComplex3 K` is `ofComplex3` of a `Complex3` (pure of dimension 3) | (b) S | PROXY |
| Tetrahedron, triangle, edge cases (1.2) | (a) | `ofComplex3_move14_eq_starAt`, `ForwardMoves.exists_starAt_triangle`, `commonForward_starAt_edge`, `not_forwardMoves_starAt_edge` |
| `EdgeData` for every edge of a closed combinatorial 3-manifold (the hypothesis of `commonForward_starAt_edge`) | (b) S/M | no `exists_edgeData` on `main` (grep) |
| Forward chains under relabelling | (a) | `ForwardMoves.map`, `ForwardStep.map` (`Relabel.lean`) |
| Values carried to `V ⊕ ℕ` | (a) | `ampValues_subset_mapComplex3` |
| `PLSame` and its invariance under relabelling | (b) S | not on `main` |
| **G1 forward confluence** | **R, open** | §1.4 |
| **G2 renaming** | **R, open** | §1.4; PL7a plan, p5 (A) |

## 4. Size and risk

- **Total: R** (PROXY). PL7c rests on two open lemmas (G1, G2) that no source proves, and so it
  cannot be sized until they are settled. The paper's part alone (W1) is also R. It needs
  convex-polytope theory for Lemma 4.3 ([AI15], [BM71]) that Mathlib does not have, and the
  Scaling and FinStar algorithms are not written at the level of detail a formalization needs (next
  list). On top of these, its pieces add up to one L+ per algorithm, several M and two cited L
  lemmas.
- **Hardest step for PL7c:** G1 (forward confluence over an infinite vertex type). It is the one
  piece that is neither in the paper nor in the literature found, and §1.3 shows it fails without
  fresh labels. **Hardest step in the paper:** the Scaling Algorithm with Lemma 5.4, followed closely
  by Lemma 4.3's two cited inputs.

**Places in v2 that look incomplete or hand-waved** (PROXY: my reading; the journal version may
differ):

1. Lemma 5.3: "observe that this process preserves sheddability" is the whole argument for the
   second claim.
2. Proposition 5.2, upper stellation subroutine: that the common subdivision of the two projected
   images "contains a unique vertex s that is not a vertex of `Lσ`" is asserted without proof. I read
   it as the Radon point of the projected vertices (PROXY). The notation is inconsistent: the text
   stars "at `s`" right after defining its preimage `s′`, and Step 1 mixes the points `p` and `v`.
3. Proposition 5.2, Step 2 and Lemma 5.4: "Repeat this for all simplices σ whose upward scaling is
   now violated" and "Repeat until a scaled stellar subdivision is obtained" have no termination
   argument. Each new stellar subdivision can create new violations.
4. Step 2 of the Scaling Algorithm: "upper stellations in general position are semisheddable" is
   asserted.
5. The genericity of `v` is said to be "the one that guaranteed to exist by Lemma 4.3", but
   Lemma 4.3 is stated for "any generic point" and does not define the genericity it uses.
6. FinStar Step 2:
   - The horizons are triangulations of the boundary sphere `∂F_{i+1}`, of dimension `d − 1`.
     Applying "induction on the dimension" to them needs FinStar for shellable complexes of
     dimension `d − 1`.
   - The shellability of the already-subdivided horizon is not argued. Lemma 4.3 is stated for a
     simplex, not for a simplex boundary.
   - Starring at points of `∂F_{i+1}` also changes the neighbouring facets, including the region
     `T_i` where `A′` and `B′` already agree. The paper does not say that these subdivisions are
     applied to both, which is what keeps the agreement on `T_i` (PROXY: applying them to both
     works).
7. End of §5.3: the restriction of the common subdivision of the two simplex triangulations back to
   the original complex is not written (easy, PROXY).
8. Lemma 5.1: Bing's lemma is cited for dimension 3, with "his proof works in general". The paper
   needs it in every dimension (§2 above).
9. §6: "we can think of … A″ as a geometric subcomplex": `φ(A″)` is a triangulation of `|B|`, not a
   subcomplex of `B`; wording only.

None of these is shown to be wrong. They are where a formalization would have to write its own
argument, so the layers should not be fixed before each one is worked out.

## Limitations

- Only arXiv v2 was read; the accepted version may fill some of the gaps listed in §4 (unverified).
- The cited results [AI15], [AB17], [BM71], [Bing83], [Zee63], [Gla70], [AM03] were not read; what
  they say is taken from the paper's text (unverified).
- The figures of the paper were not visible in the text extraction; the statements were read from
  the text alone.
- The measurements in §1.3 are on one complex. The bounded search with fresh labels proves nothing
  about G1 in general.
- Only one literature search on forward-only moves (§1.2); a negative search result is not proof
  that no source exists.

## Open questions this raised

- Is G1 true for infinite vertex types? A first test: is every pair of one-step forward descendants
  of `C₃ ⋆ C₄` joined with fresh labels? The appendix search checked one pair (joined at depth 4).
- Does G2 follow from G1 together with a forward route to a cone point in a vertex link?
- Could PL7c avoid G2 by choosing the fresh labels of the two stellar chains so that the isomorphism
  of Theorem 1.3 is the identity on the vertices of both `K` and `K'`? Not when `K` and `K'` use one
  label for geometrically different vertices.

## Appendix: the finite-type check (§1.3)

Python, exhaustive over all chains of 2-3 moves (no 1-4 move applies: all 7 labels are used). Output:
`K: tets 12 edges 19 closed 3-manifold: True`; `one-step 2-3 moves from K: 12`; each descendant has 5
forward descendants (itself included) and is a closed 3-manifold; `pairs … with NO common forward
descendant: 42 of 66`.

```python
from itertools import combinations
C3 = [(0, 1), (1, 2), (2, 0)]; C4 = [(3, 4), (4, 5), (5, 6), (6, 3)]
K = frozenset(frozenset(a + b) for a in C3 for b in C4)
def edges(T): return {frozenset(e) for t in T for e in combinations(sorted(t), 2)}
def moves23(T):                      # all legal 2-3 moves: a triangle in exactly two tetrahedra,
    out, E = [], edges(T)            # apexes D, F not yet joined by an edge
    for t1 in T:
        for t2 in T:
            tri = t1 & t2
            if len(tri) == 3 and t1 != t2:
                (D,), (F,) = t1 - tri, t2 - tri
                if D < F and sum(tri <= t for t in T) == 2 and frozenset((D, F)) not in E:
                    A, B, C = sorted(tri)
                    new = {frozenset((A, B, D, F)), frozenset((B, C, D, F)), frozenset((C, A, D, F))}
                    out.append(frozenset((T - {t1, t2}) | new))
    return out
def reach(T):
    seen, st = {T}, [T]
    while st:
        for Y in moves23(st.pop()):
            if Y not in seen: seen.add(Y); st.append(Y)
    return seen
R = [reach(Y) for Y in moves23(K)]
print(sum(not (a & b) for a, b in combinations(R, 2)), "of", len(R) * (len(R) - 1) // 2)  # 42 of 66
```

The manifold check (every vertex link connected, every link edge in two link triangles, Euler
characteristic 2) and the search with fresh labels (1-4 moves allowed with the smallest unused
label, at most 1 or 2 fresh vertices, fresh vertices compared up to renaming, breadth-first to depth
2, 3, 3, 4 per side: common descendants 0, 0, 0, 2) were run with the same move code.
