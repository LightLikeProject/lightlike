# QU2: the shadow route to the Pachner invariance of the Crane–Yetter state sum (design note)

This note describes a third route to `craneYetter_isMove`, the invariance of the library's Crane–Yetter state sum
under the 4D Pachner moves. It sits beside the network (Blob-lemma) route and the per-ordering 6j route. It is a
design note only: there is no Lean in it. Each claim carries a tag. MEASURED means checked by reading the cited
location or the library. PROXY and ASSUMPTION are estimates, stated as such.

## Sources read

* J.-C. Guu, *Equivalence of field theories: Crane–Yetter and the shadow*, arXiv:2206.04570 (J. Knot Theory
  Ramifications, 2024), read with pdftotext:
  * §0.3 (MEASURED). The idea: build a stable shadow `S` from a triangulation `T` of a closed 4-manifold, compute
    the shadow state sum on `S`, and compare it locally with the Crane–Yetter terms, which are **10j** symbols. The
    author "could not prove the semi-locality, but rather found a workaround for the case of closed 4-manifolds".
  * Proposition 3.6 (MEASURED). The shadow state sum is invariant under the stable shadow moves. The proof says: "For
    invariance under basic shadow moves, the essential ingredients are the orthonormality relation, the Racah
    identity, and the Biedenharn–Elliott identity (1.9); see [Tur10, theorem X.2.1] for a proof". Invariance under the
    addition of `S²₀` uses Turaev's addition formula [Tur10, theorem X.2.2].
  * Theorem 3.8 (MEASURED). For a closed 4-manifold `X` and a premodular category, the Crane–Yetter state sum equals
    the shadow state sum. The proof:
    * builds a local skeleton in each 4-simplex (a 5-punctured 2-sphere);
    * projects the attaching links of the 2-handles onto it ("it is a geometric exercise to construct a
      projection");
    * contracts the resulting tensor network by pictures ([KB10, Lemma 1.1, 1.3], theta-graph contraction);
    * removes the extra unlinks as a factor `D²`;
    * finishes "by counting".
  * Shadow-to-manifold topology (MEASURED that it is cited, not read): every 4-manifold has a shadow and shadows of
    the same manifold are related by shadow moves, [Tur10, IX.1.5, IX.1.7, IX.4.2].
* V. Turaev, *Quantum invariants of knots and 3-manifolds* (de Gruyter, 3rd ed. 2016 [Tur10]), Theorem X.2.1: NOT
  READ (not accessible here). Its content is taken from Guu's citation only (ASSUMPTION).

## What the route would prove, and what it needs

The target statement is unchanged: `craneYetter_isMove`, for the library's `craneYetter` on a combinatorial
4-complex, with `cyVertexLoc` (the CKY 15j as a sum over one spin of five 6j symbols, `CraneYetter.lean`).

1. **Shadow state sum** of a gleamed 2-polyhedron. New definitions: polyhedra with regions, edges and vertices, gleams,
   colourings, and weights (6j per vertex, theta per edge, dimension and gleam phase per region). ASSUMPTION: 2-3 parts.
2. **Invariance under the basic shadow moves** (Turaev X.2.1). The ingredients named by Guu are partly in the library
   (MEASURED, by name): 6j orthogonality (`qOrthogonality_proved`, Reflect/QDougallAll.lean), Biedenharn–Elliott at
   every level (`qBiedenharnElliott_all`), and the hexagon at the root (`hexagon_fMat`, the braided Racah identity). A
   conversion between Turaev's normalisation of the 6j symbols and gleams and the library's `tlTet`/`tlTheta`
   normalisation is needed. PROXY: 3-5 parts. The size of the gleam bookkeeping is unknown.
3. **The natural shadow of a combinatorial 4-complex** (Guu's construction in the proof of 3.8, made combinatorial)
   and **its change under each Pachner move as a finite sequence of basic shadow moves**. Guu does not do this: he
   uses the topological theorem that any two shadows of the same manifold are related by moves. For the library's
   local statement the sequence must be written out per move type. It may depend on the vertex order through the
   gleams. ASSUMPTION: 4-10 parts. This is the main unknown, comparable to the 20 / 15 / 6 ordering cases of the
   other two routes.
4. **The local equality** `cyVertexLoc = local shadow weight`. Guu proves it by tensor-network pictures, for the
   10j form. The library's `cyVertexLoc` already has the shape `Σ_x Δ_x R(a₀, b₀, x) Π_{t<5} 6j_t(x)`: a sum over one
   spin of five 6j symbols with a braid phase. The shadow's local weight around a 4-simplex is five 6j symbols
   "twisted with the gleams" (Guu, proof of 3.8). So the equality may be close to definitional (PROXY: 1-3 parts) or
   may need Guu's picture contractions, i.e. the same graphical calculus as the network route (ASSUMPTION).
5. **Assembly**: `craneYetter K = shadow sum of S(K)` up to the normalisation factors (`cyN` powers), then
   invariance from 2 and 3. ASSUMPTION: 1-2 parts.

Total (ASSUMPTION): about 11-23 parts. The basis is part counts of comparable library pieces:
* the `QSixJ*` / `HexagonRoot` files for the 6j identities at the root;
* `CraneYetterMoves.lean` for the global bookkeeping, which is reused unchanged.

## Comparison with the two other routes

* Network route (CKY Blob lemma): needs isotopy rewrites for each of the 20 / 15 / 6 ordering patterns. The probe found
  20 distinct patterns for the 3-3 move and about 8-15 parts per case (PROXY).
* Per-ordering 6j route: no template. In 2 of 3 sampled 3-3 patterns no summation variable has a direct
  orthogonality or Biedenharn–Elliott shape (MEASURED by counting occurrences).
* Shadow route: the move invariance is three named 6j identities (Turaev X.2.1). The isotopy content is concentrated
  in two places: the Pachner-to-shadow-move translation (item 3) and possibly the local equality (item 4). Whether
  item 3 has one template over the vertex orders is not known. Measuring it needs the gleams of the natural shadow
  for one 3-3 ordering.

## Measurement of the translation for the 3-3 move

The search for an explicit sequence of basic shadow moves between the natural shadows of the two sides of the 3-3
star was not done: it needs a data structure for gleamed 2-polyhedra and a search over moves.

What was measured is the local weight on which such a sequence acts. Guu's local shadow weight of a 4-simplex is five
6j symbols around the tetrahedral points, twisted by gleams, with extra region colours summed with dimension
weights. The library's `cyVertexLoc` has the same shape: `Σ_x Δ_x R(a₀, b₀, x) Π_{t<5} 6j_t(x)`. Identifying the two is
PROXY. Every shadow move applied to the star is then an orthonormality, Racah (hexagon) or Biedenharn–Elliott step on
this sum. A lune move may first insert two 6j symbols, so this is wider than the direct eliminations of the
per-ordering route.

For each of the 20 orderings of the 3-3 star, the occurrence profile of the summation variables was recorded: the
numbers of 6j symbols, braid phases and tet-weight thetas containing each inner face, inner tetrahedron and loop
colour. The profiles were then compared as unlabelled multisets, which a relabelling of the vertices preserves.
Result (MEASURED): there are 18 distinct multisets over the 20 orderings. Only two pairs coincide, σ ∈ {025, 125} and
σ ∈ {034, 134}. So the move sequences cannot be one chain up to relabelling: **template NO**. The per-ordering
translation is needed for at least 18 of the 20 cases of the 3-3 move. The estimate of 11-23 parts above assumed a
translation that is not per ordering, so it does not hold. PROXY: the translation adds a few parts per ordering case.

## First measurement, if this route is taken

For the 3-3 move with σ = 012, compute numerically the natural shadow of the star before and after, and its gleams.
Search for the sequence of basic shadow moves between them. Repeat for one more ordering to test for a template.
This mirrors the probes done for the other two routes.
