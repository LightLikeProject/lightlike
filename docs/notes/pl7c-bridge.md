# PL7c bridge: forward confluence (G1) and renaming (G2)

**Both missing steps are false, over every vertex type.**

- **G1 (forward confluence) is false.** Take `X` the suspended octahedron, a triangulation of `S³`. Two
  different 2-3 moves, through two different faces of the octahedron, both add the edge between the
  two suspension points. The two results have **no common forward descendant**, whatever labels the
  1-4 moves may use. This is proven on paper (§2). The numerics agree: all 112 such pairs stay unjoined
  to depth 4 per side (MEASURED).
- **G2 (renaming) is false.** Take `X = C₃ ⋆ C₃`, the join of two 3-cycles (6 vertices, 9
  tetrahedra; its 1-skeleton is the complete graph `K₆`), and `φ` the
  transposition of the vertices `0` and `3`. Then `X` and `φX` have **no common forward descendant**
  (§3, proven on paper). The numerics agree (MEASURED, §4).
- **Consequence: PL7c as restated is false too.** Each counterexample pair consists of two
  triangulations of `S³` on `Complex3` that are PL homeomorphic (the first two are each one bistellar
  move from the suspended octahedron, the second two are isomorphic). So `PachnerForwardHyp Same`
  fails for every relation `Same` that contains the pairs of triangulations of one closed combinatorial 3-manifold, for an infinite
  vertex type and with the common complex over `V ⊕ ℕ` alike. No weaker statement is proposed here;
  what PL7c becomes is the maintainers' decision.

The obstruction is a single invariant: forward moves never move an old edge, so a common forward
descendant of `A` and `B` gives a homeomorphism of the manifold that carries each common labelled edge
of `A` to the same edge of `B`. Such a homeomorphism preserves linking numbers of cycles in the
1-skeleton up to one global sign, and more generally the Wu invariant of the graph of common edges
(§3, Lemma D). On the six spheres tested, **every pair the search leaves unjoined at the largest depth
is obstructed by the Wu invariant, and every pair it does not obstruct was joined**, for G1 and G2 alike
(§4). No obstructed pair was ever joined (MEASURED).

Tags: MEASURED = computed by the scripts in `docs/notes/pl7c-bridge/` (outputs listed in §4) or a Lean
declaration on `main`; PROXY = inferred, with the reasoning given; ASSUMPTION = unverified. The proofs
in §§2–3 are ordinary mathematics, not Lean.

## 1. What was tested

The restated milestone (`docs/tasks/milestones.md`, PL7c) asks for `PachnerForwardHyp` for an infinite
vertex type, or with the common complex over `V ⊕ ℕ`; over a finite vertex type it is false
(`docs/notes/pl7c-scoping.md` §1.3). The scoping note (§1.4) reduces the route through common stellar
subdivisions to two lemmas about forward moves (2-3 and 1-4 moves, `ForwardMoves`, `CommonForward` in
`Lightlike/PonzanoRegge/TriangulationIndependence/`):

- **G1**: for `X` a closed combinatorial 3-manifold over an infinite vertex type, if `ForwardMoves X Y₁`
  and `ForwardMoves X Y₂` then `CommonForward Y₁ Y₂`.
- **G2**: for `X` a closed combinatorial 3-manifold and `φ` a relabelling injective on its vertices,
  `CommonForward X (φ X)`.

Moves are the library's: `IsMove23 K A B C D E` (the triangle `ABC` in exactly the two tetrahedra
`ABCD`, `ABCE`, and no tetrahedron containing `D` and `E`, i.e. `DE` is not an edge) and `IsMove14`
(a tetrahedron starred at a label used by no tetrahedron). `CommonForward K K'` asks for one complex,
with its labels, reached from both.

## 2. G1 is false

**Lemma A (forward moves keep old edges).** If `ForwardMoves X Z` and `X` is a closed combinatorial
3-manifold, there is a homeomorphism `Φ : |X| → |Z|` that fixes every vertex of `X` and maps the
realisation of every edge of `X` onto the realisation of the edge of `Z` with the same endpoints.

*Proof (PROXY: standard PL topology, written out).* By induction on the chain it suffices to treat one
step. A 1-4 move replaces the tetrahedron `t` by the cone from the new vertex over `∂t`; both are balls
with boundary `∂t`, so there is a homeomorphism that is the identity outside `t` and on `∂t`. A 2-3
move replaces the two tetrahedra `ABCD ∪ ABCE` by the three `ABDE ∪ BCDE ∪ CADE`; both are balls with
the same boundary (the six triangles `ABD, BCD, CAD, ABE, BCE, CAE`), so again there is a homeomorphism
that is the identity outside and on that boundary. Every edge of the complex before the move lies
outside the region or on its boundary: the region of a 2-3 move has no interior edge, and the region of
a 1-4 move none either. So each edge is mapped onto itself. Each step keeps the complex a closed
combinatorial 3-manifold (a 2-3 move with `DE` not an edge, and a 1-4 move, are bistellar moves). ∎

**Lemma B (the invariant).** Let `|X| ≅ S³` (or any rational homology 3-sphere). If `Y₁`, `Y₂` are
forward descendants of `X` and `CommonForward Y₁ Y₂` holds with `Z`, then there is a homeomorphism `h`
of `|X|` that fixes every vertex and every edge of `X` (each edge mapped onto itself, endpoints fixed),
and maps the arc of `|X|` that realises an edge `e` of `Y₁` onto the arc that realises `e` in `Y₂`, for
every edge `e` of both `Y₁` and `Y₂`. Consequently there is one sign `ε = ±1` with
`lk(h C, h D) = ε · lk(C, D)` for all disjoint cycles `C`, `D` made of such arcs.

*Proof.* Compose: `ψᵢ : |X| → |Yᵢ|` and `Φᵢ : |Yᵢ| → |Z|` from Lemma A, and `h = (Φ₂ψ₂)⁻¹ Φ₁ψ₁`. Every
edge `e` of `Y₁` and `Y₂` is an edge of `Z`, and `Φ₁`, `Φ₂` both map their realisations of `e` onto the
realisation of `e` in `Z`. A homeomorphism of a rational homology sphere multiplies linking numbers by
its degree `ε`. ∎

**The counterexample.** `X` is the suspended octahedron: the octahedron on `0, …, 5` (antipodal pairs
`{0,1}`, `{2,3}`, `{4,5}`) suspended from `6` and `7`; 16 tetrahedra, 8 vertices, `|X| ≅ S³` (PROXY: the
suspension of a 2-sphere; MEASURED: every vertex link is a 2-sphere, and `X` is the boundary of the
cross-polytope). `6` and `7` are not joined by an edge, and every face `f` of the octahedron lies in
exactly the two tetrahedra `6f`, `7f`, so for each of the 8 faces there is a 2-3 move `Y_f` adding the
edge `67` (MEASURED: these are 8 of the 32 2-3 moves of `X`).

**Claim.** For faces `f ≠ f'`, `Y_f` and `Y_{f'}` have no common forward descendant.

*Proof.* Let `a_f` be the arc of `|X|` realising the edge `67` of `Y_f`; it runs from `6` to `7` inside
the bipyramid `|6f| ∪ |7f|`, meets the boundary of that bipyramid only at `6` and `7`, and crosses the
triangle `|f|` once (the triangle separates the bipyramid into the two tetrahedra). Pick a vertex `x` of
the octahedron not in `f`, and let `C_f` be the cycle `a_f` followed by the edges `7x`, `x6` of `X`. Its
linking number with the triangle boundary `∂f` is its intersection number with the disc `|f|`: the
edges `7x`, `x6` meet `|f|` nowhere (`x ∉ f`), and `a_f` crosses it once, so `lk(C_f, ∂f) = ±1`. The
cycle `C_{f'}` (the same with `a_{f'}`) misses `|f|` entirely: `a_{f'}` lies in the interior of the
bipyramid over `f'`, which meets `|f|` only in `|f ∩ f'| ⊂ ∂f`, on the bipyramid's boundary. So
`lk(C_{f'}, ∂f) = 0`. A common forward descendant would give `h` (Lemma B) with `h(a_f) = a_{f'}`, `h`
fixing `7x`, `x6` and `∂f` edge by edge, so `0 = lk(C_{f'}, ∂f) = ε · lk(C_f, ∂f) = ±1`. ∎

The two complexes are PL homeomorphic: each is one bistellar move from `X` (PROXY, as in
`pl7c-scoping.md` §1.3: `BistellarEquiv.stellarEquiv` and `PLHomeomorphic.of_stellarEquiv` on the
lifts). In the library's terms: `CommonForward (move23 X h₁) (move23 X h₂)` is false for the moves `h₁`,
`h₂` through two different faces, over every vertex type.

**The general form** (used by the search, `same_edge_obstruction`): two different 2-3 moves on `X` that
add the same edge `de` through triangles `f₁ ≠ f₂`, with `d` and `e` joined by a path in the 1-skeleton
of `X` avoiding the vertices of `f₁`, give complexes with no common forward descendant whenever `|X|` is
a rational homology sphere (the proof above, with the path in place of `7x6`). In `C₃ ⋆ C₄` this covers
30 of the 66 pairs of 2-3 moves: the 6 moves through the triangles `ij5`, `ij3` (`ij` an edge of the
3-cycle) all add the edge `46`, and the 6 through `ij4`, `ij6` all add `35`. These 30 pairs are among
the 42 of 66 found disjoint over `Fin 7` in the scoping note, and they stay unjoined with fresh labels.

## 3. G2 is false

**Lemma C.** If `X` and `φX` (`φ` a permutation of the vertices) have a common forward descendant, there
is a homeomorphism `h` of `|X|` that maps each vertex `v` to `φ⁻¹ v` and the edge `e` onto the edge
`φ⁻¹ e`, for every edge `e` of both `X` and `φX`. Hence, if `|X|` is a rational homology sphere, there is
one sign `ε` with `lk(φ⁻¹C, φ⁻¹D) = ε · lk(C, D)` for all disjoint cycles `C`, `D` in the common edges.

*Proof.* `h = φ⁻¹ ∘ Φ₂⁻¹ ∘ Φ₁` with `Φ₁ : |X| → |Z|`, `Φ₂ : |φX| → |Z|` from Lemma A, and `φ` the
simplicial isomorphism `|X| → |φX|`. ∎

**The counterexample.** `X = C₃ ⋆ C₃`, the join of the 3-cycles `012` and `345`: 9 tetrahedra
`{i, j, k, l}` (`ij` an edge of the first cycle, `kl` of the second), the boundary of the free sum of
two triangles, a triangulation of `S³`. Every pair of vertices is an edge, so `X` and `φX` have the same
15 edges for every `φ`. `φ` = the transposition `(0 3)`.

**Claim.** `X` and `φX` have no common forward descendant.

*Proof.* `lk(∂(012), ∂(345)) = ±1`: in the join `S³ = A ⋆ B` of the two circles, `A` bounds the cone
`b ⋆ A` from an interior point `b` of the edge `34`, which `B` crosses exactly once, transversally, at
`b`. `lk(∂(312), ∂(045)) = 0`: `∂(045)` bounds the triangle `|045|`, a face of `X` (it lies in `0145`),
and `∂(312)` misses it, since the triangles `312` and `045` have no common vertex. With
`φ⁻¹ = (0 3)`, Lemma C would give `0 = lk(∂(312), ∂(045)) = ε · lk(∂(012), ∂(345)) = ±1`. ∎

`X` and `φX` are isomorphic, hence PL homeomorphic. The same argument shows that all 9 transpositions
and all 36 3-cycles of the vertex labels that are not automorphisms of `X` are obstructed (MEASURED,
`linking.py`: the only linked pair of disjoint 3- or 4-cycles in `X` is `012`, `345`, with linking number
`−1` in the computed embedding).

**Lemma D (the Wu invariant; PROXY: standard, argued here, the literature not read).** Let `f` be an
embedding of a graph `G` in `S³` with oriented edges, and take a generic diagram. For disjoint edges
`e`, `e'` let `l(e, e')` be the sum of the signs of the crossings between them. The class `[l]` of `l`
in `ℤ^{pairs of disjoint edges}` modulo the vectors `b(v, e) = Σ s(e', v) [e, e']` (over the edges `e'`
at the vertex `v` disjoint from `e`; `s = +1` if `e'` leaves `v`, `−1` if it enters) is an invariant of
ambient isotopy, and changes sign under a mirror image. Reason: the moves of spatial-graph diagrams are
the three Reidemeister moves, which change no `l` (the second adds two opposite crossings), an edge
`e` passing across a vertex `v`, which adds `±b(v, e)`, and a twist at a vertex, which only adds
crossings between adjacent edges, not counted. An orientation-preserving homeomorphism of `S³` is
isotopic to the identity. For two disjoint cycles, `[l]` determines twice their linking number, so this
refines Lemmas B and C: under their hypotheses the two embeddings of the graph of common labelled edges
(for G2: `G' = X ∩ φX` and `e ↦ φ⁻¹ e`) have equal classes up to one sign. `linking.py --wu` and
`--g1wu` test this over `ℚ` (is `l₂ ∓ l₁` in the span of the `b(v, e)`?).

## 4. Numerics

Scripts (Python 3, run with `-I`): `docs/notes/pl7c-bridge/forward_search.py` (breadth-first search
for common forward descendants) and `docs/notes/pl7c-bridge/linking.py` (linking numbers and the
relabelling obstruction; needs numpy). Their outputs, with the command of each run, are in
`results-g1.txt`, `results-g2.txt` and `results-invariants.txt` in the same folder. Complexes (MEASURED: each is a closed 3-manifold by the script's
check, every triangle in two tetrahedra and every vertex link a connected surface of Euler
characteristic 2):

| name | vertices | tetrahedra | what it is |
|---|---|---|---|
| `bd-4-simplex` | 5 | 5 | `∂Δ⁴` |
| `susp-bd-tet` | 6 | 8 | suspension of `∂Δ³` |
| `C3*C3` | 6 | 9 | join of two 3-cycles |
| `C3*C4` | 7 | 12 | join of a 3-cycle and a 4-cycle |
| `susp-octahedron` | 8 | 16 | suspension of the octahedron, also `C₄ ⋆ C₄` |
| `C3*C5` | 8 | 15 | join of a 3-cycle and a 5-cycle |
| `S2xS1` | 12 | 36 | `∂Δ³ × C₃`, staircase triangulation of `S² × S¹` (not a sphere) |

The six spheres are boundaries of convex 4-polytopes (simplex, bipyramid, free sums of polygons,
cross-polytope; `linking.py` checks every tetrahedron is a facet). PROXY: `S2xS1` triangulates `S² × S¹`
(the staircase triangulation of a product); MEASURED: it is a closed 3-manifold with Euler
characteristic 0.

**Conventions.** Labels used by either complex are fixed; labels used by neither are free, and
complexes are compared after renaming free labels canonically, since a common descendant may choose its
new labels. A 1-4 move may use any fixed label the complex does not use, or one free label. "Joined at
depth `d`" means both sides reach one complex in at most `d` steps each (exact breadth-first search).
One-step pairs: all pairs of one-step moves, the 1-4 moves all using the same new label (so two 1-4
moves in different tetrahedra put the same vertex in two places), plus, for each tetrahedron, the pair
of 1-4 moves there with two different labels.

Obstructions are computed by `linking.py` on the six spheres: linking numbers of disjoint cycles of
length 3 and 4 (and 5 for `C3*C5`), the same-edge test of §2 (`same_edge_obstruction`), and the Wu
class (Lemma D). For G1 the drawing of a one-step descendant puts the new edge of a 2-3 move through the
barycentre of its triangle and the new vertex of a 1-4 move at the barycentre of its tetrahedron.

### G1: pairs of one-step moves

Largest depth per side in the last column; "Wu" = pairs whose Wu classes differ (never joinable);
"open" = not joined and not obstructed.

| complex | moves (2-3 + 1-4) | pairs | joined at depth 1 / 2 / 3 / 4 | not joined | same-edge test | Wu | open | depth |
|---|---|---|---|---|---|---|---|---|
| `bd-4-simplex` | 0 + 5 | 15 | 10 / 5 / – / – | 0 | 0 | 0 | 0 | 3 |
| `susp-bd-tet` | 4 + 8 | 74 | 40 / 28 / 0 / 0 | 6 | 6 | 6 | 0 | 4 |
| `C3*C3` | 0 + 9 | 45 | 18 / 27 / – / – | 0 | 0 | 0 | 0 | 3 |
| `C3*C4` | 12 + 12 | 288 | 168 / 66 / 12 / 12 | 30 | 30 | 30 | 0 | 4 |
| `susp-octahedron` | 32 + 16 | 1144 | 768 / 128 / 32 / 104 | 112 | 112 | 112 | 0 | 4 |
| `C3*C5` | 15 + 15 | 450 | 300 / 105 / 30 / – | 15 | 15 | 15 | 0 | 3 |
| `S2xS1` | 36 + 36 | 2592 | 1872 / 300 / 168 / – | 252 | n/a | n/a | 252 | 3 |

By category (MEASURED, the largest depth): every pair of a 2-3 and a 1-4 move, and every pair of 1-4
moves in one tetrahedron with two labels, is joined, on all seven complexes. On the six spheres, every
pair of 2-3 moves adding the same edge is unjoined and obstructed, and no other pair is Wu-obstructed.
The open pairs are all on `S2xS1`: 234 pairs of 1-4 moves putting one label
into two tetrahedra and the 18 pairs of 2-3 moves adding the same edge (the invariants of §§2–3 need a
rational homology sphere; `S² × S¹` is not one, and no drawing of it was set up).

The largest depth any join needed is 4: 12 pairs of `C3*C4` adding different edges (among them the pair
of `pl7c-scoping.md` §1.3) and 104 pairs of `susp-octahedron` (96 adding different edges, 8 putting one
label into two tetrahedra). The Wu test predicted these 104 joins before the depth-4 search found them.

### G2: transpositions and 3-cycles of vertex labels

All transpositions and 3-cycles of the vertex labels (`φX` against `X`, labels of `X` fixed).

| complex | relabellings | automorphisms | joined (depth) | not joined | linking | Wu | open | depth |
|---|---|---|---|---|---|---|---|---|
| `bd-4-simplex` | 30 | 30 | – | 0 | 0 | 0 | 0 | 3 |
| `susp-bd-tet` | 55 | 15 | 40 (1) | 0 | 0 | 0 | 0 | 3 |
| `C3*C3` | 55 | 10 | 0 | 45 | 45 | 45 | 0 | 3 |
| `C3*C4` | 91 | 7 | 24 (2) | 60 | 48 | 60 | 0 | 4 |
| `susp-octahedron` | 140 | 4 | 64 (3) | 72 | 72 | 72 | 0 | 3 |
| `C3*C5` | 140 | 5 | 60 (3) | 75 | 45 | 75 | 0 | 4 |
| `S2xS1` | 506 | 0 | 0 | 506 | n/a | n/a | 506 | 3 |

MEASURED: on each sphere the set of unjoined relabellings equals the set of Wu-obstructed ones
(compared relabelling by relabelling, not only by count), and no automorphism is Wu-obstructed (all
732 automorphisms of the six spheres checked). Linking numbers alone leave 12 relabellings of `C3*C4`
and 30 of `C3*C5` undecided (those permuting the labels of the longer cycle only, whose common edges
contain no cycle disjoint from the triangle); the Wu invariant obstructs all of them. The largest depth
any join needed is 3. On `S2xS1` no transposition or 3-cycle is an automorphism and none of the 506
relabellings is joined at depth 3 (MEASURED, 94 min); they are open, since the invariants of §3 need a
rational homology sphere.

### Two-step pairs

Not run separately. Since G1 already fails at one step on `susp-octahedron`, `C3*C4`, `C3*C5` and
`susp-bd-tet`, and the obstruction of §2 persists under further moves (Lemma B applies to any forward
descendants), a two-step sample would only add join rates.

### Comparison with the earlier measurement

`pl7c-scoping.md` §1.4 cites an earlier count: 208 of the 1128 one-step pairs of `susp-octahedron`
unjoined within 2 steps per side, measured "modulo fresh names". Here 248 of those 1128 are unjoined at depth 2; the difference, 40, is exactly the
category "same new label in two different tetrahedra", which a comparison modulo fresh names counts as
joined (PROXY: the earlier convention is inferred from that phrase).

## 5. On paper and in the literature

- **Search pass after two failed methods.** Breadth-first search (to depth 4) and linking numbers both
  failed to decide 12 relabellings of `C3*C4` and 30 of `C3*C5`; one search for invariants of spatial
  graphs finer than linking numbers gave these leads (snippets only, not read):
  - "Reduced Wu and generalized Simon invariants for spatial graphs", https://arxiv.org/abs/1309.2886 —
    numerical reductions of the Wu invariant, used for homeomorphisms of `S³` carrying a spatial graph to
    itself.
  - "Invariants of spatial graphs", https://arxiv.org/abs/1812.08885 — a survey of spatial-graph
    invariants.
  The next attempt, Lemma D's Wu class, decided all 42.
- **G1, proof attempt.** Forward moves do not terminate, so local confluence would not give
  confluence (Newman's lemma needs termination); the natural tools are a decreasing-diagram argument or
  a monotone upper-bound function ("Z-property"). Neither can work: §2 gives a non-joinable pair of
  one-step moves, so even local confluence fails, with or without fresh labels.
- **G2, proof attempt.** The reduction recorded in `pl7c-scoping.md` §1.4 (splitting a vertex link
  into two tree-shellable discs) cannot be completed: §3 gives a relabelling that no forward moves absorb.
- **Literature.** One extended and one standard search (forward-only or increasing Pachner moves,
  common refinement by 2-3 and 1-4 moves, no inverses). No source states or refutes G1 or G2. The
  closest result found: arXiv:2012.02398v3 (title "Connecting 3-manifold triangulations with unimodal
  sequences of elementary moves"): any two one-vertex triangulations of one 3-manifold, each with at
  least two tetrahedra, are connected by a sequence of 2-3 and 2-0 moves that first only increases and
  then only decreases the number of tetrahedra. Read: the abstract and part of the text, through a
  fetch; the theorem's exact wording was not read. It concerns generalised (not simplicial) one-vertex
  triangulations, uses the 2-0 move and no 1-4 move, and does not address labelled vertices, so it says
  nothing about G1 or G2 as stated. The obstruction of §§2–3 lives entirely in the labels: `Y_f` and
  `Y_{f'}` are isomorphic (the octahedron's symmetries act transitively on its faces), and so are `X`
  and `φX`.

### Novelty check (2 December 2026)

The question: is it known that 2-3 and 1-4 moves alone are not confluent, or that linking numbers or
the Wu invariant obstruct a common forward descendant? **Nothing found.** No source read or seen in a
search states G1, G2, their failure, or an obstruction of this kind. What exists, nearest first:

- **Up to isomorphism, increasing moves suffice in related settings.** Burton–He, arXiv:2012.02398
  (v3, 2025; earlier titles say "monotonic"): any two one-vertex (generalised) triangulations of a
  3-manifold, each with at least two tetrahedra, are joined by a *unimodal* sequence of 2-3 and 2-0
  moves, first only increasing, then only decreasing. Read: the abstract, the introduction and §2.1
  verbatim, through a fetch. They credit Makovetskii (*Math. Notes* 65 (1999) 295–301,
  doi:10.1007/BF02675070, not read) with the ordering "2-3 and 0-2 moves before 3-2 and 2-0" for
  special spines. They leave open the version with 2-3 and 3-2 moves only (their Conjecture 8, quoted
  below). Reversing the descent turns a unimodal sequence into a
  common descendant under increasing moves, *up to isomorphism*. The obstructions of §§2–3 vanish up
  to isomorphism, so these results are consistent with them. They concern generalised one-vertex
  triangulations and the 0-2 move, not simplicial complexes with named vertices and the 1-4 move.
- **Common refinement exists for stellar subdivisions.** Adiprasito–Pak, arXiv:2404.05930,
  Theorems 1.1 and 1.3 (read verbatim): any two triangulations of a geometric complex, and any two PL
  homeomorphic simplicial complexes, have a common stellar subdivision (combinatorially isomorphic in
  1.3). The introduction read verbatim does not mention bistellar or Pachner moves; §§6–7 were
  only summarised. A stellar subdivision of an edge or a triangle removes that simplex, so it is not
  a forward Pachner move in the sense of §1, where old edges stay (Lemma A).
- **Connectivity, both directions.** Rubinstein–Segerman–Tillmann, arXiv:1812.02806 (*L'Enseignement
  Math.*), Theorems 1.1–1.4 (read verbatim): Pachner and Matveev–Piergallini connectivity, with
  inverse moves. Their triangulations are singular and "really statements about triangulations up
  to isotopy". No increasing-only statement was found in the part read (the first quarter, verbatim).
- **Knotted edges.** Hachimori–Ziegler (a 3-sphere with a knot made of three edges is not
  constructible), Lutz, and Benedetti–Lutz, arXiv:1303.2070 (to keep a knot under bistellar flips,
  "exclude the knot edges as pivot edges"). These use the 1-skeleton as a knot or graph in the
  sphere. They are leads from search snippets, not read, and none is about forward moves or labels.
- **Geometric flips.** Joe (*SIAM J. Sci. Stat. Comput.* 10 (1989) 718–741) and Edelsbrunner–Shah
  (*Algorithmica* 1996) study 2-3 and 3-2 flips on point sets in ℝ³ towards Delaunay or regular
  triangulations. That is a different question (a fixed point set, a target triangulation), seen in
  search snippets only.

Searched (2 December 2026; WebSearch, standard and extended, and fetches of the three arXiv papers
above): "unimodal sequences of Pachner moves"; 2-3 and 1-4 moves only, common refinement without
inverse moves; Matveev–Piergallini T-moves increasing first; Makovetskii 1999; bistellar flips on
labelled triangulations, linking number of the 1-skeleton; Pachner moves as a confluent rewriting
system; knotted edges, Wu invariant, Conway–Gordon in triangulations; Joe and Edelsbrunner–Shah
flips.

A second pass read the full texts. **None states, special-cases or contradicts G1 or G2, and every
one works up to simplicial isomorphism.**

- Lickorish (1999), arXiv:math/9911256, read in full. On p. 311 is the nearest statement: "It is a
  classic conjecture, which the author believes to be still unsolved, that if two complexes are
  piecewise linearly homeomorphic (that is, they have isomorphic subdivisions) then they have
  isomorphic subdivisions each obtained by a sequence of stellar subdivisions (with no welds being
  used)." This is forward-only confluence for stellar moves, up to isomorphism, and it is no longer
  open: Adiprasito–Pak prove it ("former Alexander's conjecture": Theorem 1.3 of arXiv v2, 2024;
  Theorem 1.4 of the final version, 2026). Their Theorem 1.1 is the literal version for geometric
  complexes in ℝᵈ. On p. 314: "any κ(A,B) is the composition
  of a stellar subdivision and a weld", so a 2-3 move is not forward in the stellar sense. A 1-4
  move is the stellar subdivision of a tetrahedron.
- Burton–He, arXiv:2012.02398, §3, Conjecture 8, verbatim: "For any two triangulations T and U of a
  3-manifold M, subject to Notation 6, there is a unimodal sequence of 2-3 and 3-2 moves relating T
  to U." The authors add: "This conjecture remains open." A unimodal path from T to U is a common
  2-3 descendant up to isomorphism. The obstructions of §§2–3 vanish up to isomorphism, so they do
  not contradict it. G1 and G2 are its labelled counterparts, not counterexamples to it.
- Mijatović (*Pacific J. Math.* 208 (2003); 219 (2005); *Math. Ann.* (2004)) works up to isomorphism
  and uses all four moves. Even his subdivision step uses a 3-2 move: subdividing an edge deletes it.
  Izmestiev–Joswig (arXiv:math/0108202) studies branched coverings; its linking number is that of
  loops with a branch set. Burton's two Pachner-graph papers (arXiv:1011.4169, 1110.6080) have
  isomorphism classes as nodes and undirected arcs, and the 2011 paper sets labelled
  triangulations aside explicitly.
- Lutz–Nevo, "Stellar theory for flag complexes", *Math. Scand.* 118 (2016), arXiv:1302.5197,
  Conjecture 1.4: "Two simplicial complexes ∆ and ∆′ are PL homeomorphic if and only if they have a
  common refinement by a sequence of edge subdivisions from each of them." This is open as far as
  read. It is forward-only, but by edge subdivisions, which delete edges.
- Pachner (1987, *Abh. Math. Sem. Hamburg* 57) and Pachner (1991, *Europ. J. Combin.* 12) were
  **not read in the original**. No openly available copy was found. They are covered only through
  secondary statements of their theorems (Lickorish Thm 5.9, Izmestiev–Klee–Novik
  arXiv:1512.04384 Thms 2.2 and 2.4, Capitelli–Minian arXiv:1108.4955), all of which allow
  isomorphisms and both directions. The maintainers decided on 2 Dec 2026 that these secondary statements are
  enough for this comparison; the originals are not needed.

In short: forward stellar confluence holds (Adiprasito–Pak, up to isomorphism, and literally for
geometric complexes). Forward 2-3 and 1-4 confluence fails on labelled complexes (§§2–3). The 2-3
analogue up to isomorphism (Burton–He, Conjecture 8) and the edge-subdivision version (Lutz–Nevo,
Conjecture 1.4) are open.

Nothing known means none was found; it is not proven that none exists.

Two remarks for whoever writes this up. (1) The 1-skeleton of `C₃ ⋆ C₃` is `K₆`, the
Conway–Gordon–Sachs graph: every embedding of `K₆` in `S³` contains a pair of disjoint triangles
with odd linking number (Conway–Gordon 1983, Sachs 1983; cited from memory, not reread). §3 uses that this pair is unique in `X` and that the relabelling `(0 3)`
moves it. (2) Lemma A (forward moves keep every old edge, up to isotopy rel vertices) is the step
that turns a combinatorial question into one about spatial graphs. No source stating it was found.

## 6. Follow-up: forward confluence up to relabelling

Owner's order of 3 December 2026: numbers only. Rules, cases and controls were fixed before the runs in
`pl7c-bridge/followup-plan.md`; the script is `followup.py`, its outputs `results-followup-*.txt`.

- **E1, the reduction: PASS** (MEASURED). Starring a tetrahedron is one 1-4 move; starring a triangle is
  a 1-4 then one 2-3 move; starring an edge with link of length `k` is a 1-4 move, `k − 2` 2-3 moves and
  one 3-2 move, every move legal, the result equal to the stellar subdivision as a labelled complex: all
  tetrahedra and triangles of the six spheres, and all edges of `C_k ⋆ C_k` for `k = 3, 4, 5, 6`
  (6, 24, 10, 12 edges). Control (the chain without its final 3-2 move) differs in every case.
- **E2, the local question: yes, and with labels kept: PASS** (MEASURED; the reason is on paper). The
  final 3-2 move need not be replaced at all: its inverse is a legal 2-3 move from the stellar
  subdivision `S` (the triangle `v c_k c₁` lies in exactly `a v c_k c₁` and `b v c_k c₁`, and `ab` is not
  an edge of `S`), so `S → W` in one forward step and `W` is a labelled common forward descendant of the
  starting complex `K` and of `S`. Checked on all 306 edges of the six spheres, the two counterexample
  pairs, and all eight 3-spheres with at most 7 vertices (enumerated by bistellar moves; counts 1, 2, 5,
  and 39 with 8 vertices, as known). Control (`S` lacks the edge `ab` of `K`, so it is no forward
  descendant of `K`) fails in all 306. This is the numerical confirmation of PL7a's piece p4, proven in
  Lean on `main`: `Lightlike.PR.ofComplex3_move14_eq_starAt` (a tetrahedron),
  `Lightlike.PR.ForwardMoves.exists_starAt_triangle_of_isCombManifold` (a triangle),
  `Lightlike.PR.commonForward_starAt_edge_of_isCombManifold` and `Lightlike.PR.commonForward_starAt_edge`
  (an edge: the complex and its edge subdivision have a common forward descendant), and
  `Lightlike.PR.not_forwardMoves_starAt_edge` (an edge subdivision is no forward descendant).
- **Consequence (PROXY, a paper argument).** Every stellar move `T → T'` has a common forward descendant
  of `T` and `T'`. With Adiprasito–Pak (PL homeomorphic complexes have isomorphic stellar subdivisions),
  an induction along the two chains of stellar moves shows that **(a) is equivalent to (a₀): any two
  forward descendants of one complex have isomorphic forward descendants** (a forward chain can be carried
  along an isomorphism). So (a) is a local-to-global confluence question for forward moves up to
  isomorphism; the labelled version (G1) is false (§2).
- **E3/E3b, conjecture (a): not refuted, pre-registered rule not met** (MEASURED). All pairs of
  non-isomorphic 3-spheres with 6, 7 vertices and the pair `susp-octahedron`, `C3*C5` are joined up to
  isomorphism by depth 3 (12 pairs); those levels were non-discriminating (the labelled control failed in
  fewer than 5 pairs). On all 741 pairs of the 39 spheres with 8 vertices, 681 are joined up to
  isomorphism within depth 4 per side; the labelled control fails in 521. Of the 60 unjoined pairs, 47
  differ by 5 or 6 tetrahedra and cannot be joined within depth 4 at all (equal vertex counts force equal
  numbers of 1-4 moves, so the 2-3 moves must make up the difference); the other 13 (differences 1 to 4)
  are open at this bound. No pair is shown unjoinable.
- **E3c, the 13 open pairs, deeper: pre-registered rule NOT met; no counterexample** (MEASURED). Up to
  isomorphism, with depth 2 on the side with more tetrahedra and `Δ + 2` on the other: 4 pairs joined (3
  with `Δ = 3` at depth 5, 1 with `Δ = 4` at depth 6), 9 not joined; the labelled control fails in all
  13. All 9 have as larger side one of the four 8-vertex spheres with 20 tetrahedra, which are
  neighbourly (their 1-skeleton is `K₈`, so no 2-3 move applies until a 1-4 move is made); these four
  join each other at depth 4 (E3b), so neighbourliness alone is no obstruction. The bound was weaker
  than intended: for the 7 failing pairs with `Δ ≤ 2` it allows less on the larger side than E3b's
  depth 4, so only the 2 failures with `Δ = 3, 4` are new evidence. No pair is shown unjoinable, and
  nothing here bears on (b), which is about labels.
- **E3d, the 9 pairs E3c left unjoined: PASS** (MEASURED). With equal vertex counts both sides make
  the same number of 1-4 moves, so depth `d` on the side with more tetrahedra is matched by exactly
  `d + Δ` on the other; this exact bound also accounts for the 1-4 move a neighbourly sphere must make
  first. At `d = 4` all 9 pairs are joined up to isomorphism (depth 5 on the smaller side for the 7 pairs
  with `Δ ≤ 2`, 6 and 7 for the pairs with `Δ = 3, 4`); the labelled control fails in all 9. So (a)
  holds, within finite bounds, on 694 of the 741 pairs of 8-vertex 3-spheres. The other 47 (tetrahedron
  difference 5 or 6) were excluded by counting at depth 4 in E3b and have not been searched at a bound
  that could join them.
- **E3e, those 47 pairs: PASS** (MEASURED). With the same exact bound (`d = 4`), all 47 are joined up to
  isomorphism: 35 at depth 5 and 12 at depth 6 on the smaller side, in each case equal to `Δ`, so the
  smaller sphere reaches the larger one itself, up to isomorphism, by `Δ` 2-3 moves. The labelled
  control fails in all 47. **So (a) holds, within these finite bounds, on every pair of 3-spheres with
  the same number of vertices, at most 8** (all 741 pairs with 8 vertices, the 11 with 6 and 7, and `susp-octahedron`,
  `C3*C5`), while the labelled join at depth 3 fails on 521 of the 741 pairs with 8 vertices (E3b). This is evidence for (a), not a proof, and it
  says nothing about manifolds other than `S³`.
- **E5, conjecture (a) on `S² × S¹`: PASS** (MEASURED). Ten triangulations of `S² × S¹` with 10 vertices
  and 30 tetrahedra (the fewest the randomised bistellar reduction from the staircase triangulation
  found; `s2s1-complexes.txt`), each checked to be a closed combinatorial 3-manifold with integral
  homology `ℤ, ℤ, ℤ, ℤ`. All 45 pairs are joined up to isomorphism by depth 3 per side (19 at depth 1,
  22 at depth 2, 4 at depth 3); the labelled control (depth 2) fails in 33. So (a) also holds, within
  these bounds, on the first manifold other than `S³` tested. The ten are what the reduction found, not
  a complete list.
- **E4, conjecture (b): PASS on the two discriminating levels** (MEASURED). For every permutation `φ`
  (one per distinct `φX`), `X` and `φX` are labelled-joined at depth 3 exactly when the Wu classes agree:
  `C3*C3` 10 complexes, 9 Wu-obstructed and unjoined, 1 joined; `C3*C4` 105 complexes, 62 obstructed and
  unjoined, 43 unobstructed and joined. No obstructed pair was joined. `susp-bd-tet` (15 complexes, none
  obstructed, all joined) is non-discriminating.
- **Novelty (3 December 2026).** Two further searches (forward 2-3/1-4 moves to a common descendant up to
  isomorphism; the Wu invariant with bistellar flips or triangulated 1-skeleta) found nothing beyond the
  2 December check (§5): Burton–He's unimodal results and Conjecture 8 are the nearest, and no source
  links the Wu invariant to bistellar moves. Nothing found means none was found.

## Limitations

- §§2–3 are proofs in ordinary PL topology, not Lean. Lemma A uses that a ball with a given boundary
  sphere can be replaced rel boundary (the Alexander trick), and Lemma B the invariance of linking
  numbers under homeomorphisms of a rational homology sphere. Both are standard; neither is in the
  library.
- Lemma D is argued from the diagram moves of spatial graphs; the sources on the Wu invariant were not
  read, so its use is PROXY. The Wu test is rational (`ℚ`-span); torsion is ignored, which can only miss
  an obstruction, never invent one.
- Linking numbers and crossing counts in `linking.py` are numerical (Gauss linking numbers of finely sampled polygons on
  the radially projected boundary of a convex polytope, then stereographic projection), rounded to the
  nearest integer. The largest distance from an integer was below `10⁻⁷`, and the verdicts were the same
  for two projection poles and two sample counts (MEASURED). The two counterexamples do not depend on
  them: their linking numbers are computed by hand above.
- The search compares 64-bit hashes of canonical forms; a hash collision could report a join that does
  not exist, never hide one. The obstructed pairs are reported unjoined, so collisions cannot have
  affected them.
- "Not joined at depth `d`" is evidence, not a proof, except where §2 or §3 applies.
- `S2xS1` is not a rational homology sphere, so Lemmas B and C do not apply to it as stated; its
  unjoined pairs are open.

## Open questions this raised

Two conjectures (owner, 3 December 2026; tested in `pl7c-bridge/followup-plan.md`):

- **(a) Forward confluence up to relabelling.** Any two triangulations of one closed combinatorial
  3-manifold have forward descendants (1-4 and 2-3 moves only) that are isomorphic as simplicial
  complexes.
- **(b) Wu-class completeness.** With labels kept, the Wu class of the labelled 1-skeleton is the only
  obstruction: two triangulations `A`, `B` of one 3-sphere on a common vertex set have a common forward
  descendant if and only if the two embeddings of the graph of their common labelled edges have the
  same Wu class up to one sign (Lemma D).

Further questions:

- Evidence for (b): on the six spheres the Wu class matches the search exactly, for the one-step pairs
  of G1 and the relabellings of G2 (§4), and for all relabellings of `C3*C3` and `C3*C4` (§6). A proof
  would give a combinatorial criterion for `CommonForward` with labels kept.
- Which form of the forward hypothesis does the amplitude argument actually need? `ampValues` is
  invariant under relabelling (`ampValues_subset_mapComplex3`, `Relabel.lean`), and both
  counterexamples disappear up to isomorphism. That is an observation, not a proposal; the choice is the
  maintainers'.
