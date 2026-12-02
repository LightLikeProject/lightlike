# Findings

New mathematical findings made while building the library: counterexamples, invariants and
statements found to be false, that no cited source states. Each entry says what was found, how
it is supported, and where the full argument and the data are.

This file is not a list of errata. Corrections of the published literature (a misprint, a wrong sign,
a missing hypothesis in a cited source) are kept apart from it. An entry here may say that a source
neither states nor refutes the finding; that is not an erratum.

Tags, as in the notes they summarise: MEASURED = computed by a script in the repository (outputs
recorded in the cited note) or a Lean declaration on `main`; PROXY = inferred, with the reasoning given
in the cited note; ASSUMPTION = unverified. "Proven on paper" means an ordinary proof in the cited
note, not a Lean proof.

Newest first.

## 2026-12 — Forward Pachner moves are neither confluent nor invariant under renaming (PL7c)

**Area:** PL, PonzanoRegge. **Full note:** [pl7c-bridge.md](pl7c-bridge.md), scripts and outputs in
[pl7c-bridge/](pl7c-bridge/). **Milestone:** PL7c (progress, not a tick).

The scoping note's route to PL7c ([pl7c-scoping.md](pl7c-scoping.md) §1.4) needs two lemmas about the
forward moves (2-3 and 1-4 moves, no inverses; `ForwardMoves` and `CommonForward` in
`Lightlike/PonzanoRegge/TriangulationIndependence/`). Both are false, over every vertex type:

- **G1, forward confluence, is false.** Take `X` the suspended octahedron, a triangulation of `S³`.
  Two 2-3 moves, through two different faces of the octahedron, both add the edge between the two
  suspension points. The two results have no common forward descendant, whatever labels the 1-4 moves
  use. Proven on paper (pl7c-bridge.md §2). MEASURED: all 112 such pairs stay unjoined to depth 4 per
  side.
- **G2, renaming, is false.** Take `X = C₃ ⋆ C₃`, the join of two 3-cycles (6 vertices, 9 tetrahedra,
  1-skeleton `K₆`), and `φ` the transposition of vertices `0` and `3`. Then `X` and `φX` have no
  common forward descendant. Proven on paper (pl7c-bridge.md §3). MEASURED: the search agrees (§4).
- **Consequence for PL7c as restated.** Each counterexample pair is two PL homeomorphic triangulations
  of `S³` on `Complex3`. So `PachnerForwardHyp Same` (`Lightlike/PonzanoRegge/TriangulationIndependence/Main.lean`)
  fails for every relation `Same` that contains the pairs of triangulations of one closed
  combinatorial 3-manifold, for an infinite vertex type and with the common complex over `V ⊕ ℕ` alike.
  What PL7c becomes is the maintainers' decision; no weaker statement is proposed here.

**The invariant.** Forward moves never remove an old edge, so a common forward descendant of `A` and
`B` gives a homeomorphism of the manifold that carries each common labelled edge of `A` to the same
edge of `B` (pl7c-bridge.md Lemma A; PROXY: standard PL topology, written out there). On a rational
homology 3-sphere such a homeomorphism keeps the linking numbers of disjoint cycles in the 1-skeleton,
up to one global sign (Lemma B, proven in the note from Lemma A). More generally it
keeps the Wu invariant of the spatial graph of common edges (Lemma D; PROXY: argued from the diagram
moves of spatial graphs, and the sources on the Wu invariant were not read). Linking numbers alone
miss some cases: they leave 12 relabellings of `C3*C4` and 30 of `C3*C5` undecided, and the Wu
invariant obstructs all of them (MEASURED).

**How well the invariant matches the search (MEASURED, pl7c-bridge.md §4).** Six triangulated
3-spheres were tested: `bd-4-simplex`, `susp-bd-tet`, `C3*C3`, `C3*C4`, `susp-octahedron`, `C3*C5`.
On each, every pair the breadth-first search leaves unjoined at the largest depth (3 or 4 per side) is
Wu-obstructed, and every pair the Wu test does not obstruct was joined. This holds for G1 (pairs of
one-step moves) and for G2 (all transpositions and 3-cycles of the labels), compared pair by pair.
No obstructed pair was ever joined, and none of the 732 automorphisms of the six spheres is
obstructed. The seventh complex, `S2xS1`, is not a rational homology sphere, so the lemmas do not apply
to it. Its 252 unjoined G1 pairs and 506 unjoined G2 relabellings are open.

**Literature.** One extended and one standard search found no source that states or refutes G1 or
G2 (pl7c-bridge.md §5). The closest result found, arXiv:2012.02398 (unimodal sequences of 2-3 and 2-0
moves between one-vertex triangulations; abstract and part of the text read, not the theorem's exact
wording), concerns generalised one-vertex triangulations without labelled vertices, so it says nothing
about G1 or G2. The obstruction lives entirely in the labels: the two complexes of each counterexample
are isomorphic. This is a new finding, not a correction of any source.

**Limitations.** The proofs are ordinary PL topology, not Lean; Lemmas A and B use standard facts
(the Alexander trick, invariance of linking numbers) that are not in the library. The Wu test is over
`ℚ`, so it ignores torsion: it can miss an obstruction but never invent one. Linking numbers in
`linking.py` are numerical, rounded to the nearest integer, with the largest distance from an integer
below `10⁻⁷`; the two counterexamples do not depend on them, since their linking numbers are computed
by hand. "Not joined at depth `d`" is evidence, not proof, except where pl7c-bridge.md §2 or §3
applies.

**Open.** Is the Wu class of the labelled 1-skeleton the only obstruction to a common forward
descendant on spheres? On the six spheres it matches the search exactly. A proof would give a
combinatorial criterion for `CommonForward` up to labels.
