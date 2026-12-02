# Ordering independence of the Crane–Yetter state sum: numerics

**Question.** Is the Crane–Yetter value of a closed triangulated 4-manifold the same for every global order of its
vertices, exactly, or only up to a phase? Crane, Kauffman and Yetter argue that it is the same (the ordering enters
only through local conventions that cancel in a closed sum); this note measures it on small complexes.

**Answer (MEASURED).** It is the same, exactly to rounding, in every order tried, at r = 3 and at r = 4, on a complex
whose orders are not all related by symmetries, and a wrong orientation convention is detected by the same test.

Tags: MEASURED = computed by the scripts in `docs/notes/qu2-ordering-independence/`; PROXY = estimated, with the
reasoning given.

## Method

The state sum is the one of `Lightlike/TuraevViro/CraneYetter.lean`, transcribed by `scripts/oscillatory/cy_moves_check.py`
(triangle weight Δ, tetrahedron weight Δ/θθ, vertex `cyVertexLoc`, conjugated on 4-simplices whose orientation disagrees
with the order). A global order is a rank map: the complex is relabelled by it, and each 4-simplex keeps the orientation
of the manifold, so its sign relative to the order is the sign of the sorting permutation times the manifold sign
(`ordering_independence.py`). The sum over colourings is a pruned depth-first search, each tetrahedron directly after its
triangles.

Two implementations:

- `ordering_independence.py`: Python, enough for r = 3 and for the boundary of the 5-simplex at r = 4;
- `oi_sum.c` with the driver `oi_drive.py`: the same sum compiled (the weights read as tables computed by
  `cy_moves_check.py`). It agrees with the Python sum exactly on every case both can run (below) and is about 500 times
  faster.

## Complexes

- **S4**, the boundary of the 5-simplex (6 vertices, six 4-simplices). Every order of S4 is carried to every other by an
  automorphism of the complex, so invariance here is a tautology up to the orientation bookkeeping: a control of the
  harness, not evidence.
- **S4 + 1-5**, the boundary of the 5-simplex after a 1-5 move on the 4-simplex `01234` (7 vertices, ten 4-simplices).
  Its orders fall into 42 classes that are not related by automorphisms, so this is a real test.

## Results

| complex | r | orders | Z | max relative spread | note |
|---|---|---|---|---|---|
| S4 | 3 | 8 | 1024 | 0 | control |
| S4 | 4 | 8 | 1048576 = 2²⁰ | < 1e-17 | control; Python ≈ 190 s, compiled 0.4 s per order |
| S4 + 1-5 | 3 | 8 | 16384 | < 1e-32 | weights real at r = 3 |
| S4 + 1-5 | 4 | 8 | 268435456 = 2²⁸ | < 5e-13 (imaginary parts ≤ 5e-18 of Z) | compiled, 221–450 s per order |

The eight orders are the identity, the reversal and six random orders (seed 1), the same at r = 3 and r = 4. At r = 4 the
vertex weights are complex (q^{1/2} = e^{iπ/8}), so the r = 4 test is the first closed test whose terms carry phases; the
total is real, as expected for a manifold of signature 0. The ratio Z(S4 + 1-5) / Z(S4) is 16 = N⁴ at r = 3 and
256 = N⁴ at r = 4, N = r / (2 sin²(π/r)): the normalisation of the 1-5 move (MEASURED).

**Wrong-model controls (MEASURED).** Dropping the orientation transport (each 4-simplex keeps the manifold sign) breaks
the invariance: at r = 3 the values spread by 0.75 over the orders, at r = 4 they are 2²⁴, 2²⁴ and 2²⁰ for the first three
orders (spread 0.94, none equal to 2²⁸). Using positive quantum dimensions gives a cancellation to |Z| ≈ 2e-14 at r = 3, a
degenerate control.

**Local tests with phases.** For every placement of the moved vertices in the order (the 20, 15 and 6 patterns of the
3-3, 2-4 and 1-5 moves), each Pachner move holds at r = 3, 4, 5 to ≤ 4.3e-15 (`cy_moves_check.py --full`); the 1-5 rows
are ordering independence of the star of an interior vertex in each of its six positions.

## Limits

- Closed sums at r = 5 and the complex projective plane were not run. S4 + 1-5 at r = 5 needs about 1.6e13 candidate
  evaluations (Knuth's estimate of the search tree), days even compiled (PROXY); the nine-vertex triangulation of the
  complex projective plane has 174 faces against 55, far beyond. An exact contraction does not help: the elimination
  width of the factor graph (greedy min-fill) is 23 for S4 and 24 for S4 + 1-5, so a dense contraction at r = 5 costs
  about 4²⁴ operations.
- Eight orders out of 42 classes at r = 4; the classes were not enumerated.

## Bottom line

The numerics support ordering independence of the closed Crane–Yetter sum, exactly, at the highest level that can be
run (r = 4, with complex weights), with a control that the test detects; a proof of it is a separate item.
