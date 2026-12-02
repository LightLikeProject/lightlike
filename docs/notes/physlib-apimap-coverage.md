# Which [TODO] lines of two Physlib API maps this library covers (2 December 2026)

**None of the 37 [TODO] lines is covered. Four are partly covered, and two more have an
ingredient here.**
The two maps are `Physlib/QFT/TopologicalFieldTheory/API-map.md` (17 [TODO] lines) and
`Physlib/LatticeQFT/API-map.md` (20), at Physlib master `511abd5` (1 December 2026).

The reading is strict:

- **covered** means a declaration on `main` states the line's claim in its generality;
- **partly** means a declaration on `main` states part of it, and what differs is said;
- **not** means nothing here states it.

A state-sum invariant of triangulated manifolds is not an Atiyah–Segal functor: it has no state
spaces, no gluing and no monoidal structure. Machinery that a proof could use, but that states
nothing the line asks, is marked **not**, with the ingredient named.

Method: each line was read in the map, and the library was searched by declaration and docstring
(grep over `Lightlike/`, and `docs/RESULTS.md`; terms below). The library declarations named
were opened. Tags: MEASURED for a grep or a file read; PROXY where noted.

## Topological field theory (17)

| # | [TODO] line, short | Verdict | In this library |
|---|---|---|---|
| 1 | The cobordism category in dimension d | not | — |
| 2 | Disjoint union makes it symmetric monoidal | not | — |
| 3 | A TFT is a symmetric monoidal functor to modules | not | — |
| 4 | State spaces are finitely generated | not | No state spaces |
| 5 | The state space of a disjoint union is the tensor product | not | — |
| 6 | A cobordism cut along a closed manifold gives the composite | not | — |
| 7 | A closed oriented d-manifold has a partition function invariant under orientation-preserving diffeomorphism | **partly** | LL-0289: the Turaev–Viro state sum at r = 3 is an invariant of closed combinatorial 3-manifolds up to PL homeomorphism. LL-0031, LL-0032: Turaev–Viro is invariant under the 2-3 and 1-4 moves at level r. LL-0068: the gauge-fixed, finite-cutoff Ooguri sum is constant along 4D Pachner chains. LL-0027: Ponzano–Regge, gauge-fixed and cut off, along chains of moves. Differences: these are invariants of triangulations under moves or PL homeomorphism, not of smooth manifolds under diffeomorphism; they are not the value of a functor; Ponzano–Regge and Ooguri depend on cutoffs. |
| 8 | Orientation reversal dualizes, with a non-degenerate pairing | not | — |
| 9 | The cylinder induces the identity | not | — |
| 10 | Z(Σ × S¹) is the rank of the state space of Σ | not | — |
| 11 | 2D TFTs over a field are commutative Frobenius algebras | not | No Frobenius algebras (the "Frobenius" hits here are the ODE Frobenius theorem and matrix norms) |
| 12 | 1D TFTs are finitely generated projective modules | not | — |
| 13 | Topological quantum mechanics on the time manifold | not | — |
| 14 | The Chern–Simons action is metric independent, gauge invariant up to integer multiples of the level, flat at its critical points | not | Planned as GC3 m1 (v2.0), which covers only the shift under large gauge transformations on ℝ³ ∪ {∞} for a trivial bundle |
| 15 | The BF action is metric independent; its equations say F = 0 and d_A B = 0 | not | Planned as GC3 m2. The Ooguri model (LL-0068) is the BF state sum, not the action |
| 16 | Wilson loops are gauge invariant and give link invariants | not | — |
| 17 | The Dijkgraaf–Witten partition function counts bundles weighted by a cocycle | not | — |

Also related, but not a [TODO] claim: the fusion ring and the S matrix of SU(2) at level r − 2,
with the Verlinde formula as an identity of the S matrix (LL-0342, LL-0343).

## Lattice QFT (20)

| # | [TODO] line, short | Verdict | In this library |
|---|---|---|---|
| 1 | The periodic hypercubic lattice | not | — |
| 2 | Oriented links with reversed links; plaquettes | not | — |
| 3 | Lattice derivatives and Laplacian, summation by parts, the continuum limit | not | — |
| 4 | The lattice Fourier transform diagonalizes the Laplacian, with eigenvalues (4/a²) Σ sin²(a p/2) | not | — |
| 5 | Scalar configurations and the lattice quartic action | not | — |
| 6 | The lattice measure; Z finite and positive for positive coupling | not | The one-site (zero-dimensional) quartic integral appears only as a formal power series in the coupling (LL-0319, LL-0320), neither as a measure nor on a lattice |
| 7 | Schwinger functions, invariant under lattice symmetries | not | — |
| 8 | The free lattice field is the centred Gaussian whose covariance inverts the massive Laplacian | **partly** | The centred Gaussian measure on ℝ^ι for any positive-semidefinite covariance S, with Wick's theorem (LL-0318) and the Feynman expansion (LL-0322, LL-0323; `Lightlike/FieldTheory/Gaussian/`). Missing: the lattice Laplacian as the covariance, and the propagator in momentum space |
| 9 | Link variables in a compact group, the gauge action by conjugation, plaquette variables | **partly** | `Lightlike.Canonical.SpinNetworkBasis.act` (`Canonical/SpinNetworkBasis/Gauge.lean`): g(src e) · h e · g(tgt e)⁻¹ on a directed graph. Differences: SU(2) only, no reversed links, no plaquettes; no catalogue entry |
| 10 | The Wilson action is gauge invariant | not | — |
| 11 | Product Haar measure weighted by e^{−S_W}; Z finite and positive | **partly** | The product Haar measure over edges, `haarPi E` (SU(2), the same folder), and the Haar products of `SpinFoam/HaarProducts.lean`. Missing: the Wilson weight and the partition function |
| 12 | Gauge-covariant coupling to a matter field | not | — |
| 13 | Wilson loops are gauge invariant; area and perimeter laws | not | Nearest: spin-network functions on SU(2) graphs and the gauge-invariant subspace `gaugeInv` (same folder), not Wilson loops on a lattice |
| 14 | Elitzur's theorem | not | — |
| 15 | The area law at strong coupling | not | — |
| 16 | Reflection positivity of the scalar and Wilson measures | not | — |
| 17 | The transfer matrix, the Hamiltonian, the spectral gap | not | — |
| 18 | The Wilson action converges to Yang–Mills, with O(a²) corrections | not | An ingredient: `Lightlike.Gauge.squareHolonomy_eq` (the holonomy of a small parallelogram is 1 + a²F + O(a³)); nothing on the action |
| 19 | Fermion doubling; Wilson fermions | not | — |
| 20 | The Nielsen–Ninomiya theorem | not | — |

## Counts

| Map | covered | partly | not |
|---|---|---|---|
| TopologicalFieldTheory | 0 | 1 (line 7) | 16 |
| LatticeQFT | 0 | 3 (lines 8, 9, 11) | 17 |

## Searched

In `Lightlike/` (`*.lean`) and `docs/RESULTS.md`: cobordism, TQFT, topological field theory,
Frobenius, Dijkgraaf, Wilson loop, Chern–Simons, BF, partition function, plaquette, Wilson action,
Elitzur, transfer matrix, reflection positivity, Nielsen, doubler, lattice Laplacian, discrete
Laplacian, Brillouin, Schwinger function, lattice gauge, area law, hypercubic, Laplacian,
Gaussian measure; and the catalogue rows of Turaev–Viro, Crane–Yetter, Ooguri and Ponzano–Regge.
