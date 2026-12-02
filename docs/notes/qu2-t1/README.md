# QU2 t1: the Crane–Yetter invariant of S⁴ and CP² against Crane–Kauffman–Yetter

Question: does the state sum `craneYetter r K o` on concrete triangulations of S⁴ and CP² equal the closed form
CY(W) = N^{χ(W)/2} κ^{σ(W)} (Crane, Kauffman, Yetter, JKTR 6 (1997) 177, Proposition 6.2; also "Evaluating the
Crane–Yetter invariant", hep-th/9309063, §IV), with κ = exp(iπ(−3 − r²)/(2r) − iπ/4) and N = r/(2 sin²(π/r))?

## Triangulations
- S⁴: the boundary of the 5-simplex.
- CP²₉: the 9-vertex triangulation of Kühnel and Banchoff (36 4-simplices: twelve and their orbits under
  (147)(258)(369), arXiv:2205.00595 §4), `cp2_9.py`. Checked: f-vector (9, 36, 84, 90, 36), χ = 3, closed
  pseudomanifold, orientable, vertex links with χ = 0.
- Signature: b₂ = 1, and for the orientation `cp2_9.sign` the cup square ⟨z ∪ z, [W]⟩ of a rational 2-cocycle off the
  coboundaries is negative (20 random cocycles agree), so σ = −1 there; the Lean orientation `oCP2` is the opposite one,
  σ = +1 (`cp2_signature.py`).

## Numerics
| W | r | method | CY | closed form | rel. error | control N^χ | control κ^{−σ} |
|---|---|---|---|---|---|---|---|
| S⁴ | 3 | compiled sum (`cp2_drive.py`, `oi_sum.c`) | 2 | 2 | 2e-15 | 0.50 | – |
| S⁴ | 4 | compiled sum | 4 | 4 | 7e-16 | 0.75 | – |
| CP²₉, σ = +1 | 3 | exact ℤ/2 Gauss sum (`cp2_gauss.py`) | 2 − 2i | 2 − 2i | 6e-15 | 0.79 | 1.41 |
| CP²₉, σ = −1 | 3 | exact ℤ/2 Gauss sum | 2 + 2i | 2 + 2i | 6e-15 | 0.79 | 1.41 |

- The Gauss sum: the colourings of nonzero weight form a ℤ/2 space of dimension 29 on which the weight is i^{q} for a
  quadratic form q (0 mismatches at 3000 random points; the elimination agrees with brute force on 400 random forms).
- CP²₉ at r = 4 is not evaluated: the colouring graph has elimination width about 87 (`tw.py`), and colour 1 is not
  abelian at r = 4.

## Lean (r = 3)
- The local vertex phase is not quadratic in its six bits; what is local is the change under an edge move, which splits
  over the three tetrahedra through the edge (`gen_K.py` solves for the tetrahedron terms over ℤ/4 from the tables of
  `CraneYetterThreeModel`; all 1280 local equations hold and the pairing sum is 2 in all 48 cases).
- `gen_cp2_data.py` writes the free triangles, the certificates of the theta relations and the basis of ℤ/2²⁹ used by
  `CraneYetterCP2Support` and `CraneYetterCP2Sum`.

## Limitations
- The Lean statement is at r = 3 only. The closed form holds for every r ≥ 3; all r would need Roberts' chain-mail or
  Kirby calculus from a triangulation.
- The signature of `oCP2` is computed here, not in Lean.

## Usage
`cc -O2 -o vtab vtab.c -lm && cc -O2 -o oi_sum oi_sum.c -lm`, then for example
`python3 -I cp2_gauss.py <dir of cy_moves_check.py> <dir of ordering_independence.py> CP2 3000`
(numpy; `cy_moves_check.py` is in `scripts/oscillatory`).
