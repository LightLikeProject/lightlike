# Statement card: BRST cohomology in degree 0 for a free action of a compact group (FT5)

| | |
|---|---|
| Result | not written yet: the milestone FT5 (v2.0); its checklist is to be written |
| Files | to be chosen by the stream; the linear reduction in `Lightlike/Gauge/` is the starting point here; Tau Ceti has the Chevalley–Eilenberg and Koszul complexes (cite only) |
| Source | M. Henneaux, C. Teitelboim, *Quantization of Gauge Systems*, Princeton (1992), chapters 14 ("BRST operator") and 17 ("Antifield formalism") |
| Card written | 2 Dec 2026. The book was not read (no open copy), so the comparison with the source is pending |

## 1. The source

Not read. The claim is the classical BRST theorem in the finite-dimensional setting (Kostant–Sternberg; Henneaux
and Teitelboim, chapter 14). For a Hamiltonian action of a compact Lie group G on a symplectic manifold M, with
moment map μ, 0 a regular value and G acting freely on μ⁻¹(0), the classical BRST cohomology in ghost number 0 is
C^∞(μ⁻¹(0))^G = C^∞(μ⁻¹(0)/G). The BRST complex is the Koszul complex of the constraints (resolving
C^∞(μ⁻¹(0))) tensored with the Chevalley–Eilenberg complex of 𝔤 (taking invariants).

## 2. The intended Lean statement

For M a finite-dimensional symplectic vector space (or manifold), G compact acting freely and in a Hamiltonian
way with moment map μ, and 0 a regular value: H⁰(BRST) ≅ (functions on μ⁻¹(0))^G, as algebras. The smooth or
polynomial setting is fixed in the docstring; the trust check is U(1) acting on ℝ² with μ = |x|²/2 − c.

## 3. Differences

The milestone says "for a free action of a compact group". The standard theorem also needs a Hamiltonian action,
0 a regular value of the moment map, and a smooth or polynomial function class. These hypotheses are implicit in
the done-when, and the statement must name them. They are not a weakening.

## 4. Conjecture check

Not a conjecture: a published theorem. The comparison is pending until the source is read at its location.
