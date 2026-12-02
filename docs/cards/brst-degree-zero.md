# Statement card: BRST cohomology in degree 0 for a free action of a compact group (FT5)

| | |
|---|---|
| Result | not written yet: the milestone FT5 (v2.0); its checklist is to be written |
| Files | to be chosen by the stream; the linear reduction in `Lightlike/Gauge/` is the starting point here; Tau Ceti has the Chevalley–Eilenberg and Koszul complexes (cite only) |
| Source | M. Henneaux, C. Teitelboim, *Quantization of Gauge Systems*, Princeton (1992), chapters 14 ("BRST operator") and 17 ("Antifield formalism") |
| Card written | 2 Dec 2026. The registered book was not read (no open copy), so that comparison is pending. Updated the same day with an open-copy statement read in J. M. Figueroa-O'Farrill and T. Kimura, *Homological approach to symplectic reduction* (the author's PDF), Corollary 2.14 and Theorem 4.19 |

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

## 3a. Open-copy statement (Figueroa-O'Farrill–Kimura), matches and differences

- Corollary 2.14: "If 0 is a regular value for Φ : M → ℝᵏ the Koszul complex K(Φ) gives an acyclic resolution for
  C^∞(M₀)".
- Theorem 4.19: the cohomology of the BRST differential D is H^n_D ≅ H^n_V(M₀) for n ≥ 0, and 0 for n < 0. H_V is the
  vertical (leafwise) de Rham cohomology of the null foliation of M₀. In degree 0 it is the functions constant on the
  leaves, which is C^∞(M̃) when the foliation fibres over a manifold M̃ (their §3).
- Matches the done-when's degree-0 claim, H⁰ = the invariant functions on the constraint surface, when the gauge orbits
  are the leaves of a free action.
- Differs from it:
  - more general: first-class constraints at a regular value, with no group needed;
  - it needs 0 to be a regular value and the foliation to fibre, which the done-when leaves implicit (as §3 above
    already says).
- Matches or differs from Henneaux–Teitelboim on: pending (H–T not read).

## 4. Conjecture check

Not a conjecture: a published theorem. The comparison is pending until the source is read at its location.
