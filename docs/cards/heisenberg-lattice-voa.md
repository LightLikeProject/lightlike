# Statement card: the Heisenberg and lattice vertex operator algebras (CF3 m1, m2)

| | |
|---|---|
| Result | not written yet: the milestone CF3 (v2.0), items m1 and m2 of `docs/tasks/checklists.yaml` |
| Files | to be chosen by the stream, on Mathlib's `Mathlib/Algebra/Vertex/` (`VertexOperator`, `HVertexOperator`) |
| Source | J. Lepowsky, H. Li, *Introduction to Vertex Operator Algebras and Their Representations*, Birkhäuser (2004), chapter 6; E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, AMS (2004), chapter 2 |
| Card written | 2 Dec 2026. Neither book was read (no open copy), so the comparison with the source is pending. Elsewhere in Lean (cite only, not importable here): Tau Ceti `Algebra/Lie/Heisenberg/VertexAlgebra.lean`; LeanVOA (Popov–Rastelli, arXiv:2611.06616) `VOA.heisenbergVOA`, `VOA.LatGen.latticeVOAGen` |

## 1. The source

Not read. The claims are the standard constructions: the Heisenberg (rank-one free boson) VOA with
central charge 1, and for a positive-definite even lattice L, the lattice VOA V_L with central charge rank L,
both satisfying the VOA axioms (vacuum, translation, locality or the Jacobi identity, a conformal vector
with the Virasoro relations, and a grading by L₀ with finite-dimensional pieces, bounded below).

## 2. The intended Lean statements

- p1: a structure `VertexOperatorAlgebra` (vacuum, translation operator, locality, conformal vector, grading) on
  Mathlib's `VertexOperator`, with the axiom set of Lepowsky–Li Definition 3.1.22 or Frenkel–Ben-Zvi
  §1.3 and §2.5, named in the docstring.
- m1: the Fock module of the Heisenberg algebra, with Y(a₋₁|0⟩, z) = Σ aₙ z^{−n−1} and ω = ½ a₋₁²|0⟩, is a VOA of
  central charge 1.
- m2: for a positive-definite even lattice L, the space M(1) ⊗ ℂ[L] with the vertex operators e^α twisted by a
  2-cocycle ε, with ε(α, β)ε(β, α)⁻¹ = (−1)^{⟨α,β⟩}, is a VOA of central charge rank L.

## 3. Differences

The choice of axioms (Jacobi identity or locality) and of the cocycle for V_L must be named in the docstring
when the statement is written. No difference is known.

## 3a. Open-copy statement (Dong), matches and differences

- C. Dong, *Introduction to vertex operator algebras I*, arXiv:q-alg/9504017, §3 (read):
  - Proposition 3.1: "The space M(1) = (M(1), Y, 1, ω) is a vertex operator algebra and M(1, λ) … is a complete list of
    inequivalent irreducible module[s] for M(1)". This is the Heisenberg VOA of m1.
  - Theorem 3.3: for an even positive definite lattice L, "1. (V(0), Y, 1, ω) is a simple vertex operator algebra (see [B1],
    [FLM3])". Here V(0) = V_L is the lattice VOA of m2.
- Matches m1 and m2 (the VOA axioms hold). Dong states them as results with references (Borcherds; Frenkel–Lepowsky–Meurman)
  and does not reprove them.
- Differs: Dong's statements are stronger. They add the classification of irreducible modules and rationality (Theorem 3.3
  (2)–(3)), which CF3 does not ask for.
- The comparison with Lepowsky–Li and Frenkel–Ben-Zvi (registered) stays pending.

## 4. Conjecture check

Not a conjecture: textbook theorems. The comparison is pending until a source is read at its location.
