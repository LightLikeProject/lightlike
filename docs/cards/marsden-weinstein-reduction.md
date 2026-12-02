# Statement card: Marsden–Weinstein reduction (GC4)

| | |
|---|---|
| Result | not written yet as a theorem here (constraints, Dirac brackets and linear reduction are in `Lightlike/Gauge/`); the milestone GC4 (v2.0), whose checklist is to be written. Elsewhere (cite only, not importable): Tau Ceti `existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback` (`Geometry/Symplectic/Hamiltonian/Reduction/ReducedSpace.lean`) |
| Source | A. Cannas da Silva, *Lectures on Symplectic Geometry*, LNM 1764 (the author's online edition, revised January 2006), Theorem 23.1; M. Henneaux, C. Teitelboim, *Quantization of Gauge Systems*, chapter 1 (not read) |
| Card written | 2 Dec 2026, from the author's PDF of Cannas da Silva (text extracted; Theorem 23.1 read) |

## 1. The source, word for word

Theorem 23.1 (Marsden–Weinstein–Meyer): "Let (M, ω, G, µ) be a hamiltonian G-space for a compact Lie group G. Let
i : µ⁻¹(0) ↪ M be the inclusion map. Assume that G acts freely on µ⁻¹(0). Then • the orbit space M_red = µ⁻¹(0)/G
is a manifold, • π : µ⁻¹(0) → M_red is a principal G-bundle, and • there is a symplectic form ω_red on M_red
satisfying i*ω = π*ω_red."

## 2. The intended Lean statement

For a Hamiltonian action of a Lie group G on a symplectic manifold (M, ω) with equivariant moment map µ, if G acts
freely and properly on µ⁻¹(0) (or G is compact and acts freely there), then µ⁻¹(0) is a submanifold, µ⁻¹(0)/G is a
manifold, π is a principal G-bundle, and there is a unique symplectic form ω_red with i*ω = π*ω_red.

## 3. Dictionary and differences

| Source | Milestone | Remark |
|---|---|---|
| compact G, free on µ⁻¹(0) | "a free proper action at a regular value" | The milestone's form (proper, not necessarily compact; regular value) is Marsden–Weinstein's original setting. It is more general than Theorem 23.1. A free action on µ⁻¹(0) makes 0 a regular value, so the regular-value hypothesis follows from freeness in the source. The statement names which form it proves; the compact case is a special case. |
| existence of ω_red | uniqueness too | Uniqueness follows from π being a surjective submersion. |

## 3a. A second open copy (compact case only), and the free proper case

- *Lectures on Symplectic Geometry, Poisson Geometry, Deformation Quantization and Quantum Field Theory*,
  arXiv:2012.14662, Theorem 2.9.14 ("Marsden–Weinstein [MW74]", read): for a compact Lie group G acting freely on µ⁻¹(0),
  the orbit space M_red := µ⁻¹(0)/G is a manifold, π : µ⁻¹(0) → M_red is a principal G-bundle, and there is a symplectic
  form ω_red with i*ω = π*ω_red.
- This matches the statement above (Cannas da Silva, Theorem 23.1) word for word in content. It is compact G only.
- **Still unread:** a statement for a free proper action of a non-compact group, the milestone's setting. Marsden–Weinstein
  1974 (Rep. Math. Phys.) has no open copy found. One search found lecture notes that treat the proper case, but none was
  read at a location. The comparison for the proper case stays pending. The compact case is a special case.

## 4. Conjecture check

Not a conjecture: a published theorem (Cannas da Silva Theorem 23.1, read, for compact G; Marsden–Weinstein 1974
for proper actions, not read).
