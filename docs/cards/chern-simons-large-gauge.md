# Statement card: Chern–Simons under large gauge transformations, and the BF field equations (GC3 m1, m2)

| | |
|---|---|
| Result | not written yet: the milestone GC3 (v2.0), items m1 and m2 of `docs/tasks/checklists.yaml` |
| Files | to be chosen by the stream (a subject folder such as `Lightlike/Gauge/ChernSimons/`) |
| Source | G. V. Dunne, *Aspects of Chern–Simons theory*, arXiv:hep-th/9902115, §2.6, eqs. (55)–(61); J. C. Baez, *An introduction to spin foam models of BF theory and quantum gravity*, arXiv:gr-qc/9905087, §2 |
| Card written | 2 Dec 2026, from the arXiv PDFs of both (text extracted; §2.6 of Dunne and §2 of Baez read). No Lean statement exists yet; §2 below is the intended form, to be locked by the maintainers |

## 1. The source, word for word

Dunne, §2.6, after the gauge transformation (57) `A_µ → g⁻¹ A_µ g + g⁻¹ ∂_µ g`:

> "We recognize, as in the abelian case, a total space-time derivative term, which vanishes in the
> action with suitable boundary conditions. However, in the nonabelian case there is a new term in
> (58), known as the winding number density of the group element g:
> w(g) = (1/24π²) ε^{µνρ} tr(g⁻¹∂_µ g g⁻¹∂_ν g g⁻¹∂_ρ g)   (59)
> With appropriate boundary conditions, the integral of w(g) is an integer - see Exercise 2.6.3.
> Thus, the Chern-Simons action changes by an additive constant under a large gauge transformation
> (i.e., one with nontrivial winding number N):
> S_CS → S_CS − 8π²κN   (60)"

and (61): "the Chern-Simons coupling parameter κ must assume discrete values κ = integer/(4π)".

Baez, §2: "The Lagrangian for BF theory is: L = tr(E ∧ F)." "… the variation of the action vanishes
for all δE and δA if and only if the following field equations hold: F = 0, d_A E = 0."

## 2. The intended Lean statements

- m1: for a smooth `A : ℝ³ → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ` with values in `su(2)` and decaying
  fast enough at infinity, and a smooth `g : ℝ³ → SU(2)` with `g → 1` at infinity, of winding
  number `N = ∫ w(g)`, `chernSimons κ (A.gaugeTransform g) = chernSimons κ A − 8 π² κ N`, where
  `chernSimons κ A = κ ∫ ε^{µνρ} tr(A_µ ∂_ν A_ρ + (2/3) A_µ A_ν A_ρ)` (Dunne's (55)); with `k = 4πκ`
  the change is `−2πkN`.
- p2: under the same hypotheses on g, `∫ w(g) ∈ ℤ`, equal to the degree of the map
  `S³ = ℝ³ ∪ {∞} → SU(2) ≅ S³`.
- m2: on a compact oriented n-manifold, or on ℝⁿ with compactly supported variations, the first
  variation of `∫ tr(B ∧ F_A)` vanishes for all `δB`, `δA` iff `F_A = 0` and `d_A B = 0`.

## 3. Dictionary and differences

| Source | Milestone | Remark |
|---|---|---|
| κ, with κ = integer/(4π) | k = 4πκ | The change `−8π²κN` is `−2πkN`. The done-when's `2πk·(winding number)` is its magnitude; the sign is the source's. |
| ℝ³ with "appropriate boundary conditions" (g → 1 at infinity) | "on S³" | The same, by one-point compactification. The Lean statement must name the decay of A and g, since the total-derivative term in (58) vanishes only under such conditions. |
| Baez's E, an (n−2)-form | the done-when's B | Notation only. |

No difference in content was found.
