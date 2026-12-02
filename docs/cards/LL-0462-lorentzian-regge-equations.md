# Statement card: the Lorentzian discrete Einstein equations (LL-0462)

| | |
|---|---|
| Result | `Lightlike.ReggeLor.lorReggeAction_stationary_iff`, entry LL-0462 (area Regge, milestone RC1 item m1) |
| File | `Lightlike/Regge/Lorentzian/ReggeEquations.lean`, line 368 |
| Source | R. D. Sorkin, *Lorentzian angles and trigonometry including lightlike vectors*, arXiv:1908.10022v2 (2019), §9: eqs. (26)–(28) (pp. 19–20) |
| Card written | 2 Dec 2026, from the rendered p. 20 and a text extraction of p. 19 of the arXiv PDF, and the Lean file named above (statement read, not the proof) |

## 1. The source, word for word

(p. 19) "each interior 2-simplex σ within Σ contributes to S the product of its area A by a defect-angle θ which is computed by adding up the dihedral angles θ_j formed at σ by the 4-simplices which meet at σ … and subtracting the result from the corresponding result for flat spacetime:

> θ = flat-value − Σ θ_j (26)"

(p. 20) "For the defect angle of a spacelike hinge σ, we thus obtain from (26),

> θ = −2πi − Σ θ_j (27)"

"The hinge-simplex σ can also be timelike … The contribution of σ to the Regge-action is once again in this case θA, the area A of σ being taken by definition to be a non-negative real number, and the defect-angle being given by

> θ = 2π − Σ θ_j (28)"

"A null hinge does not contribute to S, since its area is by definition zero."

## 2. The Lean statement, verbatim

```lean
theorem lorReggeAction_stationary_iff {K : Complex4 V} {L : Finset V → ℝ}
    (hK : LorLengthsNondeg4 K L) :
    (∀ v : Finset V → ℝ, (∀ e ∈ bdryEdges4 K, v e = 0) →
      HasDerivAt (fun τ => lorReggeAction K (lineL L v τ)) 0 0) ↔
    ∀ e ∈ intEdges4 K,
      ∑ t ∈ (intTris4 K).filter (e ⊆ ·), (lorAreaPartial L t e : ℂ) * lorDeficit K L t = 0
```

in `namespace Lightlike.ReggeLor`.
- `L` gives each edge its signed squared length.
- `LorLengthsNondeg4 K L`: no null triangle, no null tetrahedron, and every 4-simplex Lorentzian, in every labelling.
- `lineL L v τ = L + τ v`.
- `lorReggeAction K L` is the complex action Σ over interior triangles of area × `lorDeficit`, with Sorkin's complex angles.
- `lorAreaPartial L t e` is the derivative of the area of `t` in the squared length of `e`: ±(L_f + L_g − L_e)/(4√|triHL|), with the sign of the triangle's Heron expression.

## 3. Dictionary

| Lean | Meaning | Sorkin |
|---|---|---|
| `lorDeficit K L t` | the Lorentzian deficit of an interior triangle | θ of (26): (27) at a spacelike hinge, (28) at a timelike one |
| `lorReggeAction` | Σ_t A_t θ_t, complex | the Regge action, "the product of its area A by a defect-angle θ" |
| the area, non-negative | `√|Heron|` | "the area A … taken by definition to be a non-negative real number" |
| `LorLengthsNondeg4` (no null triangle) | excludes null hinges | "A null hinge does not contribute to S" |
| the right-hand side | Σ_{t ∋ e} (∂A_t/∂L_e) θ_t = 0 at every interior edge | not in the source (difference 1) |

## 4. Differences from the source

1. **The discrete equation is the library's** (kind: not in the source; named in LL-0462's note). Sorkin §9 gives the action and the Lorentzian deficits (26)–(28). He notes that angle additivity implies stationarity in the continuum, but does not write the discrete Regge equation. The equivalence `stationary ⟺ Σ (∂A/∂L) θ = 0` is proved in Lean through the Lorentzian Schläfli identity (`lorSchlaefli4_finset`), which removes the derivatives of the angles. The note records the comparison for the equation itself as pending (Sorkin 1975 and Asante–Dittrich–Padua (3.2) not read).
2. **Null simplices excluded** (kind: added hypothesis). Sorkin's §9 includes null hinges, which do not contribute, and discusses that their defect angle "must vanish" where defined. Lean's `LorLengthsNondeg4` excludes null triangles and null tetrahedra, so every angle and area derivative is defined.
3. **Variables** (kind: representation). Lean varies the signed squared lengths along lines `L + τv` with `v = 0` on the boundary, and states stationarity as a vanishing derivative at `τ = 0`. Sorkin speaks of stationarity of the action without fixing the variables.
4. **Complex action** (kind: representation, as in the source). The action takes complex values, from the `−2πi` of (27). The equation is a complex sum set to 0.

## 5. Why each hypothesis is needed

- **`LorLengthsNondeg4`.** At a null triangle the area `√|Heron|` is not differentiable (its derivative has `√|triHL|` in the denominator), and at a null tetrahedron or a non-Lorentzian 4-simplex the Lorentzian dihedral angles are not defined.
- **`v = 0` on the boundary edges.** The variations fix the boundary lengths, and the equation is stated only at the interior edges (`intEdges4`).
