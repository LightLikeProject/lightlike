# Statement card: the Kerr metric is a vacuum solution (LL-0450)

| | |
|---|---|
| Result | `Lightlike.kerr_isVacuumSolution`, entry LL-0450 (area GR, milestone GE6 item m1) |
| File | `Lightlike/GR/KerrRicci.lean`, line 480; the metric in `Lightlike/GR/Kerr.lean`, lines 28-43 |
| Source | M. Visser, *The Kerr spacetime: a brief introduction*, arXiv:0706.0622 (2007), in *The Kerr Spacetime*, Cambridge University Press (2009): §3, the vacuum statement (p. 5), and §5, the Boyer–Lindquist line element, eq. (57) (p. 14) |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (read: §3 to the first bullet list, §5 from eq. (53) to the remarks after (58), and the section titles) and the Lean files named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(§3 "Kerr's original coordinates", p. 5, about the line element (3).)

> Using symbolic manipulation software it is easy to verify that this manifold is Ricci flat, R_ab = 0, and so satisfies the vacuum Einstein field equations. Verifying this by hand is at best tedious.

(§5 "Boyer–Lindquist coordinates", p. 14.) After the coordinate changes (53), (55), (56): "Making the transformation, and dropping the BL subscript, the Kerr line-element now takes the form:"

> ds² = −(1 − 2mr/(r² + a² cos²θ)) dt² − (4mra sin²θ/(r² + a² cos²θ)) dt dφ + ((r² + a² cos²θ)/(r² − 2mr + a²)) dr² + (r² + a² cos²θ) dθ² + (r² + a² + 2mra² sin²θ/(r² + a² cos²θ)) sin²θ dφ². (57)

(p. 15) "From this we conclude that m is indeed the mass and J = ma is indeed the angular momentum."

## 2. The Lean statement, verbatim

```lean
theorem kerr_isVacuumSolution (M a : ℝ) : IsVacuumSolution 0 (kerrMetric M a) (kerrU M a)
```

in `namespace Lightlike`, with (`Lightlike/GR/Kerr.lean`)

```lean
def kerrS (y : Fin 4 → ℝ) : ℝ := y 1 ^ 2 + a ^ 2 * cos (y 2) ^ 2
def kerrD (y : Fin 4 → ℝ) : ℝ := y 1 ^ 2 - 2 * M * y 1 + a ^ 2
def kerrMetric (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(1 - 2 * M * y 1 / kerrS a y), 0, 0, -(2 * M * a * y 1 * sin (y 2) ^ 2 / kerrS a y);
     0, kerrS a y / kerrD M a y, 0, 0;
     0, 0, kerrS a y, 0;
     -(2 * M * a * y 1 * sin (y 2) ^ 2 / kerrS a y), 0, 0,
       (y 1 ^ 2 + a ^ 2 + 2 * M * a ^ 2 * y 1 * sin (y 2) ^ 2 / kerrS a y) * sin (y 2) ^ 2]
def kerrU : Set (Fin 4 → ℝ) := {y | 0 < y 1 ∧ kerrD M a y ≠ 0 ∧ 0 < y 2 ∧ y 2 < π}
```

and (`Lightlike/GR/Einstein.lean`, line 44) `IsVacuumSolution Λ g U := IsCoordMetric g U ∧ ∀ x ∈ U, ∀ μ ν, einsteinTensor g μ ν x + Λ * g x μ ν = 0`, `einsteinTensor g μ ν x = ricci g μ ν x − ½ scalarCurvature g x · g x μ ν`.

## 3. Dictionary

| Lean | Meaning | Visser |
|---|---|---|
| `y = (t, r, θ, φ)` = `(y 0, y 1, y 2, y 3)` | Boyer–Lindquist coordinates | (t, r, θ, φ) of (57) |
| `M`, `a` | mass and rotation parameter, any reals | m, a |
| `kerrS`, `kerrD` | `Σ = r² + a² cos²θ`, `Δ = r² − 2Mr + a²` | r² + a² cos²θ and r² − 2mr + a² in (57) |
| `kerrMetric` | the components of (57): `g_tt`, `g_tφ = g_φt` (half the coefficient of `dt dφ`), `g_rr`, `g_θθ`, `g_φφ` | (57), signature (−, +, +, +) |
| `kerrU` | `r > 0`, `Δ ≠ 0`, `0 < θ < π` | not stated (difference 2) |
| `IsVacuumSolution 0` | `IsCoordMetric` (non-degenerate, smooth enough) and `G_μν = 0` on `kerrU` | "Ricci flat, R_ab = 0, … vacuum Einstein field equations" |

The components agree term by term: the coefficient −4mra sin²θ/Σ of `dt dφ` in (57) is `2 g_tφ`.

## 4. Differences from the source

1. **Coordinates of the vacuum statement** (kind: representation). Visser states Ricci flatness for Kerr's original form (3) (§3) and obtains (57) by the coordinate changes (55)-(56); Lean proves `G = 0` directly for the Boyer–Lindquist components (57). Ricci flatness is coordinate independent, so the statements agree on the common domain; the coordinate change itself is not in Lean.
2. **Domain** (kind: scope, stated in the docstring). Lean proves the equations on `r > 0`, `Δ ≠ 0`, `0 < θ < π`: it excludes the axis, the horizons `Δ = 0` (where (57) is singular) and `r ≤ 0`. Visser speaks of the manifold without a domain; (57) is not defined at `Δ = 0` or on the axis either.
3. **`G = 0` against `R_ab = 0`** (kind: representation, same content). Lean's equation is `G_μν + Λ g_μν = 0` with `Λ = 0`; in dimension 4 this is equivalent to `R_μν = 0` (trace). Lean also requires `IsCoordMetric`, which rules out junk solutions such as `g = 0`.
4. **All parameters** (no difference). Lean: every real `M` and `a`. Visser's remark on m and J = ma being the mass and angular momentum is physics, not a hypothesis.
5. **Catalogue citation** (kind: citation; not fixed here). LL-0450 cites `visser-2007`, "Section 9", check "Boyer". Section 9 of the arXiv text is "Horizons"; the Boyer–Lindquist line element is §5, eq. (57), and the vacuum statement is in §3. The catalogue is not changed by this card.
6. **Reading caveat.** The text was read from a PDF text extraction (the fractions of (57) were reassembled from the layout); the rendered page was not compared.

## 5. Why each hypothesis is needed

- **`r > 0`, `Δ ≠ 0`, `0 < θ < π`.** Off this set the components (57) are undefined (`Δ = 0`, or `Σ = 0` at `r = 0`, `θ = π/2`) or the coordinates degenerate (the axis `sin θ = 0`, where `det g = 0`).
- **No hypothesis on `M`, `a`.** The Ricci tensor vanishes identically in the parameters.
