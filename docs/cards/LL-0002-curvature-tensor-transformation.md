# Statement card: the curvature transforms as a tensor under changes of coordinates (LL-0002)

| | |
|---|---|
| Result | `Lightlike.riemann_pullback`, `Lightlike.ricci_pullback`, `Lightlike.scalarCurvature_pullback`, entry LL-0002 (area Spacetime, milestone GE9 item m1) |
| File | `Lightlike/Spacetime/ChartChange.lean`, lines 470, 498, 559 |
| Source | S. M. Carroll, *Lecture Notes on General Relativity* (1997), arXiv:gr-qc/9712019, §2, eqs. (2.18)-(2.19) (p. 45) |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (read: §2 from eq. (2.17) to the paragraph after (2.19)) and the Lean file named above (statements read, not the proofs) |

## 1. The source, word for word

(§2, p. 45.)

> The transformation law for general tensors follows this same pattern of replacing the Lorentz transformation matrix used in flat space with a matrix representing more general coordinate transformations. A (k, l) tensor T can be expanded T = T^{µ₁···µk}_{ν₁···νl} ∂_{µ₁} ⊗ · · · ⊗ ∂_{µk} ⊗ dx^{ν₁} ⊗ · · · ⊗ dx^{νl}, (2.18) and under a coordinate transformation the components change according to

> T^{µ′₁···µ′k}_{ν′₁···ν′l} = (∂x^{µ′₁}/∂x^{µ₁}) · · · (∂x^{µ′k}/∂x^{µk}) (∂x^{ν₁}/∂x^{ν′₁}) · · · (∂x^{νl}/∂x^{ν′l}) T^{µ₁···µk}_{ν₁···νl}. (2.19)

## 2. The Lean statements, verbatim

```lean
theorem riemann_pullback (hg : IsCoordMetric g U) (hφ : IsChartChange φ V U) {y : Fin n → ℝ}
    (hy : y ∈ V) (m b c d : Fin n) :
    ∑ a, jac φ y m a * riemann (pullback g φ) a b c d y =
      ∑ ν, ∑ κ, ∑ l, riemann g m ν κ l (φ y) * jac φ y ν b * jac φ y κ c * jac φ y l d

theorem ricci_pullback (hg : IsCoordMetric g U) (hφ : IsChartChange φ V U) {y : Fin n → ℝ}
    (hy : y ∈ V) (b d : Fin n) :
    ricci (pullback g φ) b d y =
      ∑ ν, ∑ l, ricci g ν l (φ y) * jac φ y ν b * jac φ y l d

theorem scalarCurvature_pullback (hg : IsCoordMetric g U) (hφ : IsChartChange φ V U)
    {y : Fin n → ℝ} (hy : y ∈ V) : scalarCurvature (pullback g φ) y = scalarCurvature g (φ y)
```

in `namespace Lightlike`; `φ : V → U` a change of coordinates (`IsChartChange`: smooth with invertible Jacobian `jac φ y`), `pullback g φ` the metric in the new coordinates `y`, `riemann g a b c d x` the components R^a_{bcd} of the coordinate Riemann tensor of `g`.

## 3. Dictionary

| Lean | Carroll |
|---|---|
| `y`, `φ y` | the new coordinates x^{µ′} and the old ones x^µ |
| `jac φ y ν b = ∂φ^ν/∂y^b` | ∂x^ν/∂x^{ν′} |
| `riemann (pullback g φ) a b c d y` | R^{a′}_{b′c′d′} |
| `riemann g m ν κ l (φ y)` | R^m_{νκl} |
| the left side `∑ a, jac φ y m a * …` | (2.19) for a (1, 3) tensor multiplied by the inverse of ∂x^{µ′}/∂x^µ |

## 4. Differences from the source

1. **The upper index** (kind: representation). (2.19) for R^ρ_{σµν} has one factor ∂x^{µ′}/∂x^µ for the upper index and three ∂x^ν/∂x^{ν′} for the lower ones. Lean writes the identity multiplied through by `jac φ y`, so that it involves only the Jacobian and not its inverse; the two forms are equivalent because the Jacobian is invertible.
2. **A theorem, not a definition** (kind: stronger). Carroll states (2.19) as the transformation law that defines tensors, and asserts (p. 79) that the curvature identities hold "in any coordinates" because they are tensor equations. Lean defines the curvature in each chart by the coordinate formulas and proves that these components transform by (2.19) under every smooth change of coordinates with invertible Jacobian.
3. **Coordinates on open sets of ℝⁿ** (kind: scope). The statements are for coordinate metrics on open sets `U`, `V` of `ℝⁿ` with a chart change between them; the manifold form is LL-0570 (intrinsic curvature agrees with the coordinate curvature in every chart).
4. **Reading caveat.** The text was read from a PDF text extraction (the primes and indices of (2.19) were reassembled); the rendered page was not compared.

## 5. Why each hypothesis is needed

- **`hg : IsCoordMetric g U`.** The curvature is built from the inverse metric and its derivatives; a degenerate or non-smooth `g` has junk inverses and derivatives.
- **`hφ : IsChartChange φ V U`.** The Jacobian must be invertible (and `φ` smooth to second order) for the transformation law and for the pullback metric to be a coordinate metric.
