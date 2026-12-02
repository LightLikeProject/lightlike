# Statement card: the holonomy of a small loop is the curvature to second order (GC1 m1)

| | |
|---|---|
| Result | on `main`: `Lightlike.Gauge.squareHolonomy_eq`, with `squareHolonomy_uniformField` (U(1)); the milestone GC1 (v2.0), item m1 |
| Files | `Lightlike/Gauge/Connection/SmallLoop.lean` |
| Source | M. J. D. Hamilton, *Mathematical Gauge Theory*, Springer (2017), chapter 5 (cited; not read: no open copy). The Lean docstring cites Svetlichny, eq. (62) |
| Card written | 2 Dec 2026, from the Lean file (read). Hamilton was not read, so the comparison with the cited source is pending |

## 1. The source

Not read. The claim is standard: for a connection A on the trivial bundle over ℝⁿ, the holonomy around the
parallelogram with sides εξ, εη is 1 + ε² F(ξ, η) + O(ε³) up to the sign convention of the curvature and of the
orientation of the loop.

## 2. The Lean statement on `main`, verbatim

```lean
theorem squareHolonomy_eq {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) (x ξ η : E) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ U₁ U₂ U₃ U₄ : ℝ → 𝔄,
      IsSegmentTransport A x (ε • ξ) U₁ →
      IsSegmentTransport A (x + ε • ξ) (ε • η) U₂ →
      IsSegmentTransport A (x + ε • ξ + ε • η) (-(ε • ξ)) U₃ →
      IsSegmentTransport A (x + ε • η) (-(ε • η)) U₄ →
      ‖U₄ 1 * U₃ 1 * U₂ 1 * U₁ 1 - (1 + ε ^ 2 • curvature A x η ξ)‖ ≤ C * ε ^ 3
```

## 3. Dictionary and differences

| Standard | Lean | Remark |
|---|---|---|
| holonomy around the loop x → x+εξ → x+εξ+εη → x+εη → x | U₄ U₃ U₂ U₁ (each Uᵢ the transport along one side) | Composition order and orientation as in the docstring. |
| F(ξ, η) | `curvature A x η ξ` | The argument order (η, ξ) carries the sign convention; the review item of GC1 compares it with Hamilton. |
| a smooth connection | `ContDiff ℝ 2 A`, values in a normed algebra 𝔄 | C² suffices for the O(ε³) error. |

## 4. Conjecture check

Not a conjecture: a standard result, proven here. The comparison with the cited chapter is pending.
