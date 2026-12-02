# Statement card: the holonomy of a small loop is the curvature to second order (GC1 m1)

| | |
|---|---|
| Result | on `main`: `Lightlike.Gauge.squareHolonomy_eq`, with `squareHolonomy_uniformField` (U(1)); the milestone GC1 (v2.0), item m1 |
| Files | `Lightlike/Gauge/Connection/SmallLoop.lean` |
| Source | M. J. D. Hamilton, *Mathematical Gauge Theory*, Springer (2017), chapter 5 (cited; not read: no open copy). The Lean docstring cites Svetlichny, eq. (62) |
| Card written | 2 Dec 2026, from the Lean file (read). Hamilton was not read, so the comparison with the cited source is pending. Updated the same day with an open-copy statement from Svetlichny, *Preparation for gauge theory*, arXiv:math-ph/9902027, eqs. (59)–(62) (read) |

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

## 3a. Open-copy statement (Svetlichny, the Lean docstring's citation), matches and differences

- Svetlichny eq. (62): "up to second order in ξ and η, parallel transport around C corresponds to multiplication by the
  group element exp(F(η, ξ)) where F(η, ξ) = dA(η, ξ) + [A(η), A(ξ)] (62)". The loop is traversed as T_{−η} T_{−ξ} T_η T_ξ:
  first ξ, then η, then back. The transport is P exp(−∫A) (59), and the text adds "Sometimes there is a factor of ½ in front
  of the second term".
- Matches the Lean statement: the same loop order (U₁ along εξ first, U₄ along −εη last), the same transport sign
  (`IsSegmentTransport`: U′ = −A U, Transport.lean line 28), and the same curvature. `curvature A x η ξ` is
  ∂_η A(ξ) − ∂_ξ A(η) + [A(η), A(ξ)] (Connection/Basic.lean line 49). exp(ε²F) = 1 + ε²F + O(ε⁴), so Svetlichny's
  second-order statement is the Lean ε² term.
- Differs: the Lean statement is stronger. It gives an explicit O(ε³) bound with a constant, for a C² connection with
  values in any normed algebra. Svetlichny states the second-order identity without an error term.
- Matches or differs from Hamilton: pending (not read).

## 4. Conjecture check

Not a conjecture: a standard result, proven here. The comparison with the cited chapter is pending.
