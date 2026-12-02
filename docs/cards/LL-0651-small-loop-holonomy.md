# Statement card: the holonomy of a small parallelogram (LL-0651)

| | |
|---|---|
| Result | `Lightlike.Gauge.squareHolonomy_eq`, entry LL-0651 (area Gauge, milestone GC1 item m1) |
| File | `Lightlike/Gauge/Connection/SmallLoop.lean`, line 728; definitions `curvature` (`Lightlike/Gauge/Connection/Basic.lean`, line 49) and `IsSegmentTransport` (`Lightlike/Gauge/Connection/Transport.lean`, line 28) |
| Source | Registered: B. Hamilton, *Mathematical Gauge Theory*, Springer (2017), chapter 5 (not read: no open copy). Compared here with G. Svetlichny, *Preparation for Gauge Theory*, arXiv:math-ph/9902027v1, eqs. (58)–(62) (printed pp. 41–42), the source the module docstring follows; it is not in the source registry |
| Card written | 2 Dec 2026, from the rendered pp. 41–42 of the arXiv PDF and the Lean files named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(p. 41) "For a vector bundle we can take V = W = F, and denote now by Γ = Σᵢ Γᵢ dxⁱ the End(F)-valued connection 1-form. Consider once again parallel transport along the rectangle C used above. For the first leg of this we have the following parallel transport operator

> P exp(−∫_{C₁} Γ) (59)

where C₁ is the first segment of the path, from x₀ to x₁."

(p. 42) "As before, up to second order in ξ and η, we must calculate T^{(3)}_{−η} T^{(2)}_{−ξ} T^{(1)}_{η} T^{(0)}_{ξ}, where again the superscript in T^{(k)} means that all functions must be evaluated at the vertex point x_k. […] the result, to second order is exp(R(η, ξ)) where

> R(η, ξ) = dΓ(η, ξ) + [Γ(η), Γ(ξ)] (60)

[…] For the case of a principal G-bundle one has the group element P exp(−∫_{C₁} A) instead of (59). Proceeding in an entirely analogous manner, using again the Baker-Campbell-Hausdorff formula, we conclude that up to second order in ξ and η, parallel transport around C corresponds to multiplication by the group element exp(F(η, ξ)) where

> F(η, ξ) = dA(η, ξ) + [A(η), A(ξ)] (62)

defining thus a 𝔤-valued 2-form in U called the *curvature* 2-form."

The rectangle C and its vertices x₀, …, x₃ are introduced earlier in Svetlichny's §4 ("the rectangle C used above"); that page was not re-read for this card. The leg order is the one of the product: ξ, then η, then −ξ, then −η.

## 2. The Lean statement, verbatim

```lean
def curvature (A : E → E →L[ℝ] 𝔄) (x η ξ : E) : 𝔄 :=
  (fderiv ℝ A x η) ξ - (fderiv ℝ A x ξ) η + (A x η * A x ξ - A x ξ * A x η)

def IsSegmentTransport (A : E → E →L[ℝ] 𝔄) (x ξ : E) (U : ℝ → 𝔄) : Prop :=
  U 0 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (-(A (x + t • ξ) ξ * U t)) (Icc 0 1) t

theorem squareHolonomy_eq {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) (x ξ η : E) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ U₁ U₂ U₃ U₄ : ℝ → 𝔄,
      IsSegmentTransport A x (ε • ξ) U₁ →
      IsSegmentTransport A (x + ε • ξ) (ε • η) U₂ →
      IsSegmentTransport A (x + ε • ξ + ε • η) (-(ε • ξ)) U₃ →
      IsSegmentTransport A (x + ε • η) (-(ε • η)) U₄ →
      ‖U₄ 1 * U₃ 1 * U₂ 1 * U₁ 1 - (1 + ε ^ 2 • curvature A x η ξ)‖ ≤ C * ε ^ 3
```

`E` is a real normed space and `𝔄` a complete normed real algebra with `‖1‖ = 1`.

## 3. Dictionary

| Lean | Meaning | Svetlichny |
|---|---|---|
| `A : E → E →L[ℝ] 𝔄` | a connection 1-form on `E` with values in the algebra `𝔄` | A (𝔤-valued) or Γ (End(F)-valued) |
| `IsSegmentTransport A x ξ U` | `U(0) = 1`, `U′(t) = −A(x + tξ)(ξ) U(t)` on `[0, 1]` | P exp(−∫_{C₁} A) along the leg from x in the direction ξ, (59) |
| `U₄ 1 * U₃ 1 * U₂ 1 * U₁ 1` | transport around `x → x + εξ → x + εξ + εη → x + εη → x` | T_{−η} T_{−ξ} T_η T_ξ |
| `curvature A x η ξ` | `∂_η A(ξ) − ∂_ξ A(η) + [A(η), A(ξ)]` at `x` | F(η, ξ) = dA(η, ξ) + [A(η), A(ξ)], (62) |
| `1 + ε² F(η, ξ)` up to `C ε³` | the second-order expansion | exp(F(η, ξ)) "up to second order in ξ and η" |

## 4. Differences from the source

1. **A proved remainder** (kind: stronger form). Svetlichny computes "up to second order", formally, with the Baker–Campbell–Hausdorff formula (58). Lean proves an explicit bound `‖holonomy − (1 + ε² F(η, ξ))‖ ≤ C ε³` for all small `ε`, for every choice of transports solving the leg equations. `exp(ε² F) = 1 + ε² F + O(ε⁴)`, so the two second-order statements agree.
2. **The setting** (kind: representation). Svetlichny works in a local trivialization of a principal bundle (𝔤-valued A) or a vector bundle (End(F)-valued Γ). Lean takes `A` with values in a complete normed algebra on a normed space `E`, which covers matrix groups (𝔄 = matrices) and End(F) for finite-dimensional F; a Lie algebra that is not a matrix algebra enters only through a representation.
3. **Regularity** (kind: hypothesis). Lean assumes `A` of class `C²` on all of `E` (`hA : ContDiff ℝ 2 A`); Svetlichny assumes the smoothness of his setting without stating an order.
4. **Sign and ordering** (no difference). Both use the transport equation with `−A` (Svetlichny's (59), and his (55), dg/dt = −A(x(t))(x′(t))·g, read in the text extraction), the leg order ξ, η, −ξ, −η, and the result F(η, ξ) with the second leg first. An independent abelian hand check (holonomy `exp(−∮A) ≈ 1 − ε²(∂_ξ A_η − ∂_η A_ξ)`) agrees with Lean's `curvature A x η ξ`; this is a PROXY check, abelian case only.
5. **The registered source not compared** (kind: pending). The catalogue cites Hamilton, chapter 5, which was not read at a cited location; that comparison is pending. Svetlichny is not in the source registry.

## 5. Why each hypothesis is needed

- **`hA : ContDiff ℝ 2 A`.** The proof expands the integral of `A` along each leg to second order with a third-order remainder (`taylor_leg`, step 3 of the module docstring), which uses a bound on the second derivative of `A` near `x`. Whether a `C¹` connection still gives an `O(ε³)` remainder is not examined here.
- **`IsSegmentTransport` for each leg.** The holonomy is defined through the transports. The theorem holds for every solution of the leg equations, so it does not depend on a choice; existence is `exists_segmentTransport` (`Transport.lean`).
- **`0 < ε ≤ ε₀`.** The bound is a small-loop statement: the bootstrap estimate `‖U t − 1‖ ≤ 2mt` (`norm_sub_one_le`, step 1 of the docstring) needs `‖A(x + tξ) ξ‖ ≤ 1/2` along each leg, which holds for small `ε`.
- **`CompleteSpace 𝔄`, `NormOneClass 𝔄`.** They are section assumptions of `SmallLoop.lean`, used by the integral form of the transport and the norm estimates of step 1; the card does not test which step fails without them.
