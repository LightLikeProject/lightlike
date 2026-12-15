import Lightlike.Asymptotics.Tauberian.Ingham

/-!
# Kohlbecker's Tauberian theorem (statement)

**Theorem** (`kohlbecker_iff`). Let `μ` be a measure on `ℝ`, supported by `[0, ∞)` and finite on compact
sets, and `M(λ) = ∫_{[0,∞)} e^{-x/λ} dμ(x)` for `λ > 0`. For `α > 1` and `B > 0`,
`log μ[0, x] ∼ B x^{1/α}` as `x → ∞` if and only if
`log M(λ) ∼ (α - 1) (B/α)^{α/(α-1)} λ^{1/(α-1)}` as `λ → ∞`.

No integrability of `e^{-x/λ}` is assumed: in the direction `⇒` it follows from the growth of `μ[0, x]`;
in the direction `⇐` the hypothesis forces `M(λ)` to be a convergent integral for large `λ` (the Bochner
integral of a non-integrable function is `0`, whose logarithm is `0`). The case `α = 2`, direction `⇐`,
with `λ = 1/β`, is `ingham_log`.

## References

* M. Cadena, *A note on Tauberian Theorems of Exponential Type*, arXiv:1503.08793 (2015), Corollary 1.
-/

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace Lightlike.Tauberian

/-- The Laplace transform of Corollary 1 of the source, in the variable `λ`: `M(λ) = ∫_{[0,∞)} e^{-x/λ} dμ`. -/
def kohlM (μ : Measure ℝ) (lam : ℝ) : ℝ := ∫ x in Ici 0, Real.exp (-x / lam) ∂μ

/-- **Kohlbecker's Tauberian theorem**: for `μ` supported by `[0, ∞)` and finite on compact sets, `α > 1`
and `B > 0`, `log μ[0, x] ∼ B x^{1/α}` (`x → ∞`) if and only if
`log M(λ) ∼ (α - 1)(B/α)^{α/(α-1)} λ^{1/(α-1)}` (`λ → ∞`). -/
theorem kohlbecker_iff {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ] (hsupp : μ (Iio 0) = 0)
    {α B : ℝ} (hα : 1 < α) (hB : 0 < B) :
    Tendsto (fun x : ℝ => Real.log (counting μ x) / (B * x ^ (1 / α))) atTop (𝓝 1) ↔
      Tendsto (fun lam : ℝ => Real.log (kohlM μ lam) /
        ((α - 1) * (B / α) ^ (α / (α - 1)) * lam ^ (1 / (α - 1)))) atTop (𝓝 1) := by
  sorry

end Lightlike.Tauberian
