import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.DiscreteMinusTie
import Lightlike.Lorentz.SL2ROddPlancherel.TieExtension

/-!
# The Plancherel formula of `SL(2,ℝ)` in terms of the library's representations

For every `F ∈ L²(SL(2,ℝ))` (`plancherel_tie`):
`‖F‖² = (2π)² ∑_{(a,b)} ‖T^{even}_{a,b} F‖² + (2π)² ∑_{(a,b)} ‖T^{odd}_{a,b} F‖²
  + ∑_{n ≥ 2} d_n (‖D_n⁺(F)‖²_HS + ‖D_n⁻(F)‖²_HS)`, `d_n = (n - 1)/(8π²) = (n/2 - 1/2)/(4π²)`,
where
* `T^{even}_{a,b} F = tieOutEven F (a, b) ∈ L²(0, ∞)` is, for every smooth compactly supported `f` and almost every `ρ > 0`,
  `√(ρ tanh(πρ))/(π (2π)²) · ⟨e_a, π^{even}_{-2ρ}(f) e_b⟩` (`tieOutEven_ae`), the matrix coefficient of the library's even
  principal series `principalSeries 0` in its `K`-type basis `kVecL2`, every even `K`-type `(2a, 2b)`; the same holds with
  `∫ F(g) ⟨e_a, π^{even}_{-2ρ}(g) e_b⟩ dg` for every `F ∈ L¹ ∩ L²` (`tieOutEven_ae_of_integrable`); for a general `F` it is
  the unique continuous extension (`tieOutEven_unique`);
* `T^{odd}_{a,b} F = tieOutOdd F (a, b)` likewise with `√(ρ coth(πρ))/(π (2π)²)` and the odd principal series
  `principalSeries 1` in its basis `weightL2 1` (`tieOutOdd_ae`, `tieOutOdd_ae_of_integrable`, `tieOutOdd_unique`), every odd
  `K`-type `(2a+1, 2b+1)`;
* `‖D_n^±(F)‖²_HS = hsSeries … F = ∑_{j,l} |∫ F(g) ⟨ê_j, D_n^±(g) ê_l⟩ dg|²` for the library's `discreteSeries n` and
  `discreteSeriesMinus n` in the orthonormal `K`-type basis `kUnit`, for every `F ∈ L²`.
The densities are `ρ tanh(πρ)/(π² (2π)⁴)` and `ρ coth(πρ)/(π² (2π)⁴)` (`sq_tieDensityE`, `sq_tieDensityO`).

Differences from the Plancherel theorem as it is stated for `L²(SL(2,ℝ))`: (1) the principal-series matrix coefficients are the
transform on the smooth compactly supported functions and its unique continuous extension, since `π_ν(F) = ∫ F(g) π_ν(g) dg`
is not defined by an integral for a general `F ∈ L²`; the discrete terms are literal for every `F ∈ L²`; (2) the outputs are
the block outputs of `plancherel_L2_weights` with the unimodular phase of the ladder construction removed, which does not
change their norms; (3) the discrete weight is `(n/2 - 1/2)/(4π²)` with `n/2` the half weight of the lowest `K`-type
(`formalDegree_eq_half_weight`).
Not proved: surjectivity of the transform (the unitary equivalence onto the direct integral).
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- **The Hilbert–Schmidt-type sum of a representation on the Bergman space** in the `K`-type basis:
`∑_{j,l} |∫ F(g) ⟨ê_j, D(g) ê_l⟩ dg|²`. -/
def hsSeries {n : ℕ} (hn : 2 ≤ n) (D : ContRepresentation ℂ SL2R (holoSubmodule n))
    (F : Lp ℂ 2 (haarR : Measure SL2R)) : ℝ :=
  ∑' p : ℕ × ℕ, ‖∫ g, ⟪kUnit hn p.1, D g (kUnit hn p.2)⟫_ℂ * F g ∂haarR‖ ^ 2

/-- The square of the even density: `ρ tanh(πρ) / (π² (2π)⁴)`. -/
lemma sq_tieDensityE {ρ : ℝ} (hρ : 0 ≤ ρ) :
    tieDensityE ρ ^ 2 = ρ * Real.tanh (Real.pi * ρ) / (Real.pi ^ 2 * (2 * Real.pi) ^ 4) := by
  have ht : 0 ≤ ρ * Real.tanh (Real.pi * ρ) := mul_nonneg hρ (tanh_nonneg_of_nonneg (by positivity))
  rw [tieDensityE, div_pow, Real.sq_sqrt ht]
  ring

/-- The square of the odd density: `ρ coth(πρ) / (π² (2π)⁴)`. -/
lemma sq_tieDensityO {ρ : ℝ} (hρ : 0 < ρ) :
    tieDensityO ρ ^ 2 = rhoCothR ρ / (Real.pi ^ 2 * (2 * Real.pi) ^ 4) := by
  rw [tieDensityO, div_pow, Real.sq_sqrt (rhoCothR_nonneg hρ)]
  ring

/-- **The Plancherel formula of `SL(2,ℝ)` for every `F ∈ L²`, in terms of the library's principal and discrete series.** -/
theorem plancherel_tie (F : Lp ℂ 2 (haarR : Measure SL2R)) :
    ‖F‖ ^ 2 =
      (2 * π) ^ 2 * ∑' p : ℤ × ℤ, ‖tieOutEven F p‖ ^ 2 + (2 * π) ^ 2 * ∑' p : ℤ × ℤ, ‖tieOutOdd F p‖ ^ 2 +
      ((∑' ν : ℕ, formalDegree (2 * (ν + 1)) *
            hsSeries (show 2 ≤ 2 * (ν + 1) by omega) (discreteSeries (2 * (ν + 1))) F +
          ∑' ν : ℕ, formalDegree (2 * (ν + 1)) *
            hsSeries (show 2 ≤ 2 * (ν + 1) by omega) (discreteSeriesMinus (2 * (ν + 1))) F) +
        (∑' ν : ℕ, formalDegree (2 * (ν + 1) + 1) *
            hsSeries (show 2 ≤ 2 * (ν + 1) + 1 by omega) (discreteSeries (2 * (ν + 1) + 1)) F +
          ∑' ν : ℕ, formalDegree (2 * (ν + 1) + 1) *
            hsSeries (show 2 ≤ 2 * (ν + 1) + 1 by omega) (discreteSeriesMinus (2 * (ν + 1) + 1)) F)) := by
  rw [plancherel_L2_weights F]
  simp only [norm_tieOutEven, norm_tieOutOdd, hsSeries, hsMinus_eq_discreteSeries, hsPlus_eq_discreteSeriesMinus]

end Lightlike.Lorentz.SL2ROddPlancherel
