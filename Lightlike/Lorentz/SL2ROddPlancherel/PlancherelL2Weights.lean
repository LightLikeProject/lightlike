import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelL2
import Lightlike.Lorentz.SL2RPlancherel.DiscreteBarWeights

/-!
# The Plancherel formula for `L²(SL(2,ℝ))` with the formal degrees

The discrete terms of `plancherel_L2` are the squared norms of the projections onto the isotypic subspaces of the holomorphic and
antiholomorphic discrete series `D_n^±`, `n = 2ν + 2` (even) and `n = 2ν + 3` (odd); each is `d_n = (n - 1)/(8π²)` times the
Hilbert–Schmidt-type sum `∑_{j,l} |∫ F(g) ⟨ê_j, D_n(g) ê_l⟩ dg|²` of the matrix coefficients (`plancherel_L2_weights`).
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The Hilbert–Schmidt-type sum of the matrix coefficients of `D_n` against `F`: `∑_{j,l} |∫ F(g) ⟨ê_j, D_n(g) ê_l⟩ dg|²`. -/
def hsMinus (n : ℕ) (hn : 2 ≤ n) (F : Lp ℂ 2 (haarR : Measure SL2R)) : ℝ :=
  ∑' p : ℕ × ℕ, ‖∫ g, mcoef n ((kUnit hn p.1 : holoSubmodule n) : Hn n)
    ((kUnit hn p.2 : holoSubmodule n) : Hn n) g * F g ∂haarR‖ ^ 2

/-- The same with the conjugate coefficients: `∑_{j,l} |∫ F(g) conj ⟨ê_j, D_n(g) ê_l⟩ dg|²`. -/
def hsPlus (n : ℕ) (hn : 2 ≤ n) (F : Lp ℂ 2 (haarR : Measure SL2R)) : ℝ :=
  ∑' p : ℕ × ℕ, ‖∫ g, (starRingEnd ℂ) (mcoef n ((kUnit hn p.1 : holoSubmodule n) : Hn n)
    ((kUnit hn p.2 : holoSubmodule n) : Hn n) g) * F g ∂haarR‖ ^ 2

/-- **The Plancherel formula for every `F ∈ L²(SL(2,ℝ))`, with the formal degrees of the discrete series.** -/
theorem plancherel_L2_weights (F : Lp ℂ 2 haarR) :
    ‖F‖ ^ 2 =
      (2 * π) ^ 2 * ∑' p : ℤ × ℤ, ‖evenOut F p‖ ^ 2 + (2 * π) ^ 2 * ∑' p : ℤ × ℤ, ‖oddOut F p‖ ^ 2 +
      ((∑' ν : ℕ, formalDegree (2 * (ν + 1)) * hsMinus (2 * (ν + 1)) (by omega) F +
          ∑' ν : ℕ, formalDegree (2 * (ν + 1)) * hsPlus (2 * (ν + 1)) (by omega) F) +
        (∑' ν : ℕ, formalDegree (2 * (ν + 1) + 1) * hsMinus (2 * (ν + 1) + 1) (by omega) F +
          ∑' ν : ℕ, formalDegree (2 * (ν + 1) + 1) * hsPlus (2 * (ν + 1) + 1) (by omega) F)) := by
  have hE1 : ∑' ν : ℕ, ‖(discreteSpaceBar (show 2 ≤ 2 * (ν + 1) by omega)).starProjection F‖ ^ 2 =
      ∑' ν : ℕ, formalDegree (2 * (ν + 1)) * hsMinus (2 * (ν + 1)) (by omega) F :=
    tsum_congr fun ν => norm_sq_starProjection_discreteBar_eq _ F
  have hE2 : ∑' ν : ℕ, ‖(discreteSpace (show 2 ≤ 2 * (ν + 1) by omega)).starProjection F‖ ^ 2 =
      ∑' ν : ℕ, formalDegree (2 * (ν + 1)) * hsPlus (2 * (ν + 1)) (by omega) F :=
    tsum_congr fun ν => norm_sq_starProjection_discrete_eq _ F
  have hO1 : ∑' ν : ℕ, ‖(discreteSpaceBar (show 2 ≤ 2 * (ν + 1) + 1 by omega)).starProjection F‖ ^ 2 =
      ∑' ν : ℕ, formalDegree (2 * (ν + 1) + 1) * hsMinus (2 * (ν + 1) + 1) (by omega) F :=
    tsum_congr fun ν => norm_sq_starProjection_discreteBar_eq _ F
  have hO2 : ∑' ν : ℕ, ‖(discreteSpace (show 2 ≤ 2 * (ν + 1) + 1 by omega)).starProjection F‖ ^ 2 =
      ∑' ν : ℕ, formalDegree (2 * (ν + 1) + 1) * hsPlus (2 * (ν + 1) + 1) (by omega) F :=
    tsum_congr fun ν => norm_sq_starProjection_discrete_eq _ F
  rw [plancherel_L2 F, hE1, hE2, hO1, hO2]

end Lightlike.Lorentz.SL2ROddPlancherel
