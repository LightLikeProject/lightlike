import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelL2Weights

/-!
# The discrete terms of the Plancherel formula are the matrix coefficients of the discrete series `D_n^+`

The discrete term `hsMinus n F = ∑_{j,l} |∫ F(g) ⟨ê_j, D_n(g) ê_l⟩ dg|²` of `plancherel_L2_weights` is, for the orthonormal
`K`-type basis `ê_k = kUnit hn k` of the holomorphic Bergman space (weights `n + 2k`, all of them), the Hilbert–Schmidt-type
sum of the matrix coefficients of the library's holomorphic discrete series `discreteSeries n` against `F`.  The integrals
converge absolutely for every `F ∈ L²(SL(2,ℝ))`, since the coefficients are in `L²` (Schur orthogonality), so this tie
holds for every `F ∈ L²` and not only on a dense class.  The weight `formalDegree n = (n - 1)/(8π²)` of the term is
`(n/2 - 1/2)/(4π²)`, with `n/2` the half weight of the lowest `K`-type.

Differences from the Plancherel theorem as it is stated for `L²(SL(2,ℝ))`: (3) the weight is `(n/2 - 1/2)/(4π²)` with `n/2`
the half weight, where the usual formula has `(n - 1)` for the lowest weight `n` up to the normalisation of the Haar measure.
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- **The matrix coefficient of the library's `D_n⁺` in the `K`-type basis**: `mcoef n ê_j ê_l g = ⟨ê_j, D_n⁺(g) ê_l⟩`. -/
lemma mcoef_kUnit_eq_inner {n : ℕ} (hn : 2 ≤ n) (j l : ℕ) (g : SL2R) :
    mcoef n ((kUnit hn j : holoSubmodule n) : Hn n) ((kUnit hn l : holoSubmodule n) : Hn n) g =
      ⟪kUnit hn j, discreteSeries n g (kUnit hn l)⟫_ℂ := rfl

/-- **The discrete term `hsMinus` is the Hilbert–Schmidt-type sum of the matrix coefficients of the library's holomorphic
discrete series `D_n⁺` in its `K`-type basis**, for every `F ∈ L²(SL(2,ℝ))`. -/
theorem hsMinus_eq_discreteSeries {n : ℕ} (hn : 2 ≤ n) (F : Lp ℂ 2 (haarR : Measure SL2R)) :
    hsMinus n hn F = ∑' p : ℕ × ℕ,
      ‖∫ g, ⟪kUnit hn p.1, discreteSeries n g (kUnit hn p.2)⟫_ℂ * F g ∂haarR‖ ^ 2 := rfl

/-- **The weight of the discrete term is `(n/2 - 1/2)/(4π²)`**, `n/2` the half weight of the lowest `K`-type. -/
theorem formalDegree_eq_half_weight (n : ℕ) :
    formalDegree n = (((n : ℝ) / 2) - 1 / 2) / (4 * π ^ 2) := by
  unfold formalDegree
  field_simp
  ring

end Lightlike.Lorentz.SL2ROddPlancherel
