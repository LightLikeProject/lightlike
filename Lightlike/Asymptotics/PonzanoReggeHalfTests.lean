import Lightlike.Asymptotics.PonzanoReggeHalf
import Lightlike.Asymptotics.SaddleAssemblyTests

/-!
# Trust checks for the half-integer Ponzano–Regge formula

* **Non-vacuity at a half-integer base.** The doubled spins `k = (2, 2, 2, 3, 3, 3)` are the base
  spins `(1, 1, 1, 3/2, 3/2, 3/2)`; three of them are half-integers. The four faces have even
  perimeter and satisfy the triangle inequalities, and `V²(k/2) = 23/576 > 0`, so
  `ponzanoReggeFormulaD` gives a limit there (`ponzanoReggeFormulaD_half`).
* **Agreement with the integer-spin formula.** For even doubled spins `k = 2j` the lengths
  `λ k/2 + ½` and `λ j + ½` agree (`lengthsD_two_mul`), so `PonzanoReggeFormulaD` at
  `k = (2, …, 2)` is the statement of `ponzanoReggeFormula` at `j = (1, …, 1)`
  (`ponzanoReggeFormulaD_regular`).
-/

open Filter Topology PhyslibAlpha.Sl2
open scoped Real

namespace Lightlike.Asymptotics

/-- The doubled spins `(2, 2, 2, 3, 3, 3)`, the base spins `(1, 1, 1, 3/2, 3/2, 3/2)`. -/
def kHalf : Fin 6 → ℕ := ![2, 2, 2, 3, 3, 3]

/-- Some base spin of `kHalf` is a half-integer: three of the doubled spins are odd. -/
theorem kHalf_odd : kHalf 3 % 2 = 1 ∧ kHalf 4 % 2 = 1 ∧ kHalf 5 % 2 = 1 := by decide

/-- The four faces of `kHalf` are admissible: even perimeter and the triangle inequalities. -/
theorem adm6_kHalf : Adm6 (kHalf 0) (kHalf 1) (kHalf 2) (kHalf 3) (kHalf 4) (kHalf 5) := by
  decide

/-- The squared volume of the tetrahedron with edges `kHalf/2` is positive. -/
theorem vol2_kHalf_pos :
    0 < PR.vol2 ((kHalf 0 : ℝ) / 2) ((kHalf 1 : ℝ) / 2) ((kHalf 2 : ℝ) / 2)
      ((kHalf 3 : ℝ) / 2) ((kHalf 4 : ℝ) / 2) ((kHalf 5 : ℝ) / 2) := by
  simp only [kHalf, PR.vol2]
  norm_num

/-- **Non-vacuity**: the hypotheses of `PonzanoReggeFormulaD` hold at the half-integer base
`(1, 1, 1, 3/2, 3/2, 3/2)`, which gives the limit
`√(12π √V²(ℓ)) {λ, λ, λ; 3λ/2, 3λ/2, 3λ/2} − cos(S_Regge(ℓ) + π/4) → 0`. -/
theorem ponzanoReggeFormulaD_half :
    Tendsto (fun lam : ℕ =>
      Real.sqrt (12 * π * Real.sqrt (PR.vol2 (PR.lengthsD kHalf lam 0)
          (PR.lengthsD kHalf lam 1) (PR.lengthsD kHalf lam 2) (PR.lengthsD kHalf lam 3)
          (PR.lengthsD kHalf lam 4) (PR.lengthsD kHalf lam 5))) *
        sixJSym (lam * kHalf 0) (lam * kHalf 1) (lam * kHalf 2) (lam * kHalf 3) (lam * kHalf 4)
          (lam * kHalf 5) -
        Real.cos (PR.reggeAction (PR.lengthsD kHalf lam) + π / 4)) atTop (𝓝 0) :=
  ponzanoReggeFormulaD kHalf adm6_kHalf vol2_kHalf_pos

/-- The lengths `λ k/2 + ½` for doubled spins `k = 2j` are the lengths `λ j + ½`. -/
theorem lengthsD_two_mul (j : Fin 6 → ℕ) (lam : ℕ) :
    PR.lengthsD (fun e => 2 * j e) lam = PR.lengths j lam := by
  funext e
  simp only [PR.lengthsD, PR.lengths]
  push_cast
  ring

/-- **Agreement with the integer-spin formula**: `ponzanoReggeFormulaD` at the doubled spins
`(2, …, 2)` is the limit of `ponzanoReggeFormula` at `j = (1, …, 1)`, with the lengths
`λ + ½` and the 6j symbol `{λ, …, λ}`. -/
theorem ponzanoReggeFormulaD_regular :
    Tendsto (fun lam : ℕ =>
      Real.sqrt (12 * π * Real.sqrt (PR.vol2 (PR.lengths (fun _ => 1) lam 0)
          (PR.lengths (fun _ => 1) lam 1) (PR.lengths (fun _ => 1) lam 2)
          (PR.lengths (fun _ => 1) lam 3) (PR.lengths (fun _ => 1) lam 4)
          (PR.lengths (fun _ => 1) lam 5))) * PR.sixJScaled (fun _ => 1) lam -
        Real.cos (PR.reggeAction (PR.lengths (fun _ => 1) lam) + π / 4)) atTop (𝓝 0) := by
  have h := ponzanoReggeFormulaD (fun _ => 2) (by decide)
    (by simp only [PR.vol2]; norm_num)
  refine h.congr fun lam => ?_
  have hL : PR.lengthsD (fun _ => 2) lam = PR.lengths (fun _ => 1) lam :=
    lengthsD_two_mul (fun _ => 1) lam
  rw [hL]
  simp only [PR.sixJScaled]
  congr 3 <;> ring

end Lightlike.Asymptotics
