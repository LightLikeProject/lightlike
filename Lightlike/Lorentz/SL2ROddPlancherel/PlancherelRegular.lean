import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelEquivariantL2
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelRep

/-!
# The Plancherel transform of `SL(2,ℝ)` intertwines the left and right regular representations

For every `F ∈ L²(SL(2,ℝ))` and every `h ∈ SL(2,ℝ)` the Plancherel transform `planT` into the direct-integral target
`planH` satisfies

* `planT_regRep`: `planT (L_h F) = planU h (planT F)`, `(L_h F)(g) = F(h⁻¹ g)`, where `planU h` acts by `π_ρ(h)` on the
  first index of the `K`-type matrices of the principal series (even and odd, at the parameter `-2ρ`) and by
  `D_n^±(h)` on the first index of those of the discrete series;
* `planT_regRepR`: `planT (R_h F) = planUR h (planT F)`, `(R_h F)(g) = F(g h)`, where `planUR h` acts by
  `π_ρ(h)⁻¹ = π_ρ(h⁻¹)` and `D_n^±(h⁻¹)` on the second index.

On `L¹ ∩ L²` these are `π(L_h F) = π(h) π(F)` and `π(R_h F) = π(F) π(h)⁻¹` for the literal integrals
`π(F) = ∫ F(g) π(g) dμ(g)` (`repInt_regular`, `repInt_regularR`); the identities on all of `L²` are proved component by
component from `tieOutEven_regRep`, `tieOutOddU_regRep`, `discInt_regRep`, `discIntMinus_regRep` and their right-hand
versions, against the component formulas of `planU` and `planUR` (`planU_even`, …, `planUR_discM`).
-/

open MeasureTheory Set Filter Topology Complex Lightlike.Lorentz.SL2R
open scoped InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- **The Plancherel transform intertwines the left regular representation**: `planT (L_h F) = planU h (planT F)` for
every `F ∈ L²(SL(2,ℝ))` and every `h ∈ SL(2,ℝ)`. -/
theorem planT_regRep (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) :
    planT (regRep h F) = planU h (planT F) := by
  refine planH_ext ?_ ?_ ?_ ?_
  · refine lp.ext (funext fun p => Lp.ext ?_)
    obtain ⟨a, b⟩ := p
    filter_upwards [planU_even h (planT F) (a, b), tieOutEven_regRep h F a b] with ρ hU hT
    rw [hU]
    exact hT.tsum_eq.symm
  · refine lp.ext (funext fun p => Lp.ext ?_)
    obtain ⟨a, b⟩ := p
    filter_upwards [planU_odd h (planT F) (a, b), tieOutOddU_regRep h F a b] with ρ hU hT
    rw [hU]
    exact hT.tsum_eq.symm
  · refine lp.ext (funext fun q => ?_)
    obtain ⟨ν, j, l⟩ := q
    rw [planU_discP]
    change discCoefP (regRep h F) (ν, j, l) = ∑' k, _ * discCoefP F (ν, k, l)
    simp only [discCoefP]
    rw [← (discInt_regRep (show 2 ≤ ν + 2 by omega) h F j l).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun k => by ring
  · refine lp.ext (funext fun q => ?_)
    obtain ⟨ν, j, l⟩ := q
    rw [planU_discM]
    change discCoefM (regRep h F) (ν, j, l) = ∑' k, _ * discCoefM F (ν, k, l)
    simp only [discCoefM]
    rw [← (discIntMinus_regRep (show 2 ≤ ν + 2 by omega) h F j l).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun k => by ring

/-- **The Plancherel transform intertwines the right regular representation**: `planT (R_h F) = planUR h (planT F)`
for every `F ∈ L²(SL(2,ℝ))` and every `h ∈ SL(2,ℝ)`. -/
theorem planT_regRepR (h : SL2R) (F : Lp ℂ 2 (haarR : Measure SL2R)) :
    planT (regRepR h F) = planUR h (planT F) := by
  refine planH_ext ?_ ?_ ?_ ?_
  · refine lp.ext (funext fun p => Lp.ext ?_)
    obtain ⟨a, b⟩ := p
    filter_upwards [planUR_even h (planT F) (a, b), tieOutEven_regRepR h F a b] with ρ hU hT
    rw [hU]
    exact hT.tsum_eq.symm
  · refine lp.ext (funext fun p => Lp.ext ?_)
    obtain ⟨a, b⟩ := p
    filter_upwards [planUR_odd h (planT F) (a, b), tieOutOddU_regRepR h F a b] with ρ hU hT
    rw [hU]
    exact hT.tsum_eq.symm
  · refine lp.ext (funext fun q => ?_)
    obtain ⟨ν, j, l⟩ := q
    rw [planUR_discP]
    change discCoefP (regRepR h F) (ν, j, l) = ∑' k, discCoefP F (ν, j, k) * _
    simp only [discCoefP]
    rw [← (discInt_regRepR (show 2 ≤ ν + 2 by omega) h F j l).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun k => by ring
  · refine lp.ext (funext fun q => ?_)
    obtain ⟨ν, j, l⟩ := q
    rw [planUR_discM]
    change discCoefM (regRepR h F) (ν, j, l) = ∑' k, discCoefM F (ν, j, k) * _
    simp only [discCoefM]
    rw [← (discIntMinus_regRepR (show 2 ≤ ν + 2 by omega) h F j l).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun k => by ring

end Lightlike.Lorentz.SL2ROddPlancherel
