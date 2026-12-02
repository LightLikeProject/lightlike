import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelOnto
import Lightlike.Lorentz.SL2ROddPlancherel.OddBlockSurjective
import Lightlike.Lorentz.SL2RPlancherel.EvenBlockSurjective

/-!
# The Plancherel transform of `SL(2,ℝ)` is onto, with no hypothesis

`planT_surjective` reduces the surjectivity of the Plancherel transform `planT : L²(SL(2,ℝ)) → planH` to the `C^k`
cosh approximation and the surjectivity of the odd block isometries.  The first is `coshApproxIter`, the second
`sameBlockIso_surjective` and `oppBlockIso_surjective`; so `planT` is onto (`planT_onto`), and, being `1/(2π)` times an
isometry (`norm_sq_planT`), it is a bijection of `L²(SL(2,ℝ))` onto the direct-integral target (`planT_bijective`).
-/

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- **The Plancherel transform of `SL(2,ℝ)` is onto `planH`**, with no hypothesis. -/
theorem planT_onto : Function.Surjective planT :=
  planT_surjective coshApproxIter (fun j k => sameBlockIso_surjective coshApproxIter j k)
    (fun s l => oppBlockIso_surjective coshApproxIter s l)

/-- **The Plancherel transform of `SL(2,ℝ)` is a bijection onto `planH`**: onto, and injective by the Plancherel
identity `‖planT F‖² = ∫ |F|² dμ`. -/
theorem planT_bijective : Function.Bijective planT := by
  refine ⟨fun F G h => ?_, planT_onto⟩
  have h0 : planTL (F - G) = 0 := by rw [map_sub]; exact sub_eq_zero.2 h
  have hn := norm_sq_planT (F - G)
  rw [integral_haarN_norm_sq, show planT (F - G) = planTL (F - G) from rfl, h0, norm_zero] at hn
  have : ‖F - G‖ ^ 2 = 0 := by
    have hk := normK_pos
    nlinarith [sq_nonneg ‖F - G‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

end Lightlike.Lorentz.SL2ROddPlancherel
