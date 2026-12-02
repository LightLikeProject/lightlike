import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.BlockSameSurjective
import Lightlike.Lorentz.SL2RPlancherel.CoshCutoffIter

/-!
# The even `K`-type block isometries of the Plancherel formula of `SL(2,ℝ)` are onto

The `C^k` approximation of even smooth compactly supported functions by functions of `cosh t`
(`exists_cosh_cutoff_approx_iter`) is exactly the hypothesis `CoshApproxIter` (`coshApproxIter`).  So the
Plancherel isometry of every same-sign even block (`blockL2_onto`) and of the continuous part of every
opposite-sign even block (`blockL2N_onto`) is onto, with no hypothesis.
-/

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

/-- The `C^k` cosh approximation holds. -/
theorem coshApproxIter : CoshApproxIter := fun h hh he T0 hs k => exists_cosh_cutoff_approx_iter h hh he T0 hs k

/-- **The Plancherel isometry of a same-sign even block is onto.** -/
theorem blockL2_onto (r l : ℕ) : Function.Surjective (blockL2 r l) := blockL2_surjective coshApproxIter r l

/-- **The Plancherel isometry of the continuous part of an opposite-sign even block is onto.** -/
theorem blockL2N_onto (s l : ℕ) : Function.Surjective (blockL2N s l) := blockL2N_surjective coshApproxIter s l

end Lightlike.Lorentz.SL2RPlancherel
