import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddBlockL2
import Lightlike.Lorentz.SL2ROddPlancherel.OddSurjective

/-!
# The Plancherel isometry of every same-sign odd block

Every test function of `(0, ∞)` is the profile `sameProf G j k` of a generator (`exists_sameProf_eq`), hence the source
images are dense in `L²(0, ∞)` (`denseRange_blockE`) and the weighted transform of the same-sign block
`(1/2 + j, 1/2 + k)` extends to a linear isometry of `L²(0, ∞)` (`sameBlockIso`).
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The source images of a same-sign odd block are dense in `L²(0, ∞)`. -/
theorem denseRange_sameBlockE (j k : ℕ) : DenseRange (blockE (good_sameProf k j)) :=
  denseRange_blockE (good_sameProf k j) fun _ hH hc hsub => exists_sameProf_eq j k hH hc hsub

/-- **The Plancherel isometry of the same-sign odd block `(1/2 + j, 1/2 + k)`.** -/
def sameBlockIso (j k : ℕ) :
    Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  sameBlockL2 j k (denseRange_sameBlockE j k)

end Lightlike.Lorentz.SL2ROddPlancherel
