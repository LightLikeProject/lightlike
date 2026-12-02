import Lightlike.SU2.LieBridge
import Lightlike.SU2.Completeness
import Lightlike.Upstream.SU2Spin.Completeness
import Lightlike.Upstream.SpinReps2.LieBridge

/-!
# The spin representations of `SU(2)` here and in the vendored `SU2Spin` tree are the same

`Lightlike.SU2` and the vendored `SU2Spin` (`Lightlike/Upstream/`) build the spin-`n/2` representation of `SU(2)`
by the same construction. The definitions agree definitionally (`spinMat_eq`, `spinRep_eq`, `spinRepresentation_eq`,
`dSpin_eq`, `Ψ_eq`), so each theorem proved in both places can be taken from one of them.
-/

namespace Lightlike.SU2

theorem spinMat_eq (n : ℕ) : spinMat n = SU2Spin.spinMat n := rfl

theorem spinRep_eq (n : ℕ) : spinRep n = SU2Spin.spinRep n := rfl

theorem spinRepresentation_eq (n : ℕ) : spinRepresentation n = SU2Spin.spinRepresentation n := rfl

theorem dSpin_eq (n : ℕ) : dSpin n = SU2Spin.dSpin n := rfl

theorem Ψ_eq (n : ℕ) : Ψ n = SU2Spin.Ψ n := rfl

theorem matE_eq : matE = SU2Spin.matE := rfl

end Lightlike.SU2
