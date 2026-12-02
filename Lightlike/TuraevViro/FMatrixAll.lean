import Lightlike.TuraevViro.FMatrix
import Lightlike.TuraevViro.QBiedenharnElliott

/-!
# The pentagon equation of the F-matrices at every level

The pentagon equation of the F-matrices of `U_q(sl₂)` at `q = e^{iπ/r}` (`fMat_pentagon`) is conditional on the
q-Biedenharn–Elliott identity, which holds at every level `r ≥ 2` (`qBiedenharnElliott_all`). So the pentagon holds
unconditionally at every level (`fMat_pentagon_all`).
-/

namespace Lightlike.TV

open Finset

/-- **The pentagon equation of the F-matrices at every level `r ≥ 2`**, with no hypothesis: for all colours,
`F^{pcd}_e[g, l] F^{abl}_e[p, k] = Σ_{h < r - 1} F^{abc}_g[p, h] F^{ahd}_e[g, k] F^{bcd}_k[h, l]`. -/
theorem fMat_pentagon_all {r : ℕ} (hr : 2 ≤ r) (a b c d e p g k l : ℕ) :
    fMat r p c d e g l * fMat r a b l e p k =
      ∑ h ∈ range (r - 1), fMat r a b c g p h * fMat r a h d e g k * fMat r b c d k h l :=
  fMat_pentagon hr (qBiedenharnElliott_all hr) a b c d e p g k l

end Lightlike.TV
