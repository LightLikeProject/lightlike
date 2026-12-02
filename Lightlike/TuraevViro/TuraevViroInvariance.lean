import Lightlike.TuraevViro.TuraevViro
import Lightlike.TuraevViro.QBiedenharnElliott
import Lightlike.TuraevViro.Reflect.QDougallAll

/-!
# The Turaev–Viro state sum is invariant under the 2-3 and 1-4 moves at every level

`turaevViro_move23` and `turaevViro_move14` take the q-Biedenharn–Elliott identity and q-orthogonality at level `r`
as hypotheses. Both are proved for every `r ≥ 2` (`qBiedenharnElliott_all`, `Refl.qOrthogonality_proved`), so the
invariance holds unconditionally.
-/

open Lightlike.Pentagon Lightlike.PR

namespace Lightlike.TV

variable {r : ℕ} (hr : 2 ≤ r)

/-- **Turaev–Viro is invariant under the 2-3 move** at every level `r ≥ 2`. -/
theorem turaevViro_move23_all {V : Type*} [DecidableEq V] (K : Complex3 V) {A B C D E : V}
    (h : IsMove23 K A B C D E) : turaevViro hr (move23 K h) = turaevViro hr K :=
  turaevViro_move23 hr (qBiedenharnElliott_all hr) K h

/-- **Turaev–Viro is invariant under the 1-4 move** at every level `r ≥ 2`. -/
theorem turaevViro_move14_all {V : Type*} [DecidableEq V] (K : Complex3 V) {A B C D E : V}
    (h : IsMove14 K A B C D E) : turaevViro hr (move14 K h) = turaevViro hr K :=
  turaevViro_move14 hr (qBiedenharnElliott_all hr) (Refl.qOrthogonality_proved hr) K h

end Lightlike.TV
