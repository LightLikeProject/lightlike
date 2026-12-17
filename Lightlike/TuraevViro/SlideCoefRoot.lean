import Mathlib
import Lightlike.TuraevViro.LadderCoefRoot
import Lightlike.TemperleyLieb.KLThetaSymm

/-!
# The handle-slide coefficient at the root of unity

Fusing a band `b` beside a band `a` into the channel `d = a + b - 2i` carries the coefficient
`Δ_a / κ(a, b; i)`; fusing it beside `d` back into `a = d + b - 2j` carries `Δ_d / κ(d, b; j)`. At the root of unity,
for a triad within the level, the bubble coefficient is the theta net over the channel's loop value
(`kapRec_root`), and the two coefficients agree because the theta net is symmetric
(`deltaKL_div_theta_div_comm`).

## Main results

* `deltaKL_div_kapRec_slide_root`: `Δ_a / κ(a, b; i) = Δ_d / κ(d, b; j)` at the root, for `qAdm r a b d`.
-/

namespace Lightlike.TV

open Lightlike.TemperleyLieb Lightlike.Pentagon

section root

variable {r : ℕ} {θ₀ : ℝ}

/-- **The handle-slide coefficient at the root of unity**: for a triad `(a, b, d)` within the level, with
`d = a + b - 2i` and `a = d + b - 2j`, the coefficient of fusing `b` beside `a` into `d` equals that of fusing `b`
beside `d` into `a`: `Δ_a / κ(a, b; i) = Δ_d / κ(d, b; j)`. -/
theorem deltaKL_div_kapRec_slide_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {a b d i j : ℕ}
    (hia : i ≤ a) (hib : i ≤ b) (hjd : j ≤ d) (hjb : j ≤ b) (hd : d = a + b - 2 * i) (ha : a = d + b - 2 * j)
    (h : qAdm r a b d) :
    deltaKL (qE θ₀) a / kapRec (qE θ₀) a b i = deltaKL (qE θ₀) d / kapRec (qE θ₀) d b j := by
  have h1 : qAdm r a b (a + b - 2 * i) := hd ▸ h
  have h2 : qAdm r d b (d + b - 2 * j) := by
    rw [← ha]; unfold qAdm Tri at h ⊢; omega
  rw [kapRec_root hθ₀ hr hia hib h1, kapRec_root hθ₀ hr hjd hjb h2, ← hd, ← ha]
  exact deltaKL_div_theta_div_comm (qE θ₀) a b d

end root

end Lightlike.TV
