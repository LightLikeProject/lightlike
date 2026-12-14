import Lightlike.TemperleyLieb.TwistDual
import Lightlike.TemperleyLieb.CrossingInverse
import Lightlike.TemperleyLieb.ReflectionQ
import Lightlike.TemperleyLieb.CrossingRotate

/-!
# A vertex slides through a crossing of one of its legs

A band that crosses one leg of a vertex can be moved off the leg. The vertex slides through the crossing, and the band
then crosses the whole channel of the vertex and the other leg back, once each.

* `bundleX_mul_inv`: the inverse bundle crossing is also a right inverse, `X(s; b, m) · X⁻(s; m, b) = 1`. This is the
  transpose of `bundleX_inv_mul`.
* `bundleX_Wop`: naturality of the braiding through a dual vertex in the moving block,
  `X(0; m, e) · sh_m W(x, y; f) = W(x, y; f) · X(0; m, x + y)`, `e = x + y - 2f`. This is the transpose of
  `bundleX_Vop_crossed`.
* `legSlide_Wop`: a band crossed by the right leg of a dual vertex. The vertex slides down through the crossing, and
  the band crosses its left leg back by an inverse crossing.
* `legSlide_Vop`: a band crossed by the left leg of a vertex. The vertex slides up through the crossing, and the
  right leg crosses back.
* `twistSlide_Vop`: a band crosses both legs of a vertex, then one leg crosses a further band. The twist eigenvalue
  takes off the first crossing (`twist_Vop'`), and the vertex slides through the second.

After the slide the leg crosses nothing: these are the moves that put a band of the 15j network in standard position
(Net15jLegSlide.lean).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **The inverse bundle crossing is a right inverse**: `X(s; b, m) · X⁻(s; m, b) = 1`. -/
theorem bundleX_mul_inv (a : kˣ) (s m : ℕ) (b : ℕ) :
    bundleX (a : k) (eA a) s b m * bundleX ((a : k)⁻¹) (eA a) s m b = 1 := by
  sorry

/-- **Naturality of the braiding through a dual vertex in the moving block**:
`X(0; m, x + y - 2f) · sh_m W(x, y; f) = W(x, y; f) · X(0; m, x + y)`. -/
theorem bundleX_Wop (a : kˣ) {x y f m : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) :
    bundleX (a : k) (eA a) 0 m (x + y - 2 * f) * sh m (Wop (a ^ 2) x y f) =
      Wop (a ^ 2) x y f * bundleX (a : k) (eA a) 0 m (x + y) := by
  sorry

/-- **A dual vertex slides down through a crossing of its right leg**: the band of `c` strands crossed by the leg `y`
of `W(x, y; f)` at `P` is crossed by the channel instead, after crossing the leg `x` back. -/
theorem legSlide_Wop (a : kˣ) (P c : ℕ) {x y f : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) :
    sh P (Wop (a ^ 2) x y f) * bundleX (a : k) (eA a) (P + x) c y =
      bundleX (a : k) (eA a) P c (x + y - 2 * f) * sh (P + c) (Wop (a ^ 2) x y f) *
        bundleX ((a : k)⁻¹) (eA a) P x c := by
  sorry

/-- **A vertex slides up through a crossing of its left leg**: the band of `c` strands at `Q` crossed by the leg `x`
of `V(x, y; f)` is crossed by the channel instead, and the leg `y` crosses it back. -/
theorem legSlide_Vop (a : kˣ) (Q c : ℕ) {x y f : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) :
    bundleX (a : k) (eA a) Q c x * sh (Q + c) (Vop (a ^ 2) x y f) =
      bundleX ((a : k)⁻¹) (eA a) (Q + x) y c * sh Q (Vop (a ^ 2) x y f) *
        bundleX (a : k) (eA a) Q c (x + y - 2 * f) := by
  sorry

/-- **A twisted vertex slides through a crossing of one leg**: the legs `m, b` of `V(m, b; i)` at `R` cross, then the
leg `m` crosses a band of `x` strands. This is the twist eigenvalue times the vertex `V(b, m; i)` after its channel
crossed the band, with the leg `b` crossing the band back. -/
theorem twistSlide_Vop (a : kˣ) (R x : ℕ) {m b i : ℕ} (him : i ≤ m) (hib : i ≤ b) {N : ℕ}
    (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : m + b + 2 ≤ N) :
    bundleX (a : k) (eA a) (R + b) m x * (bundleX (a : k) (eA a) R m b * sh R (Vop (a ^ 2) m b i)) =
      twistEig a m b i • (bundleX ((a : k)⁻¹) (eA a) R x b * sh (R + x) (Vop (a ^ 2) b m i) *
        bundleX (a : k) (eA a) R (m + b - 2 * i) x) := by
  sorry

end Lightlike.TemperleyLieb
