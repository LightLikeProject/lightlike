import Lightlike.TuraevViro.CraneYetterCrossRemove

/-!
# Sliding an inverse bundle crossing across a dual vertex from the left

The dual vertex `W(x, y; f)` fuses the bands `x`, `y` into the band `e = x + y - 2f`. A band of `c` strands that crosses
the two legs of `W` from the left, with the inverse crossing, crosses its channel instead
(`bundleX_Wop_inv`): `X⁻(0; c, e) · sh_c W(x, y; f) = W(x, y; f) · X⁻(0; c, x + y)`.

The proof is the naturality of the crossing through `W` in the crossed block (`bundleX_Wop_crossed`) between the
inverse crossings, which cancel the crossing on one side (`bundleX_inv_mul`) and on the other
(`bundleX_mul_inv`, the bundle crossing times the inverse bundle crossing).

## Main results

* `bundleX_Wop_inv`: the inverse crossing of a band from the left passes the dual vertex.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **A band of `c` strands crosses the legs of a dual vertex from the left, with the inverse crossing, as it crosses
its channel**: `X⁻(0; c, e) · sh_c W(x, y; f) = W(x, y; f) · X⁻(0; c, x + y)`, `e = x + y - 2f`. -/
theorem bundleX_Wop_inv (a : kˣ) {x y f c : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) :
    bundleX ((a : k)⁻¹) (eA a) 0 c (x + y - 2 * f) * sh c (Wop (a ^ 2) x y f) =
      Wop (a ^ 2) x y f * bundleX ((a : k)⁻¹) (eA a) 0 c (x + y) := by
  have E := bundleX_Wop_crossed (k := k) a (n := c) hfx hfy
  have h1 := bundleX_inv_mul (k := k) a 0 (x + y - 2 * f) c
  have h2 := bundleX_mul_inv (k := k) a 0 (x + y) c
  calc bundleX ((a : k)⁻¹) (eA a) 0 c (x + y - 2 * f) * sh c (Wop (a ^ 2) x y f)
      = bundleX ((a : k)⁻¹) (eA a) 0 c (x + y - 2 * f) * sh c (Wop (a ^ 2) x y f) *
          (bundleX (a : k) (eA a) 0 (x + y) c * bundleX ((a : k)⁻¹) (eA a) 0 c (x + y)) := by rw [h2, mul_one]
    _ = bundleX ((a : k)⁻¹) (eA a) 0 c (x + y - 2 * f) *
          (sh c (Wop (a ^ 2) x y f) * bundleX (a : k) (eA a) 0 (x + y) c) *
          bundleX ((a : k)⁻¹) (eA a) 0 c (x + y) := by simp only [mul_assoc]
    _ = bundleX ((a : k)⁻¹) (eA a) 0 c (x + y - 2 * f) *
          (bundleX (a : k) (eA a) 0 (x + y - 2 * f) c * Wop (a ^ 2) x y f) *
          bundleX ((a : k)⁻¹) (eA a) 0 c (x + y) := by rw [E]
    _ = (bundleX ((a : k)⁻¹) (eA a) 0 c (x + y - 2 * f) * bundleX (a : k) (eA a) 0 (x + y - 2 * f) c) *
          Wop (a ^ 2) x y f * bundleX ((a : k)⁻¹) (eA a) 0 c (x + y) := by simp only [mul_assoc]
    _ = Wop (a ^ 2) x y f * bundleX ((a : k)⁻¹) (eA a) 0 c (x + y) := by rw [h1, one_mul]

end Lightlike.TemperleyLieb
