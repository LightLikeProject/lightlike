import Mathlib
import Lightlike.TemperleyLieb.VertexBend

/-!
# Bending the channel of a dual vertex down

The channel of the dual vertex `W(x, y; g)` (`c = x + y - 2g` strands) capped against `c` strands beside it is the
dual vertex of the rotated legs, capped against the far input: on the left (`nestCap_Wop_channel_left`)

`N*(0, c) · sh_c W(x, y; g) = N*(0, y) · W(c, x; x - g)`,

and on the right (`nestCap_Wop_channel_right`) `N*(0, c) · W(x, y; g) = N*(0, x) · sh_x W(y, c; y - g)`. Both sides
are the same planar pairing of the caps (`nestCap_add` and one commutation) with the projectors moved to the inputs
(`nestCap_mul_jwAt_slide`).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **The channel of a dual vertex bent down on its left**: `N*(0, c) · sh_c W(x, y; g) = N*(0, y) · W(c, x; x - g)`. -/
theorem nestCap_Wop_channel_left (q : kˣ) {x y g : ℕ} (hgx : g ≤ x) (hgy : g ≤ y)
    (hd : ∀ j, j < x + y → chebD (loopVal q) j ≠ 0) :
    nestCap q 0 (x + y - 2 * g) * sh (x + y - 2 * g) (Wop q x y g) =
      (nestCap q 0 y * Wop q (x + y - 2 * g) x (x - g) : Module.End k (ModelSpace k)) := by
  set c := x + y - 2 * g with hc
  -- the cap word
  have hcap : (nestCap q 0 c : Module.End k (ModelSpace k)) * nestCap q (x - g + c) g =
      nestCap q 0 y * nestCap q (y - g) (x - g) := by
    have h1 : (nestCap q 0 c : Module.End k (ModelSpace k)) = nestCap q 0 (y - g) * nestCap q (y - g) (x - g) := by
      rw [show (nestCap q (y - g) (x - g) : Module.End k (ModelSpace k)) = nestCap q (0 + (y - g)) (x - g) by
        rw [zero_add], ← nestCap_add, show y - g + (x - g) = c by omega]
    have h2 : (nestCap q 0 y : Module.End k (ModelSpace k)) = nestCap q 0 (y - g) * nestCap q (y - g) g := by
      rw [show (nestCap q (y - g) g : Module.End k (ModelSpace k)) = nestCap q (0 + (y - g)) g by rw [zero_add],
        ← nestCap_add, show y - g + g = y by omega]
    have h3 : nestCap q (y - g) (x - g) * nestCap q (x - g + c) g =
        (nestCap q (y - g) g * nestCap q (y - g) (x - g) : Module.End k (ModelSpace k)) := by
      have := nestCap_comm_sh (k := k) q (le_refl (y - g)) (nestCap q 0 g) (x - g)
      rwa [sh_nestCap, sh_nestCap, zero_add, zero_add, show y - g + 2 * (x - g) = x - g + c by omega] at this
    rw [h1, mul_assoc, h3, ← mul_assoc, ← h2]
  have hsL := nestCap_mul_jwAt_slide (k := k) q 0 c 0 c (by omega) (fun j hj => hd j (by omega))
  rw [show 0 + c + 0 = c by ring, show 0 + c - 0 - c = 0 by omega] at hsL
  have hsR := nestCap_mul_jwAt_slide (k := k) q 0 y 0 y (by omega) (fun j hj => hd j (by omega))
  rw [show 0 + y + 0 = y by ring, show 0 + y - 0 - y = 0 by omega] at hsR
  have c1 : (jwAt q 0 c : Module.End k (ModelSpace k)) * nestCap q (x - g + c) g = nestCap q (x - g + c) g * jwAt q 0 c := by
    rw [show (nestCap q (x - g + c) g : Module.End k (ModelSpace k)) = sh (x - g + c) (nestCap q 0 g) by
      rw [sh_nestCap, zero_add]]
    exact jwAt_comm_sh q (by omega) _
  have e1 : (jwAt q 0 c : Module.End k (ModelSpace k)) * jwAt q c x = jwAt q c x * jwAt q 0 c := by
    rw [jwAt_eq_sh q c x]; exact jwAt_comm_sh q (by omega) _
  have e2 : (jwAt q 0 c : Module.End k (ModelSpace k)) * jwAt q (x + c) y = jwAt q (x + c) y * jwAt q 0 c := by
    rw [jwAt_eq_sh q (x + c) y]; exact jwAt_comm_sh q (by omega) _
  have e4 : (jwAt q (x + c) y : Module.End k (ModelSpace k)) * jwAt q c x = jwAt q c x * jwAt q (x + c) y := by
    rw [jwAt_eq_sh q (x + c) y]; exact (jwAt_comm_sh q (by omega) _).symm
  have c2 : (jwAt q 0 c : Module.End k (ModelSpace k)) * (jwAt q c x * jwAt q (x + c) y) =
      jwAt q c x * jwAt q (x + c) y * jwAt q 0 c := by
    rw [← mul_assoc, e1, mul_assoc, e2, ← mul_assoc]
  have c3 : (jwAt q y y : Module.End k (ModelSpace k)) * nestCap q (y - g) (x - g) =
      nestCap q (y - g) (x - g) * jwAt q (x + c) y := by
    have := nestCap_comm_sh (k := k) q (show y - g ≤ y by omega) (jwAt q 0 y) (x - g)
    rw [sh_jwAt, sh_jwAt, zero_add, zero_add, show y + 2 * (x - g) = x + c by omega] at this
    exact this.symm
  have c4 : (jwAt q (x + c) y : Module.End k (ModelSpace k)) * (jwAt q 0 c * jwAt q c x) =
      jwAt q c x * jwAt q (x + c) y * jwAt q 0 c := by
    rw [← mul_assoc, ← e2, mul_assoc, e4, c2]
  unfold Wop Qab
  rw [sh_mul, sh_mul, sh_mul, sh_jwAt, sh_nestCap, sh_jwAt, sh_jwAt]
  simp only [zero_add]
  rw [show c + x - 2 * (x - g) = y by omega, show c - (x - g) = y - g by omega, ← hc]
  calc nestCap q 0 c * (jwAt q c c * nestCap q (x - g + c) g * (jwAt q c x * jwAt q (x + c) y))
      = nestCap q 0 c * jwAt q 0 c * nestCap q (x - g + c) g * (jwAt q c x * jwAt q (x + c) y) := by
        simp only [← mul_assoc]; rw [hsL]
    _ = nestCap q 0 c * nestCap q (x - g + c) g * (jwAt q c x * jwAt q (x + c) y * jwAt q 0 c) := by
        rw [mul_assoc (nestCap q 0 c), c1, mul_assoc, mul_assoc, c2]; simp only [mul_assoc]
    _ = nestCap q 0 y * nestCap q (y - g) (x - g) * (jwAt q c x * jwAt q (x + c) y * jwAt q 0 c) := by rw [hcap]
    _ = nestCap q 0 y * (jwAt q 0 y * nestCap q (y - g) (x - g) * (jwAt q 0 c * jwAt q c x)) := by
        rw [← c4]
        simp only [← mul_assoc]; rw [← hsR]; simp only [mul_assoc]
        rw [← mul_assoc (jwAt q y y), c3]; simp only [mul_assoc]

/-- **The channel of a dual vertex bent down on its right**:
`N*(0, c) · W(x, y; g) = N*(0, x) · sh_x W(y, c; y - g)`. -/
theorem nestCap_Wop_channel_right (q : kˣ) {x y g : ℕ} (hgx : g ≤ x) (hgy : g ≤ y)
    (hd : ∀ j, j < x + y → chebD (loopVal q) j ≠ 0) :
    nestCap q 0 (x + y - 2 * g) * Wop q x y g =
      (nestCap q 0 x * sh x (Wop q y (x + y - 2 * g) (y - g)) : Module.End k (ModelSpace k)) := by
  set c := x + y - 2 * g with hc
  have hcap : (nestCap q 0 c : Module.End k (ModelSpace k)) * nestCap q (x - g) g =
      nestCap q 0 x * nestCap q (g + x) (y - g) := by
    have h1 : (nestCap q 0 c : Module.End k (ModelSpace k)) = nestCap q 0 (x - g) * nestCap q (x - g) (y - g) := by
      rw [show (nestCap q (x - g) (y - g) : Module.End k (ModelSpace k)) = nestCap q (0 + (x - g)) (y - g) by
        rw [zero_add], ← nestCap_add, show x - g + (y - g) = c by omega]
    have h2 : (nestCap q 0 x : Module.End k (ModelSpace k)) = nestCap q 0 (x - g) * nestCap q (x - g) g := by
      rw [show (nestCap q (x - g) g : Module.End k (ModelSpace k)) = nestCap q (0 + (x - g)) g by rw [zero_add],
        ← nestCap_add, show x - g + g = x by omega]
    have h3 : nestCap q (x - g) g * nestCap q (g + x) (y - g) =
        (nestCap q (x - g) (y - g) * nestCap q (x - g) g : Module.End k (ModelSpace k)) := by
      have := nestCap_comm_sh (k := k) q (le_refl (x - g)) (nestCap q 0 (y - g)) g
      rwa [sh_nestCap, sh_nestCap, zero_add, zero_add, show x - g + 2 * g = g + x by omega] at this
    rw [h1, h2, mul_assoc, mul_assoc, h3]
  have hsL := nestCap_mul_jwAt_slide (k := k) q 0 c 0 c (by omega) (fun j hj => hd j (by omega))
  rw [show 0 + c + 0 = c by ring, show 0 + c - 0 - c = 0 by omega] at hsL
  have hsR := nestCap_mul_jwAt_slide (k := k) q 0 x 0 x (by omega) (fun j hj => hd j (by omega))
  rw [show 0 + x + 0 = x by ring, show 0 + x - 0 - x = 0 by omega] at hsR
  have c1 : (jwAt q c c : Module.End k (ModelSpace k)) * nestCap q (x - g) g = nestCap q (x - g) g * jwAt q (x + y) c := by
    have := nestCap_comm_sh (k := k) q (show x - g ≤ c by omega) (jwAt q 0 c) g
    rw [sh_jwAt, sh_jwAt, zero_add, zero_add, show c + 2 * g = x + y by omega] at this
    exact this.symm
  have c2 : (jwAt q 0 x : Module.End k (ModelSpace k)) * nestCap q (g + x) (y - g) = nestCap q (g + x) (y - g) * jwAt q 0 x := by
    rw [show (nestCap q (g + x) (y - g) : Module.End k (ModelSpace k)) = sh (g + x) (nestCap q 0 (y - g)) by
      rw [sh_nestCap, zero_add]]
    exact jwAt_comm_sh q (by omega) _
  have e1 : (jwAt q (x + y) c : Module.End k (ModelSpace k)) * jwAt q 0 x = jwAt q 0 x * jwAt q (x + y) c := by
    rw [jwAt_eq_sh q (x + y) c]; exact (jwAt_comm_sh q (by omega) _).symm
  have e2 : (jwAt q (x + y) c : Module.End k (ModelSpace k)) * jwAt q x y = jwAt q x y * jwAt q (x + y) c := by
    rw [jwAt_eq_sh q (x + y) c]; exact (jwAt_comm_sh q (by omega) _).symm
  unfold Wop Qab
  rw [sh_mul, sh_mul, sh_mul, sh_jwAt, sh_nestCap, sh_jwAt, sh_jwAt]
  simp only [zero_add]
  rw [show y + c - 2 * (y - g) = x by omega, show y - (y - g) = g by omega, ← hc]
  calc nestCap q 0 c * (jwAt q 0 c * nestCap q (x - g) g * (jwAt q 0 x * jwAt q x y))
      = nestCap q 0 c * jwAt q c c * nestCap q (x - g) g * (jwAt q 0 x * jwAt q x y) := by
        simp only [← mul_assoc]; rw [hsL]
    _ = nestCap q 0 c * nestCap q (x - g) g * (jwAt q 0 x * jwAt q x y * jwAt q (x + y) c) := by
        rw [mul_assoc (nestCap q 0 c), c1]; simp only [mul_assoc]; rw [← mul_assoc (jwAt q (x + y) c), e1,
          mul_assoc, e2]
    _ = nestCap q 0 x * nestCap q (g + x) (y - g) * (jwAt q 0 x * jwAt q x y * jwAt q (x + y) c) := by rw [hcap]
    _ = nestCap q 0 x * (jwAt q x x * nestCap q (g + x) (y - g) * (jwAt q x y * jwAt q (y + x) c)) := by
        rw [show y + x = x + y by ring]
        simp only [mul_assoc]; rw [← mul_assoc (nestCap q (g + x) (y - g)), ← c2]
        simp only [← mul_assoc]; rw [hsR]

end Lightlike.TemperleyLieb
