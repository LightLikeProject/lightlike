import Mathlib
import Lightlike.TemperleyLieb.VertexBend
import Lightlike.TemperleyLieb.Slide

/-!
# Bending the input legs of a dual vertex up

The vertical flip of `nestCap_Vop_left`, `nestCap_Vop_right`: an input leg of the dual vertex `W(a, b; f)` bent up by
a rainbow of cups is the vertex with the bent leg as an output. The left leg gives `V(a, c; a - f)`
(`Wop_nestCup_left`), the right leg `V(c, b; b - f)` (`Wop_nestCup_right`), `c = a + b - 2f`. The proofs slide the
projector of the bent leg through the cups (`jwAt_mul_nestCup_slide`) and straighten the rest by a snake
(`nestCap_shift_mul_nestCup`, `nestCap_mul_nestCup_shift`).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **The left input leg of a dual vertex bent up**: `sh_a W(a, b; f) · N(0, a) = V(a, c; a - f)`, `c = a + b - 2f`. -/
theorem Wop_nestCup_left (q : kˣ) {a b f : ℕ} (hfa : f ≤ a) (hfb : f ≤ b)
    (hd : ∀ j, j < a → chebD (loopVal q) j ≠ 0) :
    sh a (Wop q a b f) * nestCup q 0 a = (Vop q a (a + b - 2 * f) (a - f) : Module.End k (ModelSpace k)) := by
  set c := a + b - 2 * f with hc
  have hs : (jwAt q a a : Module.End k (ModelSpace k)) * nestCup q 0 a = jwAt q 0 a * nestCup q 0 a := by
    have := jwAt_mul_nestCup_slide (k := k) q (l := 0) (i := a) (m := a) le_rfl hd
    rwa [zero_add, Nat.sub_self] at this
  have h2 : (jwAt q (a + a) b : Module.End k (ModelSpace k)) * nestCup q 0 a = nestCup q 0 a * jwAt q 0 b := by
    have := nestCup_comm_sh (k := k) q (le_refl 0) (jwAt q 0 b) a
    simp only [sh_jwAt, zero_add] at this
    rw [show a + a = 2 * a by ring]; exact this.symm
  have h3 : (jwAt q 0 a : Module.End k (ModelSpace k)) * nestCap q (a - f + a) f = nestCap q (a - f + a) f * jwAt q 0 a := by
    rw [show (nestCap q (a - f + a) f : Module.End k (ModelSpace k)) = sh (a - f + a) (nestCap q 0 f) by
      rw [sh_nestCap, zero_add]]
    exact jwAt_comm_sh q (by omega) _
  have h4 : nestCap q (a - f + a) f * nestCup q 0 a = (nestCup q f (a - f) : Module.End k (ModelSpace k)) := by
    have hsplit : (nestCup q 0 a : Module.End k (ModelSpace k)) = nestCup q f (a - f) * nestCup q 0 f := by
      rw [show (nestCup q f (a - f) : Module.End k (ModelSpace k)) = nestCup q (0 + f) (a - f) by rw [zero_add],
        ← nestCup_add, show f + (a - f) = a by omega]
    have hcomm : nestCap q (a - f + a) f * nestCup q f (a - f) =
        (nestCup q f (a - f) * nestCap q f f : Module.End k (ModelSpace k)) := by
      have := nestCup_comm_sh (k := k) q (le_refl f) (nestCap q 0 f) (a - f)
      rw [sh_nestCap, sh_nestCap, zero_add, zero_add, show f + 2 * (a - f) = a - f + a by omega] at this
      exact this.symm
    rw [hsplit, ← mul_assoc, hcomm, mul_assoc]
    have := nestCap_shift_mul_nestCup (k := k) q 0 f
    rw [zero_add] at this
    rw [this, mul_one]
  have h5 : (jwAt q a c : Module.End k (ModelSpace k)) * jwAt q 0 a = jwAt q 0 a * jwAt q a c := by
    rw [jwAt_eq_sh q a c]; exact (jwAt_comm_sh q (by omega) _).symm
  unfold Wop Vop Qab
  rw [sh_mul, sh_mul, sh_mul, sh_jwAt, sh_nestCap, sh_jwAt, sh_jwAt]
  simp only [zero_add]
  rw [show a + (a + b - 2 * f) - 2 * (a - f) = b by omega, show a - (a - f) = f by omega, ← hc]
  calc jwAt q a c * nestCap q (a - f + a) f * (jwAt q a a * jwAt q (a + a) b) * nestCup q 0 a
      = jwAt q a c * nestCap q (a - f + a) f * (jwAt q a a * nestCup q 0 a) * jwAt q 0 b := by
        rw [mul_assoc (jwAt q a c * _), mul_assoc (jwAt q a a), h2]; simp only [mul_assoc]
    _ = jwAt q a c * (jwAt q 0 a * nestCap q (a - f + a) f) * nestCup q 0 a * jwAt q 0 b := by
        rw [hs]; simp only [mul_assoc]; rw [← mul_assoc (nestCap q (a - f + a) f) (jwAt q 0 a), ← h3]
        simp only [mul_assoc]
    _ = jwAt q 0 a * jwAt q a c * nestCup q f (a - f) * jwAt q 0 b := by
        rw [← mul_assoc, h5, mul_assoc (jwAt q 0 a * jwAt q a c), h4]

/-- **The right input leg of a dual vertex bent up**: `W(a, b; f) · N(a, b) = V(c, b; b - f)`, `c = a + b - 2f`. -/
theorem Wop_nestCup_right (q : kˣ) {a b f : ℕ} (hfa : f ≤ a) (hfb : f ≤ b)
    (hd : ∀ j, j < b → chebD (loopVal q) j ≠ 0) :
    Wop q a b f * nestCup q a b = (Vop q (a + b - 2 * f) b (b - f) : Module.End k (ModelSpace k)) := by
  set c := a + b - 2 * f with hc
  have hs : (jwAt q a b : Module.End k (ModelSpace k)) * nestCup q a b = jwAt q (a + b) b * nestCup q a b := by
    have := jwAt_mul_nestCup_slide (k := k) q (l := a) (i := b) (m := b) le_rfl hd
    rw [show a + b - b = a by omega] at this
    exact this.symm
  have h1 : (jwAt q 0 a : Module.End k (ModelSpace k)) * nestCup q a b = nestCup q a b * jwAt q 0 a := by
    rw [show (nestCup q a b : Module.End k (ModelSpace k)) = sh a (nestCup q 0 b) by rw [sh_nestCup, zero_add]]
    exact jwAt_comm_sh q (by omega) _
  have h2 : (jwAt q 0 a : Module.End k (ModelSpace k)) * jwAt q (a + b) b = jwAt q (a + b) b * jwAt q 0 a := by
    rw [jwAt_eq_sh q (a + b) b]; exact jwAt_comm_sh q (by omega) _
  have h3 : nestCap q (a - f) f * jwAt q (a + b) b = (jwAt q c b * nestCap q (a - f) f : Module.End k (ModelSpace k)) := by
    have := nestCap_comm_sh (k := k) q (show a - f ≤ c by omega) (jwAt q 0 b) f
    rwa [sh_jwAt, sh_jwAt, zero_add, zero_add, show c + 2 * f = a + b by omega] at this
  have h4 : nestCap q (a - f) f * nestCup q a b = (nestCup q (a - f) (b - f) : Module.End k (ModelSpace k)) := by
    have hsplit : (nestCup q a b : Module.End k (ModelSpace k)) = nestCup q (a + f) (b - f) * nestCup q a f := by
      rw [← nestCup_add, show f + (b - f) = b by omega]
    have hcomm : nestCap q (a - f) f * nestCup q (a + f) (b - f) =
        (nestCup q (a - f) (b - f) * nestCap q (a - f) f : Module.End k (ModelSpace k)) := by
      have := nestCap_comm_sh (k := k) q (le_refl (a - f)) (nestCup q 0 (b - f)) f
      rwa [sh_nestCup, sh_nestCup, zero_add, zero_add, show a - f + 2 * f = a + f by omega] at this
    rw [hsplit, ← mul_assoc, hcomm, mul_assoc]
    have := nestCap_mul_nestCup_shift (k := k) q (a - f) f
    rw [show a - f + f = a by omega] at this
    rw [this, mul_one]
  unfold Wop Vop Qab
  rw [show c + b - 2 * (b - f) = a by omega, show c - (b - f) = a - f by omega]
  calc jwAt q 0 c * nestCap q (a - f) f * (jwAt q 0 a * jwAt q a b) * nestCup q a b
      = jwAt q 0 c * nestCap q (a - f) f * (jwAt q 0 a * (jwAt q a b * nestCup q a b)) := by simp only [mul_assoc]
    _ = jwAt q 0 c * nestCap q (a - f) f * (jwAt q 0 a * (jwAt q (a + b) b * nestCup q a b)) := by rw [hs]
    _ = jwAt q 0 c * (nestCap q (a - f) f * jwAt q (a + b) b) * nestCup q a b * jwAt q 0 a := by
        rw [← mul_assoc (jwAt q 0 a), h2]; simp only [mul_assoc]; rw [h1]
    _ = jwAt q 0 c * jwAt q c b * (nestCap q (a - f) f * nestCup q a b) * jwAt q 0 a := by
        rw [h3]; simp only [mul_assoc]
    _ = jwAt q 0 c * jwAt q c b * nestCup q (a - f) (b - f) * jwAt q 0 a := by rw [h4]

end Lightlike.TemperleyLieb
