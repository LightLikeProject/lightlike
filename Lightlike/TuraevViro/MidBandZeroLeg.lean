import Lightlike.TemperleyLieb.RungRecouplingZero
import Lightlike.TuraevViro.FusionRootGlue

/-!
# The fusion of a band with an empty leg, anywhere in a closed network

When one of the two colours of a band is `0`, the band has one channel and the channel idempotent is the pair
projector itself: `V(a, b; 0) W(a, b; 0) = Q(a, b)` (`Vop_mul_Wop_zero_leg`). So the fusion identity at a band in the
middle of a closed network holds exactly, for any operators above and below and any `q` with the quantum dimensions up
to `a + b` nonzero, with no word or continuity hypotheses and no limit (`closedVal_mid_band_Qab_zero_leg`, at the root
of unity).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- **With an empty leg the channel idempotent is the pair projector**: `V(a, b; 0) W(a, b; 0) = Q(a, b)` when
`a = 0` or `b = 0`. -/
theorem Vop_mul_Wop_zero_leg (q : kˣ) {a b : ℕ} (h0 : a = 0 ∨ b = 0)
    (hd : ∀ j, j < a + b → chebD (loopVal q) j ≠ 0) :
    (Vop q a b 0 * Wop q a b 0 : Module.End k (ModelSpace k)) = Qab q a b := by
  have hQ : (Qab q a b : Module.End k (ModelSpace k)) = jwAt q 0 (a + b) := by
    unfold Qab
    rcases h0 with rfl | rfl
    · rw [jwAt_zero_len, one_mul, Nat.zero_add]
    · rw [jwAt_zero_len, mul_one, Nat.add_zero]
  have hW : (Wop q a b 0 : Module.End k (ModelSpace k)) = jwAt q 0 (a + b) := by
    unfold Wop
    simp only [nestCap, Nat.mul_zero, Nat.sub_zero, mul_one, hQ]
    exact jwAt_idem q le_rfl hd
  rw [Vop_zero_arc q a b hd, hW, jwAt_idem q le_rfl hd, hQ]

/-- **The fusion of a band with an empty leg in the middle of a closed network, at the root of unity**: for any
operators `T`, `B`, with `a = 0` or `b = 0` and `a, b ≤ r - 2`, the closed value of `T · sh_s Q(a, b) · B` is the sum
over the channels within the level (only `i = 0`) of `κ_i⁻¹` times the closed value with `V_i W_i` in place of `Q`. -/
theorem closedVal_mid_band_Qab_zero_leg {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s a b : ℕ}
    (h0 : a = 0 ∨ b = 0) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) {T B : Module.End ℂ (ModelSpace ℂ)} :
    closedVal (T * sh s (Qab (qE θ₀) a b) * B) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        (kapRec (qE θ₀) a b i)⁻¹ * closedVal (T * sh s (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i) * B) := by
  have hd : ∀ j, j < a + b → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hmin : min a b = 0 := by omega
  have hset : (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2) = {0} := by
    ext i
    simp only [hmin, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor <;> intro h <;> omega
  rw [hset, Finset.sum_singleton, Vop_mul_Wop_zero_leg (qE θ₀) h0 hd]
  simp [kapRec]

end Lightlike.TV
