import Lightlike.TemperleyLieb.VertexNorm
import Lightlike.TemperleyLieb.ChannelFusion
import Lightlike.TemperleyLieb.Window

/-!
# Closed diagrams in the model: their values

A closed diagram (an operator word with as many caps as cups) sends the vacuum `vac` (the empty sequence) to a multiple
of itself; `closedVal Z` is that multiple (the coefficient of the vacuum). The trace of the Jones–Wenzl projector,
closed by the rainbow of cups and caps, is `Δ_n` (`closedVal_trace_jw`, by the partial traces `cap_jwAt_cup`); the vertex
followed by its dual is `κ p_c` (`Wop_mul_Vop_self`), so the theta net has the value `κ Δ_c = θ(a, b, c)`
(`closedVal_theta`). This is the evaluation layer of the network route to the Crane–Yetter moves.
-/

open Finsupp

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- The empty sequence (no strands). -/
def vacSeq : ℕ → Bool := fun _ => false

/-- The vacuum: the basis vector of the empty sequence. -/
noncomputable def vac (k : Type*) [Field k] : ModelSpace k := single vacSeq 1

/-- **The value of a closed diagram**: the coefficient of the vacuum in the image of the vacuum. -/
noncomputable def closedVal (Z : Module.End k (ModelSpace k)) : k := Z (vac k) vacSeq

lemma closedVal_one : closedVal (1 : Module.End k (ModelSpace k)) = 1 := by
  simp [closedVal, vac]

lemma closedVal_smul (c : k) (Z : Module.End k (ModelSpace k)) : closedVal (c • Z) = c * closedVal Z := by
  simp [closedVal]

lemma closedVal_add (Z W : Module.End k (ModelSpace k)) : closedVal (Z + W) = closedVal Z + closedVal W := by
  simp [closedVal]

/-- **The trace of the Jones–Wenzl projector** `p_n`, closed by the rainbow of `n` cups and caps, is `Δ_n`. -/
theorem closedVal_trace_jw (q : kˣ) (N : ℕ) (hd : ∀ j, j < N → chebD (loopVal q) j ≠ 0) :
    ∀ n, n ≤ N → closedVal (nestCap q 0 n * jwAt q 0 n * nestCup q 0 n) = chebD (loopVal q) n := by
  have hp := jwProps_of_le (isTL_shift (k := k) q 0) N hd
  intro n
  induction n with
  | zero => intro _; simp [nestCap, nestCup, jwAt, jw_zero, closedVal_one, chebD]
  | succ n ih =>
    intro hn
    have hdn : chebD (loopVal q) n ≠ 0 := hd n (by omega)
    have hcc := cap_jwAt_cup (k := k) q (hp n (by omega)) hdn
    have e : nestCap q 0 (n + 1) * jwAt q 0 (n + 1) * nestCup q 0 (n + 1) =
        nestCap q 0 n * (capOp q n * jwAt q 0 (n + 1) * cupOp q n) * nestCup q 0 n := by
      simp only [nestCap, nestCup, zero_add, mul_assoc]
    rw [e, hcc, mul_smul_comm, smul_mul_assoc, closedVal_smul, ih (by omega)]
    field_simp

/-- The vertex followed by its dual is `κ` times the projector of the channel. -/
theorem Wop_mul_Vop_self (q : kˣ) {a b i : ℕ} (hia : i ≤ a) (hib : i ≤ b)
    (hd : ∀ j, j ≤ a + b → chebD (loopVal q) j ≠ 0) :
    Wop q a b i * Vop q a b i = kapRec q a b i • jwAt q 0 (a + b - 2 * i) := by
  have hQ := Qab_idem q a b fun j hj => hd j (by omega)
  have e : Wop q a b i * Vop q a b i = jwAt q 0 (a + b - 2 * i) *
      (nestCap q (a - i) i * Qab q a b * nestCup q (a - i) i) * jwAt q 0 (a + b - 2 * i) := by
    unfold Wop Vop
    calc _ = jwAt q 0 (a + b - 2 * i) * nestCap q (a - i) i * (Qab q a b * Qab q a b) * nestCup q (a - i) i *
          jwAt q 0 (a + b - 2 * i) := by simp only [mul_assoc]
      _ = _ := by rw [hQ]; simp only [mul_assoc]
  rw [e, vertex_norm_value q i a b hia hib (fun j hj => hd j (by omega))]

/-- **The theta net**: closing the vertex `V(a, b; c)` with its dual gives `κ Δ_c = θ(a, b, c)`. -/
theorem closedVal_theta (q : kˣ) {a b i : ℕ} (hia : i ≤ a) (hib : i ≤ b)
    (hd : ∀ j, j ≤ a + b → chebD (loopVal q) j ≠ 0) :
    closedVal (nestCap q 0 (a + b - 2 * i) * (Wop q a b i * Vop q a b i) * nestCup q 0 (a + b - 2 * i)) =
      kapRec q a b i * chebD (loopVal q) (a + b - 2 * i) := by
  rw [Wop_mul_Vop_self q hia hib hd, mul_smul_comm, smul_mul_assoc, closedVal_smul,
    closedVal_trace_jw q (a + b + 1) (fun j hj => hd j (by omega)) _ (by omega)]

end Lightlike.TemperleyLieb
