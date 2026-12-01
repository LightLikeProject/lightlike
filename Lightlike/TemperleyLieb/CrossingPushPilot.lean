import Mathlib
import Lightlike.TemperleyLieb.CrossingPush
import Lightlike.TuraevViro.CraneYetterNet15jMove4

/-!
# Pilot: the crossing-push rules on the hand-proved moves of the 15j network

Every local move that involves a bundle crossing in the hand proofs `Lightlike.TV.move_step`, `Lightlike.TV.move4_step`
and `Lightlike.TV.move4b_step` is restated here with a tail `Z`. Each is proved by one call of the tactic
`push_crossings`: `simp (disch := omega)` with the oriented rules of `Lightlike/TemperleyLieb/CrossingPush.lean`,
followed by a fixed finisher that compares the positions by `omega`.

Result, measured on these three proofs (168 lines):
- There are 18 local moves with a crossing. `push_crossings` closes 15 of them (the examples below), with no
  hand-written step. In the hand proofs these 15 moves took about 84 lines.
- The 3 crossing moves it does not close:
  - the slide of a crossing under a rainbow of caps that is split differently on the two sides (the regrouping
    `nestCap_add` is not a rule);
  - the two twists (`twist_Vop_sh`), whose hypotheses on the quantum dimensions `simp` cannot discharge.
- Not in the scope of the rules: the 4 planar moves (a vertex or a cap past another vertex or cap, with no crossing),
  and the assembly of the moves into each step. Together with the 3 moves above they took about 70 lines.
- No whole step closes by `push_crossings` alone: each needs one of the moves above.
-/

open Lightlike.TemperleyLieb Lightlike.TV

namespace Lightlike.TemperleyLieb.CrossingPushPilot

variable {k : Type*} [Field k]

/-- The crossing-push tactic: the rules, then the positions by `omega`. -/
macro "push_crossings" : tactic => `(tactic| (
  simp (disch := omega) only [bandCross, mul_assoc, push_far_left, push_far_left_cap, push_far_left_cup,
    push_far_right_Vop, push_far_right_Wop, push_far_right_cap, push_far_right_cup, push_Vop_crossed,
    push_Wop_crossed, push_cap_crossed, push_cup_crossed, push_Vop_moving, push_cup_moving, push_cap_slide,
    push_merge]
  all_goals repeat' (first | rfl | omega | congr 1)))

variable (a : kˣ) (Z : Module.End k (ModelSpace k))

set_option linter.unusedVariables false

-- move_step, e1: a cup of the crossed block passes the crossing (two crossings on the right merge)
example (A B C D E F : ℕ) :
    nestCup (a ^ 2) (A + C + F + D) B * (bandCross a (A + C + F) E D * Z) =
      bandCross a (A + C + F) B D * (bandCross a (A + C + F + B) (B + E) D * (nestCup (a ^ 2) (A + C + F) B * Z)) := by
  push_crossings

-- move_step, e3: a dual vertex passes two crossings
example (A B C D E F I2 j2 : ℕ) (hI2 : I2 = C + F - 2 * j2) (hj2C : j2 ≤ C) (hj2F : j2 ≤ F) :
    sh A (Wop (a ^ 2) C F j2) * (bandCross a (A + C + F) B D * (bandCross a (A + C + F + B) (B + E) D * Z)) =
      bandCross a (A + I2) B D * (bandCross a (A + I2 + B) (B + E) D * (sh A (Wop (a ^ 2) C F j2) * Z)) := by
  push_crossings

-- move_step, e4: far commutation
example (A B D E I2 j4 : ℕ) (Y : Module.End k (ModelSpace k)) :
    sh (A + I2 + D + B) Y * (bandCross a (A + I2) B D * Z) = bandCross a (A + I2) B D * (sh (A + I2 + D + B) Y * Z) := by
  push_crossings

-- move_step, e5: a dual vertex on the crossed block
example (A B D E I2 I4 j4 : ℕ) (hI4 : I4 = B + E - 2 * j4) (hj4B : j4 ≤ B) (hj4E : j4 ≤ E) :
    sh (A + I2 + D + B) (Wop (a ^ 2) B E j4) * (bandCross a (A + I2 + B) (B + E) D * Z) =
      bandCross a (A + I2 + B) I4 D * (sh (A + I2 + B) (Wop (a ^ 2) B E j4) * Z) := by
  push_crossings

-- move_step, e6: a vertex to the left of the crossing
example (A B D I2 i2 : ℕ) (hI2' : I2 = B + D - 2 * i2) (hi2B : i2 ≤ B) (hi2D : i2 ≤ D) :
    sh A (Vop (a ^ 2) B D i2) * (bandCross a (A + I2) B D * Z) =
      bandCross a (A + (B + D)) B D * (sh A (Vop (a ^ 2) B D i2) * Z) := by
  push_crossings

-- move_step, e7 and e7': far commutation past `Y4`
example (A B D : ℕ) (Y4 : Module.End k (ModelSpace k)) :
    sh (A + 2 * B + 2 * D) Y4 * (bandCross a (A + (B + D)) B D * Z) =
      bandCross a (A + (B + D)) B D * (sh (A + 2 * B + 2 * D) Y4 * Z) := by
  push_crossings

example (A B D : ℕ) (Y4 : Module.End k (ModelSpace k)) :
    sh (A + 2 * B + 2 * D) Y4 * (bandCross a A B D * Z) = bandCross a A B D * (sh (A + 2 * B + 2 * D) Y4 * Z) := by
  push_crossings

-- move4_step, e2: a vertex on the crossed block
example (A B D I2 I4 P Q i4 : ℕ) (hI4 : I4 = P + Q - 2 * i4) (hi4P : i4 ≤ P) (hi4Q : i4 ≤ Q) :
    sh (A + I2 + B + D) (Vop (a ^ 2) P Q i4) * (bandCross a (A + I2 + B) I4 D * Z) =
      bandCross a (A + I2 + B) (P + Q) D * (sh (A + I2 + B) (Vop (a ^ 2) P Q i4) * Z) := by
  push_crossings

-- move4b_step, m1: a cap rainbow to the left
example (A C E F G D h : ℕ) :
    nestCap (a ^ 2) 0 h * (bandCross a (A + C + E + F + 2 * h) G D * Z) =
      bandCross a (A + C + E + F) G D * (nestCap (a ^ 2) 0 h * Z) := by
  push_crossings

-- move4b_step, m2: a cup rainbow to the left
example (A B C E F G D : ℕ) :
    nestCup (a ^ 2) (A + C + F) B * (bandCross a (A + C + E + F) G D * Z) =
      bandCross a (A + (C + F) + (E + 2 * B)) G D * (nestCup (a ^ 2) (A + C + F) B * Z) := by
  push_crossings

-- move4b_step, m3: a dual vertex to the left
example (A B C E F G D I2 j2 : ℕ) (hI2 : I2 = C + F - 2 * j2) (hj2C : j2 ≤ C) (hj2F : j2 ≤ F) :
    sh A (Wop (a ^ 2) C F j2) * (bandCross a (A + (C + F) + (E + 2 * B)) G D * Z) =
      bandCross a (A + I2 + B + (B + E)) G D * (sh A (Wop (a ^ 2) C F j2) * Z) := by
  push_crossings

-- move4b_step, m4: a dual vertex to the left
example (A B E G D I2 i4 j4 : ℕ) (hI4 : B + E - 2 * j4 = A + G - 2 * i4) (hj4B : j4 ≤ B) (hj4E : j4 ≤ E) :
    sh (A + I2 + B) (Wop (a ^ 2) B E j4) * (bandCross a (A + I2 + B + (B + E)) G D * Z) =
      bandCross a (A + I2 + B + (A + G - 2 * i4)) G D * (sh (A + I2 + B) (Wop (a ^ 2) B E j4) * Z) := by
  push_crossings

-- move4b_step, m5: a vertex to the left
example (A B G D I2 i4 : ℕ) (hi4A : i4 ≤ A) (hi4G : i4 ≤ G) :
    sh (A + I2 + B) (Vop (a ^ 2) A G i4) * (bandCross a (A + I2 + B + (A + G - 2 * i4)) G D * Z) =
      bandCross a (A + I2 + B + (A + G)) G D * (sh (A + I2 + B) (Vop (a ^ 2) A G i4) * Z) := by
  push_crossings

-- move4b_step, m6: two crossings merge
example (A B G D I2 : ℕ) :
    bandCross a (A + I2 + B) (A + G) D * (bandCross a (A + I2 + B + (A + G)) G D * Z) =
      bandCross a (A + I2 + B) (A + G + G) D * Z := by
  push_crossings

-- move4b_step, k4: a cap rainbow on the crossed block
example (A B G D I2 : ℕ) :
    nestCap (a ^ 2) (A + I2 + B + D + A) G * (bandCross a (A + I2 + B) (A + G + G) D * Z) =
      bandCross a (A + I2 + B) A D * (nestCap (a ^ 2) (A + I2 + B + A) G * Z) := by
  push_crossings

end Lightlike.TemperleyLieb.CrossingPushPilot
