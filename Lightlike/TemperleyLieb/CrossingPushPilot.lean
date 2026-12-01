import Mathlib
import Lightlike.TemperleyLieb.CrossingPushPlanar
import Lightlike.TuraevViro.CraneYetterNet15jMove4

/-!
# Pilot: the isotopy tactic on the hand-proved moves of the 15j network

Every local move in the hand proofs `Lightlike.TV.move_step`, `Lightlike.TV.move4_step` and `Lightlike.TV.move4b_step`
is restated here with a tail `Z` and proved by one call of the tactic `push_crossings`
(`Lightlike/TemperleyLieb/CrossingPushPlanar.lean`): `simp (disch := omega)` with the oriented rules, then the
positions by `omega`.

Result, measured on these three proofs (168 lines):
- All 22 local moves close by one call each: 18 with a crossing and 4 planar.
  - 15 crossing moves need only the crossing-push rules of `CrossingPush.lean`.
  - The slide under a rainbow grouped differently on the two sides needs the rainbow merging.
  - The two twists need the twist rule, given the hypothesis on the quantum dimensions as `push_twist a hd`.
  - The 4 planar moves need the planar ordering rules.
- The whole of `move4_step` also closes by one call.
- The whole of `move_step` does not. The rules carry its crossing up to the rainbow of caps and slide it, but the
  twist then needs the crossing moved back down onto the vertex. That move is against the orientation of the rules,
  so it remains a hand step.
-/

open Lightlike.TemperleyLieb Lightlike.TV

namespace Lightlike.TemperleyLieb.CrossingPushPilot

variable {k : Type*} [Field k]

variable (a : kˣ) (Z : Module.End k (ModelSpace k))

set_option linter.unusedVariables false

-- move_step, e1: a cup of the crossed block passes the crossing (two crossings on the right merge)
example (A B C D E F : ℕ) :
    nestCup (a ^ 2) (A + C + F + D) B * (bandCross a (A + C + F) E D * Z) =
      bandCross a (A + C + F) B D * (bandCross a (A + C + F + B) (B + E) D * (nestCup (a ^ 2) (A + C + F) B * Z)) := by
  push_crossings [bandCross]

-- move_step, e3: a dual vertex passes two crossings
example (A B C D E F I2 j2 : ℕ) (hI2 : I2 = C + F - 2 * j2) (hj2C : j2 ≤ C) (hj2F : j2 ≤ F) :
    sh A (Wop (a ^ 2) C F j2) * (bandCross a (A + C + F) B D * (bandCross a (A + C + F + B) (B + E) D * Z)) =
      bandCross a (A + I2) B D * (bandCross a (A + I2 + B) (B + E) D * (sh A (Wop (a ^ 2) C F j2) * Z)) := by
  push_crossings [bandCross]

-- move_step, e4: far commutation
example (A B D E I2 j4 : ℕ) (Y : Module.End k (ModelSpace k)) :
    sh (A + I2 + D + B) Y * (bandCross a (A + I2) B D * Z) = bandCross a (A + I2) B D * (sh (A + I2 + D + B) Y * Z) := by
  push_crossings [bandCross]

-- move_step, e5: a dual vertex on the crossed block
example (A B D E I2 I4 j4 : ℕ) (hI4 : I4 = B + E - 2 * j4) (hj4B : j4 ≤ B) (hj4E : j4 ≤ E) :
    sh (A + I2 + D + B) (Wop (a ^ 2) B E j4) * (bandCross a (A + I2 + B) (B + E) D * Z) =
      bandCross a (A + I2 + B) I4 D * (sh (A + I2 + B) (Wop (a ^ 2) B E j4) * Z) := by
  push_crossings [bandCross]

-- move_step, e6: a vertex to the left of the crossing
example (A B D I2 i2 : ℕ) (hI2' : I2 = B + D - 2 * i2) (hi2B : i2 ≤ B) (hi2D : i2 ≤ D) :
    sh A (Vop (a ^ 2) B D i2) * (bandCross a (A + I2) B D * Z) =
      bandCross a (A + (B + D)) B D * (sh A (Vop (a ^ 2) B D i2) * Z) := by
  push_crossings [bandCross]

-- move_step, e7 and e7': far commutation past `Y4`
example (A B D : ℕ) (Y4 : Module.End k (ModelSpace k)) :
    sh (A + 2 * B + 2 * D) Y4 * (bandCross a (A + (B + D)) B D * Z) =
      bandCross a (A + (B + D)) B D * (sh (A + 2 * B + 2 * D) Y4 * Z) := by
  push_crossings [bandCross]

example (A B D : ℕ) (Y4 : Module.End k (ModelSpace k)) :
    sh (A + 2 * B + 2 * D) Y4 * (bandCross a A B D * Z) = bandCross a A B D * (sh (A + 2 * B + 2 * D) Y4 * Z) := by
  push_crossings [bandCross]

-- move4_step, e2: a vertex on the crossed block
example (A B D I2 I4 P Q i4 : ℕ) (hI4 : I4 = P + Q - 2 * i4) (hi4P : i4 ≤ P) (hi4Q : i4 ≤ Q) :
    sh (A + I2 + B + D) (Vop (a ^ 2) P Q i4) * (bandCross a (A + I2 + B) I4 D * Z) =
      bandCross a (A + I2 + B) (P + Q) D * (sh (A + I2 + B) (Vop (a ^ 2) P Q i4) * Z) := by
  push_crossings [bandCross]

-- move4b_step, m1: a cap rainbow to the left
example (A C E F G D h : ℕ) :
    nestCap (a ^ 2) 0 h * (bandCross a (A + C + E + F + 2 * h) G D * Z) =
      bandCross a (A + C + E + F) G D * (nestCap (a ^ 2) 0 h * Z) := by
  push_crossings [bandCross]

-- move4b_step, m2: a cup rainbow to the left
example (A B C E F G D : ℕ) :
    nestCup (a ^ 2) (A + C + F) B * (bandCross a (A + C + E + F) G D * Z) =
      bandCross a (A + (C + F) + (E + 2 * B)) G D * (nestCup (a ^ 2) (A + C + F) B * Z) := by
  push_crossings [bandCross]

-- move4b_step, m3: a dual vertex to the left
example (A B C E F G D I2 j2 : ℕ) (hI2 : I2 = C + F - 2 * j2) (hj2C : j2 ≤ C) (hj2F : j2 ≤ F) :
    sh A (Wop (a ^ 2) C F j2) * (bandCross a (A + (C + F) + (E + 2 * B)) G D * Z) =
      bandCross a (A + I2 + B + (B + E)) G D * (sh A (Wop (a ^ 2) C F j2) * Z) := by
  push_crossings [bandCross]

-- move4b_step, m4: a dual vertex to the left
example (A B E G D I2 i4 j4 : ℕ) (hI4 : B + E - 2 * j4 = A + G - 2 * i4) (hj4B : j4 ≤ B) (hj4E : j4 ≤ E) :
    sh (A + I2 + B) (Wop (a ^ 2) B E j4) * (bandCross a (A + I2 + B + (B + E)) G D * Z) =
      bandCross a (A + I2 + B + (A + G - 2 * i4)) G D * (sh (A + I2 + B) (Wop (a ^ 2) B E j4) * Z) := by
  push_crossings [bandCross]

-- move4b_step, m5: a vertex to the left
example (A B G D I2 i4 : ℕ) (hi4A : i4 ≤ A) (hi4G : i4 ≤ G) :
    sh (A + I2 + B) (Vop (a ^ 2) A G i4) * (bandCross a (A + I2 + B + (A + G - 2 * i4)) G D * Z) =
      bandCross a (A + I2 + B + (A + G)) G D * (sh (A + I2 + B) (Vop (a ^ 2) A G i4) * Z) := by
  push_crossings [bandCross]

-- move4b_step, m6: two crossings merge
example (A B G D I2 : ℕ) :
    bandCross a (A + I2 + B) (A + G) D * (bandCross a (A + I2 + B + (A + G)) G D * Z) =
      bandCross a (A + I2 + B) (A + G + G) D * Z := by
  push_crossings [bandCross]

-- move4b_step, k4: a cap rainbow on the crossed block
example (A B G D I2 : ℕ) :
    nestCap (a ^ 2) (A + I2 + B + D + A) G * (bandCross a (A + I2 + B) (A + G + G) D * Z) =
      bandCross a (A + I2 + B) A D * (nestCap (a ^ 2) (A + I2 + B + A) G * Z) := by
  push_crossings [bandCross]

/-! ### The moves outside the first rule set: slide, twists, planar moves -/

-- move_step, e8: a crossing slides under a rainbow of caps grouped differently on the two sides
example (A B D : ℕ) :
    nestCap (a ^ 2) A B * (nestCap (a ^ 2) (A + B) D * (bandCross a (A + (B + D)) B D * Z)) =
      nestCap (a ^ 2) A D * (nestCap (a ^ 2) (A + D) B * (bandCross a A B D * Z)) := by
  push_crossings [bandCross]

-- move_step, e9: the twist of a vertex
example (A B D i2 N : ℕ) (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : B + D + 2 ≤ N)
    (hi2B : i2 ≤ B) (hi2D : i2 ≤ D) :
    bandCross a A B D * (sh A (Vop (a ^ 2) B D i2) * Z) = twistEig a B D i2 • (sh A (Vop (a ^ 2) D B i2) * Z) := by
  push_crossings [bandCross, push_twist a hd]

-- move4b_step, t1: the inverse twist, which creates a crossing
example (P1 G D i1 N : ℕ) (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : G + D + 2 ≤ N)
    (hi1G : i1 ≤ G) (hi1D : i1 ≤ D) (hlam : twistEig a G D i1 ≠ 0) :
    sh P1 (Vop (a ^ 2) D G i1) * Z =
      (twistEig a G D i1)⁻¹ • (bandCross a P1 G D * (sh P1 (Vop (a ^ 2) G D i1) * Z)) := by
  push_crossings [bandCross, push_twist a hd, inv_mul_cancel₀ hlam]

-- move4_step, e1: two vertices
example (A B D I2 P Q i2 i4 : ℕ) (hI2 : I2 = B + D - 2 * i2) (hi2B : i2 ≤ B) (hi2D : i2 ≤ D) :
    sh (A + 2 * B + 2 * D) (Vop (a ^ 2) P Q i4) * (sh A (Vop (a ^ 2) D B i2) * Z) =
      sh A (Vop (a ^ 2) D B i2) * (sh (A + I2 + B + D) (Vop (a ^ 2) P Q i4) * Z) := by
  push_crossings

-- move4b_step, k1, k2, k3: a translated operator past two caps and a vertex
example (A B D I2 i2 : ℕ) (C1 : Module.End k (ModelSpace k)) (hI2' : I2 = D + B - 2 * i2) (hi2B : i2 ≤ B)
    (hi2D : i2 ≤ D) :
    sh (2 * A) C1 * (nestCap (a ^ 2) A D * Z) = nestCap (a ^ 2) A D * (sh (2 * A + 2 * D) C1 * Z) := by
  push_crossings

example (A B D : ℕ) (C1 : Module.End k (ModelSpace k)) :
    sh (2 * A + 2 * D) C1 * (nestCap (a ^ 2) (A + D) B * Z) =
      nestCap (a ^ 2) (A + D) B * (sh (2 * A + 2 * D + 2 * B) C1 * Z) := by
  push_crossings

example (A B D I2 i2 : ℕ) (C1 : Module.End k (ModelSpace k)) (hI2' : I2 = D + B - 2 * i2) (hi2B : i2 ≤ B)
    (hi2D : i2 ≤ D) :
    sh (2 * A + 2 * D + 2 * B) C1 * (sh A (Vop (a ^ 2) D B i2) * Z) =
      sh A (Vop (a ^ 2) D B i2) * (sh (A + I2 + B + D + A) C1 * Z) := by
  push_crossings

/-! ### Whole steps -/

-- the whole of move4_step, from the word before to the word after
example (A B D I2 I4 P Q i2 i4 : ℕ) (hI2 : I2 = B + D - 2 * i2) (hI4 : I4 = P + Q - 2 * i4) (hi2B : i2 ≤ B)
    (hi2D : i2 ≤ D) (hi4P : i4 ≤ P) (hi4Q : i4 ≤ Q) :
    sh (A + 2 * B + 2 * D) (Vop (a ^ 2) P Q i4) * (sh A (Vop (a ^ 2) D B i2) *
      (bandCross a (A + I2 + B) I4 D * Z)) =
    sh A (Vop (a ^ 2) D B i2) * (bandCross a (A + I2 + B) (P + Q) D *
      (sh (A + I2 + B) (Vop (a ^ 2) P Q i4) * Z)) := by
  push_crossings [bandCross]

end Lightlike.TemperleyLieb.CrossingPushPilot
