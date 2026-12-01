import Lightlike.TuraevViro.CraneYetterNet15jMove

/-!
# The 15j network: the last crossing above the top vertex of `4̂`

In `net15j₂` the band `034` crosses the tetrahedron band `I 4` just below the top vertex of `4̂`; by naturality
(`bundleX_Vop_crossed`) it crosses the two face bands `(012, 023)` of that vertex just above it instead
(`net15j₂_eq_net15j₃`), with no scalar.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- **The 15j network with the last crossing above the top vertex of `4̂`**: as `net15j₂`, but the top vertex of `4̂`
acts before the crossing, and the band `034` crosses the block `(012, 023)`. -/
noncomputable def net15j₃ (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f034 * nestCap q (f012 + f034) f013 *
  sh f012 (Vop q f034 f013 (arms f013 f034 (I 2))) *
  bandCross a (f012 + I 2 + f013) (f012 + f023) f034 *
  sh (f012 + I 2 + f013) (Vop q f012 f023 (arms f012 f023 (I 4))) *
  sh (f012 + I 2 + f013) (Wop q f013 f123 (arms f013 f123 (I 4))) *
  sh f012 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (f012 + f014 + f134) f013 *
  nestCap q 0 f024 *
  sh (2 * f024 + f012 + f014 + f123 + f134) (Vop q f034 f023 (arms f034 f023 (I 1))) *
  sh (2 * f024 + f012 + f014) (Vop q f134 f123 (arms f123 f134 (I 0))) *
  sh f024 (Vop q f024 f012 (arms f024 f012 (I 3))) *
  sh (f024 + I 3 + f014 + I 0) (Wop q f234 f024 (arms f234 f024 (I 1))) *
  sh (f024 + I 3 + f014) (Wop q f124 f234 (arms f124 f234 (I 0))) *
  sh f024 (Wop q f124 f014 (arms f124 f014 (I 3))) *
  nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024

/-- The segment: the top vertex of `4̂` passes the top vertex of `2̂` and then the crossing. -/
theorem move4_step (a : kˣ) (A B D I2 I4 P Q i2 i4 : ℕ) (Z : Module.End k (ModelSpace k))
    (hI2 : I2 = B + D - 2 * i2) (hI4 : I4 = P + Q - 2 * i4) (hi2B : i2 ≤ B) (hi2D : i2 ≤ D)
    (hi4P : i4 ≤ P) (hi4Q : i4 ≤ Q) :
    sh (A + 2 * B + 2 * D) (Vop (a ^ 2) P Q i4) * (sh A (Vop (a ^ 2) D B i2) *
      (bandCross a (A + I2 + B) I4 D * Z)) =
    sh A (Vop (a ^ 2) D B i2) * (bandCross a (A + I2 + B) (P + Q) D *
      (sh (A + I2 + B) (Vop (a ^ 2) P Q i4) * Z)) := by
  have e1 : sh (A + 2 * B + 2 * D) (Vop (a ^ 2) P Q i4) * sh A (Vop (a ^ 2) D B i2) =
      sh A (Vop (a ^ 2) D B i2) * sh (A + I2 + B + D) (Vop (a ^ 2) P Q i4) := by
    have h := sh_Vop_comm_sh (a ^ 2) A (a := D) (b := B) (e := i2) hi2D hi2B (sh (B + D) (Vop (a ^ 2) P Q i4))
    rw [sh_sh, sh_sh, show A + (D + B - 2 * i2) + (B + D) = A + I2 + B + D by omega,
      show A + (D + B) + (B + D) = A + 2 * B + 2 * D by ring] at h
    exact h.symm
  have e2 : sh (A + I2 + B + D) (Vop (a ^ 2) P Q i4) * bandCross a (A + I2 + B) I4 D =
      bandCross a (A + I2 + B) (P + Q) D * sh (A + I2 + B) (Vop (a ^ 2) P Q i4) := by
    have h := congrArg (sh (A + I2 + B)) (bundleX_Vop_crossed a (x := P) (y := Q) (f := i4) (n := D) hi4P hi4Q)
    rw [sh_mul, sh_mul, sh_bundleX, sh_sh, sh_bundleX, ← hI4] at h
    unfold bandCross
    rw [h.symm]
  rw [← mul_assoc, e1, mul_assoc, ra e2]

/-- **The last crossing moves above the top vertex of `4̂`**: `net15j₂ = net15j₃`. -/
theorem net15j₂_eq_net15j₃ (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    (net15j₂ a J I : Module.End k (ModelSpace k)) = net15j₃ a J I := by
  obtain ⟨t1, t2, t3, t4⟩ := h2t
  obtain ⟨c1, c2, c3, c4⟩ := h4t
  unfold net15j₂ net15j₃
  simp only [mul_assoc]
  rw [move4_step a (J {0, 1, 2}) (J {0, 1, 3}) (J {0, 3, 4}) (I 2) (I 4) (J {0, 1, 2}) (J {0, 2, 3}) _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

end Lightlike.TV
