import Lightlike.TuraevViro.CraneYetterNet15jSteps
import Lightlike.TemperleyLieb.RainbowCross

/-!
# The 15j network: moving the second crossing

In `net15j₁` the band `034` crosses the band `123` before `123` enters the bottom vertex of `4̂` together with `013`.
Moving the crossing past that vertex (`bundleX_Wop_crossed`) leaves the band `034` crossing the tetrahedron band `I 4`
and the band `013`; the crossing with `013`, just below the two caps that close `013` and `034` on the top vertex of
`2̂`, moves to the legs of that vertex (`nestCap_mul_bundleX_slide`) and is its twist (`twist_Vop_sh`):
`net15j₁ = twistEig a f₀₁₃ f₀₃₄ i₂ • net15j₂` (`net15j₁_eq_twist`), where in `net15j₂` the band `034` crosses only
`I 4` and the top vertex of `2̂` emits `(034, 013)`.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- **The 15j network with the second crossing moved**: as `net15j₁`, but the cup of `013` lies between `134` and
`123`, the band `034` crosses the band `I 4` after the bottom vertex of `4̂`, and the top vertex of `2̂` emits
`(034, 013)`. -/
noncomputable def net15j₂ (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f034 * nestCap q (f012 + f034) f013 *
  sh (f012 + 2 * f013 + 2 * f034) (Vop q f012 f023 (arms f012 f023 (I 4))) *
  sh f012 (Vop q f034 f013 (arms f013 f034 (I 2))) *
  bandCross a (f012 + I 2 + f013) (I 4) f034 *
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

/-- The move of the second crossing, on the segment of the word between the caps of `013`, `034` and the crossing. -/
theorem move_step (a : kˣ) (A B C D E F I2 I4 i2 j2 j4 : ℕ) (Y4 Z : Module.End k (ModelSpace k))
    (hI2 : I2 = C + F - 2 * j2) (hI2' : I2 = B + D - 2 * i2) (hI4 : I4 = B + E - 2 * j4)
    (hj2C : j2 ≤ C) (hj2F : j2 ≤ F) (hj4B : j4 ≤ B) (hj4E : j4 ≤ E) (hi2B : i2 ≤ B) (hi2D : i2 ≤ D)
    {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : B + D + 2 ≤ N) :
    nestCap (a ^ 2) A B * (nestCap (a ^ 2) (A + B) D * (sh (A + 2 * B + 2 * D) Y4 *
      (sh A (Vop (a ^ 2) B D i2) * (sh (A + I2 + D + B) (Wop (a ^ 2) B E j4) *
        (sh A (Wop (a ^ 2) C F j2) * (nestCup (a ^ 2) (A + C + F + D) B * (bandCross a (A + C + F) E D * Z))))))) =
    twistEig a B D i2 • (nestCap (a ^ 2) A D * (nestCap (a ^ 2) (A + D) B * (sh (A + 2 * B + 2 * D) Y4 *
      (sh A (Vop (a ^ 2) D B i2) * (bandCross a (A + I2 + B) I4 D * (sh (A + I2 + B) (Wop (a ^ 2) B E j4) *
        (sh A (Wop (a ^ 2) C F j2) * (nestCup (a ^ 2) (A + C + F) B * Z)))))))) := by
  -- e1: the cup of `013` moves below the crossing
  have e1 : nestCup (a ^ 2) (A + C + F + D) B * bandCross a (A + C + F) E D =
      bandCross a (A + C + F) B D * bandCross a (A + C + F + B) (B + E) D * nestCup (a ^ 2) (A + C + F) B := by
    have h := bundleX_nestCup_crossed a (A + C + F) E D (j := 0) (Nat.zero_le _) B
    have hs : bundleX (a : k) (eA a) (A + C + F) (B + (B + E)) D =
        bundleX (a : k) (eA a) (A + C + F) B D * bundleX (a : k) (eA a) (A + C + F + B) (B + E) D := by
      rw [← sh_bundleX a (A + C + F), bundleX_split, sh_mul, sh_bundleX, sh_bundleX_add]
    rw [add_zero, show E + 2 * B = B + (B + E) by ring, hs] at h
    unfold bandCross
    rw [show A + C + F + D = A + C + F + D + 0 by rfl, ← h]
  -- e3: the bottom vertex of `2̂` moves past both crossings
  have hX1 : bandCross a (A + C + F) B D = sh (A + (C + F)) (bundleX (a : k) (eA a) 0 B D) := by
    unfold bandCross; rw [sh_bundleX, add_assoc A C F]
  have hX2 : bandCross a (A + C + F + B) (B + E) D = sh (A + (C + F)) (bundleX (a : k) (eA a) B (B + E) D) := by
    unfold bandCross; rw [sh_bundleX_add, add_assoc A C F]
  have e3 : sh A (Wop (a ^ 2) C F j2) * (bandCross a (A + C + F) B D * bandCross a (A + C + F + B) (B + E) D) =
      bandCross a (A + I2) B D * bandCross a (A + I2 + B) (B + E) D * sh A (Wop (a ^ 2) C F j2) := by
    rw [hX1, hX2, ← mul_assoc, sh_Wop_comm_sh (a ^ 2) A hj2C hj2F, mul_assoc, sh_Wop_comm_sh (a ^ 2) A hj2C hj2F,
      ← mul_assoc, ← hI2]
    unfold bandCross
    rw [sh_bundleX, sh_bundleX_add, show A + I2 + B = A + I2 + B by rfl]
  -- e4, e5: the bottom vertex of `4̂` passes the first crossing and moves through the second
  have e4 : sh (A + I2 + D + B) (Wop (a ^ 2) B E j4) * bandCross a (A + I2) B D =
      bandCross a (A + I2) B D * sh (A + I2 + D + B) (Wop (a ^ 2) B E j4) :=
    (bundleX_comm_sh a (A + I2) B D (by omega) _).symm
  have e5 : sh (A + I2 + D + B) (Wop (a ^ 2) B E j4) * bandCross a (A + I2 + B) (B + E) D =
      bandCross a (A + I2 + B) I4 D * sh (A + I2 + B) (Wop (a ^ 2) B E j4) := by
    have h := bundleX_Wop_crossed a (x := B) (y := E) (f := j4) (n := D) hj4B hj4E
    have h' := congrArg (sh (A + I2 + B)) h
    rw [sh_mul, sh_mul, sh_bundleX, sh_sh, sh_bundleX, ← hI4] at h'
    unfold bandCross
    rw [show A + I2 + D + B = A + I2 + B + D by ring, ← h']
  -- e6: the top vertex of `2̂` carries the first crossing up
  have e6 : sh A (Vop (a ^ 2) B D i2) * bandCross a (A + I2) B D = bandCross a (A + (B + D)) B D *
      sh A (Vop (a ^ 2) B D i2) := by
    unfold bandCross
    rw [hI2', ← sh_bundleX a (A + (B + D - 2 * i2)), sh_Vop_comm_sh (a ^ 2) A hi2B hi2D, sh_bundleX]
  -- e7: past the top vertex of `4̂`
  have e7 : sh (A + 2 * B + 2 * D) Y4 * bandCross a (A + (B + D)) B D =
      bandCross a (A + (B + D)) B D * sh (A + 2 * B + 2 * D) Y4 :=
    (bundleX_comm_sh a _ B D (by omega) _).symm
  have e7' : sh (A + 2 * B + 2 * D) Y4 * bandCross a A B D = bandCross a A B D * sh (A + 2 * B + 2 * D) Y4 :=
    (bundleX_comm_sh a _ B D (by omega) _).symm
  -- e8: the caps, the rainbow slide
  have e8 : nestCap (a ^ 2) A B * (nestCap (a ^ 2) (A + B) D * bandCross a (A + (B + D)) B D) =
      nestCap (a ^ 2) A D * (nestCap (a ^ 2) (A + D) B * bandCross a A B D) := by
    rw [← mul_assoc, ← mul_assoc, ← nestCap_add]
    unfold bandCross
    rw [nestCap_mul_bundleX_slide, show B + D = D + B by ring, nestCap_add]
  -- e9: the twist of the top vertex of `2̂`
  have e9 : bandCross a A B D * sh A (Vop (a ^ 2) B D i2) = twistEig a B D i2 • sh A (Vop (a ^ 2) D B i2) :=
    twist_Vop_sh a A hi2B hi2D hd hN
  have e1' : ∀ R : Module.End k (ModelSpace k), nestCup (a ^ 2) (A + C + F + D) B * (bandCross a (A + C + F) E D * R) =
      bandCross a (A + C + F) B D * (bandCross a (A + C + F + B) (B + E) D * (nestCup (a ^ 2) (A + C + F) B * R)) :=
    fun R => by have := congrArg (· * R) e1; simpa only [mul_assoc] using this
  have e3' : ∀ R : Module.End k (ModelSpace k), sh A (Wop (a ^ 2) C F j2) *
      (bandCross a (A + C + F) B D * (bandCross a (A + C + F + B) (B + E) D * R)) =
      bandCross a (A + I2) B D * (bandCross a (A + I2 + B) (B + E) D * (sh A (Wop (a ^ 2) C F j2) * R)) :=
    fun R => by have := congrArg (· * R) e3; simpa only [mul_assoc] using this
  have e8' : ∀ R : Module.End k (ModelSpace k), nestCap (a ^ 2) A B * (nestCap (a ^ 2) (A + B) D *
      (bandCross a (A + (B + D)) B D * R)) =
      nestCap (a ^ 2) A D * (nestCap (a ^ 2) (A + D) B * (bandCross a A B D * R)) :=
    fun R => by have := congrArg (· * R) e8; simpa only [mul_assoc] using this
  rw [e1', e3', ra e4, ra e5, ra e6, ra e7, e8', ← ra e7', ras e9]
  simp only [mul_smul_comm]

/-- An admissible triad of colours: the triangle inequalities and an even sum. -/
def IsTriad (x y z : ℕ) : Prop := z ≤ x + y ∧ x ≤ y + z ∧ y ≤ x + z ∧ (x + y + z) % 2 = 0

/-- **The second crossing of the 15j network**: `net15j₁ = twistEig a f₀₁₃ f₀₃₄ i₂ • net15j₂`, the twist eigenvalue of
the top vertex `(013, 034; I 2)` of `2̂`. -/
theorem net15j₁_eq_twist (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4))
    {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : J {0, 1, 3} + J {0, 3, 4} + 2 ≤ N) :
    (net15j₁ a J I : Module.End k (ModelSpace k)) =
      twistEig a (J {0, 1, 3}) (J {0, 3, 4}) ((J {0, 1, 3} + J {0, 3, 4} - I 2) / 2) • net15j₂ a J I := by
  obtain ⟨b1, b2, b3, b4⟩ := h2b
  obtain ⟨t1, t2, t3, t4⟩ := h2t
  obtain ⟨c1, c2, c3, c4⟩ := h4b
  unfold net15j₁ net15j₂
  simp only [mul_assoc]
  rw [move_step a (J {0, 1, 2}) (J {0, 1, 3}) (J {0, 1, 4}) (J {0, 3, 4}) (J {1, 2, 3}) (J {1, 3, 4}) (I 2) (I 4)
    _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd hN]
  simp only [mul_smul_comm]

end Lightlike.TV
