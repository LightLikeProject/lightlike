import Lightlike.TuraevViro.CraneYetterNet15jMove4
import Lightlike.TemperleyLieb.CrossingCapMoving
import Lightlike.TemperleyLieb.CrossingPushPlanar

/-!
# The 15j network: the last crossing on the tetrahedron band `I 1`

In `net15j₄` the band `034` crosses the face band `012` of the top vertex of `4̂`, just below the caps. The twist of
that vertex makes a crossing of its two face bands `(012, 023)`; it merges with the crossing of `034` into the crossing
of the block `(023, 023, 034)` over `012`, the cap of the two `023` bands passes the crossed band
(`nestCap_bundleX_moving`), and by naturality through the top vertex of `1̂` (`bundleX_Vop`) the crossing is the
crossing of the tetrahedron band `I 1` over `012`: `net15j₄ = twistEig a f₀₁₂ f₀₂₃ i₄ • net15j₅`
(`net15j₄_eq_twist`). In `net15j₅` the crossing joins two edges at the same level of the Möbius ladder of the 15j
graph.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- **The 15j network with the last crossing on the band `I 1`**: as `net15j₄`, but the top vertex of `4̂` emits
`(023, 012)`, the tetrahedron band `I 1` crosses `012` just above it, and the top vertex of `1̂` acts after that
crossing, followed by the cap of the two `023` bands. -/
noncomputable def net15j₅ (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  nestCap q 0 f012 * nestCap q f012 f034 * nestCap q (f012 + f034) f013 *
  sh f012 (Vop q f034 f013 (arms f013 f034 (I 2))) *
  nestCap q (f012 + I 2 + f013) f023 *
  sh (f012 + I 2 + f013 + f023) (Vop q f023 f034 (arms f034 f023 (I 1))) *
  bandCross a (f012 + I 2 + f013 + f023) f012 (I 1) *
  sh (f012 + I 2 + f013) (Vop q f023 f012 (arms f012 f023 (I 4))) *
  sh (f012 + I 2 + f013) (Wop q f013 f123 (arms f013 f123 (I 4))) *
  sh f012 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (f012 + f014 + f134) f013 *
  nestCap q 0 f024 *
  sh (2 * f024 + f012 + f014) (Vop q f134 f123 (arms f123 f134 (I 0))) *
  sh f024 (Vop q f024 f012 (arms f024 f012 (I 3))) *
  sh (f024 + I 3 + f014 + I 0) (Wop q f234 f024 (arms f234 f024 (I 1))) *
  sh (f024 + I 3 + f014) (Wop q f124 f234 (arms f124 f234 (I 0))) *
  sh f024 (Wop q f124 f014 (arms f124 f014 (I 3))) *
  nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024

/-- The segment of the move: the twist at the top vertex of `4̂` makes a crossing of `012` and `023`; it merges with
the crossing of `034`, the cap of the two `023` bands passes the crossed band, and the top vertex of `1̂` passes the
crossing and moves down the word to its place in `net15j₄`. -/
theorem move5_step (a : kˣ) (h A B C D E F G I1 I2 I4 i1 i4 j2 j4 : ℕ) (R : Module.End k (ModelSpace k))
    (hI1 : I1 = G + D - 2 * i1) (hI2 : I2 = C + F - 2 * j2) (hI4 : I4 = B + E - 2 * j4) (hI4' : I4 = A + G - 2 * i4)
    (hj2C : j2 ≤ C) (hj2F : j2 ≤ F) (hj4B : j4 ≤ B) (hj4E : j4 ≤ E) (hi4A : i4 ≤ A) (hi4G : i4 ≤ G)
    (hi1G : i1 ≤ G) (hi1D : i1 ≤ D)
    {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : A + G + 2 ≤ N) :
    bandCross a (A + I2 + B) A D * (nestCap (a ^ 2) (A + I2 + B + A) G * (sh (A + I2 + B) (Vop (a ^ 2) A G i4) *
      (sh (A + I2 + B) (Wop (a ^ 2) B E j4) * (sh A (Wop (a ^ 2) C F j2) * (nestCup (a ^ 2) (A + C + F) B *
        (nestCap (a ^ 2) 0 h * (sh (2 * h + A + C + E + F) (Vop (a ^ 2) G D i1) * R))))))) =
    twistEig a A G i4 • (nestCap (a ^ 2) (A + I2 + B) G * (sh (A + I2 + B + G) (Vop (a ^ 2) G D i1) *
      (bandCross a (A + I2 + B + G) A I1 * (sh (A + I2 + B) (Vop (a ^ 2) G A i4) *
        (sh (A + I2 + B) (Wop (a ^ 2) B E j4) * (sh A (Wop (a ^ 2) C F j2) * (nestCup (a ^ 2) (A + C + F) B *
          (nestCap (a ^ 2) 0 h * R)))))))) := by
  set P := A + I2 + B with hP
  -- the twist at the top vertex of `4̂`
  have hlam := twistEig_ne_zero a A G i4
  have t1 : sh P (Vop (a ^ 2) G A i4) = (twistEig a A G i4)⁻¹ • (bandCross a P A G * sh P (Vop (a ^ 2) A G i4)) := by
    unfold bandCross
    rw [twist_Vop_sh a P hi4A hi4G hd hN, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  -- the top vertex of `1̂` passes the crossing of `I 1`
  have v1 : ∀ Z : Module.End k (ModelSpace k), sh (P + G) (Vop (a ^ 2) G D i1) * (bandCross a (P + G) A I1 * Z) =
      bandCross a (P + G) A (G + D) * (sh (P + G + A) (Vop (a ^ 2) G D i1) * Z) := fun Z => by
    unfold bandCross
    exact push_Vop_moving a hi1G hi1D rfl hI1 Z
  -- the two crossings of `012` merge
  have m1 : ∀ Z : Module.End k (ModelSpace k), bandCross a (P + G) A (G + D) * (bandCross a P A G * Z) =
      bandCross a P A (2 * G + D) * Z := fun Z => by
    unfold bandCross
    rw [← mul_assoc, ← bundleX_add_right, show G + (G + D) = 2 * G + D by ring]
  -- the cap of the two `023` bands passes the crossed band
  have c1 : ∀ Z : Module.End k (ModelSpace k), nestCap (a ^ 2) P G * (bandCross a P A (2 * G + D) * Z) =
      bandCross a P A D * (nestCap (a ^ 2) (P + A) G * Z) := fun Z => by
    unfold bandCross
    rw [← mul_assoc, nestCap_bundleX_moving, mul_assoc]
  -- the top vertex of `1̂` passes the crossing of `012` and `023`
  have f1 : ∀ Z : Module.End k (ModelSpace k), sh (P + G + A) (Vop (a ^ 2) G D i1) * (bandCross a P A G * Z) =
      bandCross a P A G * (sh (P + G + A) (Vop (a ^ 2) G D i1) * Z) := fun Z => by
    unfold bandCross
    exact push_far_left a (by omega) _ Z
  rw [t1]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hlam, one_smul, mul_assoc]
  rw [v1, f1, m1, c1]
  -- the top vertex of `1̂` moves down the word
  push_crossings

/-- **The last crossing of the 15j network on the band `I 1`**: `net15j₄ = twistEig a f₀₁₂ f₀₂₃ i₄ • net15j₅`. -/
theorem net15j₄_eq_twist (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4))
    (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : J {0, 1, 2} + J {0, 2, 3} + 2 ≤ N) :
    (net15j₄ a J I : Module.End k (ModelSpace k)) =
      twistEig a (J {0, 1, 2}) (J {0, 2, 3}) ((J {0, 1, 2} + J {0, 2, 3} - I 4) / 2) • net15j₅ a J I := by
  obtain ⟨b1, b2, b3, b4⟩ := h2b
  obtain ⟨c1, c2, c3, c4⟩ := h4b
  obtain ⟨d1, d2, d3, d4⟩ := h4t
  obtain ⟨e1, e2, e3, e4⟩ := h1t
  unfold net15j₄ net15j₅
  simp only [mul_assoc]
  rw [move5_step a (J {0, 2, 4}) (J {0, 1, 2}) (J {0, 1, 3}) (J {0, 1, 4}) (J {0, 3, 4}) (J {1, 2, 3}) (J {1, 3, 4})
    (J {0, 2, 3}) (I 1) (I 2) (I 4) _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd hN]
  simp only [mul_smul_comm]

end Lightlike.TV
