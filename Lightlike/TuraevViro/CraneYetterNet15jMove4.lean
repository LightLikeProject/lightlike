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

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- **The 15j network with the crossing of `034` and `023` removed**: the top vertex of `1̂` emits `(023, 034)`, the
cap of the two `023` bands closes right after the top vertex of `4̂`, and the band `034` crosses only `012`. -/
noncomputable def net15j₄ (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  nestCap q 0 f012 * nestCap q f012 f034 * nestCap q (f012 + f034) f013 *
  sh f012 (Vop q f034 f013 (arms f013 f034 (I 2))) *
  bandCross a (f012 + I 2 + f013) f012 f034 *
  nestCap q (f012 + I 2 + f013 + f012) f023 *
  sh (f012 + I 2 + f013) (Vop q f012 f023 (arms f012 f023 (I 4))) *
  sh (f012 + I 2 + f013) (Wop q f013 f123 (arms f013 f123 (I 4))) *
  sh f012 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (f012 + f014 + f134) f013 *
  nestCap q 0 f024 *
  sh (2 * f024 + f012 + f014 + f123 + f134) (Vop q f023 f034 (arms f034 f023 (I 1))) *
  sh (2 * f024 + f012 + f014) (Vop q f134 f123 (arms f123 f134 (I 0))) *
  sh f024 (Vop q f024 f012 (arms f024 f012 (I 3))) *
  sh (f024 + I 3 + f014 + I 0) (Wop q f234 f024 (arms f234 f024 (I 1))) *
  sh (f024 + I 3 + f014) (Wop q f124 f234 (arms f124 f234 (I 0))) *
  sh f024 (Wop q f124 f014 (arms f124 f014 (I 3))) *
  nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024

lemma twistEig_ne_zero (a : kˣ) (m b i : ℕ) : twistEig a m b i ≠ 0 := by
  have ha : (a : k) ≠ 0 := a.ne_zero
  unfold twistEig
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero ha))))
    (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ (inv_ne_zero ha))))

/-- The segment of the move: the twist at the top vertex of `1̂` makes a crossing of `034` past `023`; it travels up the
word, merges with the crossing of `034` past `(012, 023)`, and the cap of the two `023` bands absorbs it. -/
theorem move4b_step (a : kˣ) (h A B C D E F G I2 I4 i1 i2 i4 j2 j4 : ℕ) (R : Module.End k (ModelSpace k))
    (hI2 : I2 = C + F - 2 * j2) (hI2' : I2 = D + B - 2 * i2) (hI4 : I4 = B + E - 2 * j4) (hI4' : I4 = A + G - 2 * i4)
    (hj2C : j2 ≤ C) (hj2F : j2 ≤ F) (hj4B : j4 ≤ B) (hj4E : j4 ≤ E) (hi2B : i2 ≤ B) (hi2D : i2 ≤ D)
    (hi4A : i4 ≤ A) (hi4G : i4 ≤ G) (hi1G : i1 ≤ G) (hi1D : i1 ≤ D)
    {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : G + D + 2 ≤ N) :
    nestCap (a ^ 2) (2 * A) G * (nestCap (a ^ 2) A D * (nestCap (a ^ 2) (A + D) B * (sh A (Vop (a ^ 2) D B i2) *
      (bandCross a (A + I2 + B) (A + G) D * (sh (A + I2 + B) (Vop (a ^ 2) A G i4) *
        (sh (A + I2 + B) (Wop (a ^ 2) B E j4) * (sh A (Wop (a ^ 2) C F j2) * (nestCup (a ^ 2) (A + C + F) B *
          (nestCap (a ^ 2) 0 h * (sh (2 * h + A + C + E + F) (Vop (a ^ 2) D G i1) * R)))))))))) =
    (twistEig a G D i1)⁻¹ • (nestCap (a ^ 2) A D * (nestCap (a ^ 2) (A + D) B * (sh A (Vop (a ^ 2) D B i2) *
      (bandCross a (A + I2 + B) A D * (nestCap (a ^ 2) (A + I2 + B + A) G * (sh (A + I2 + B) (Vop (a ^ 2) A G i4) *
        (sh (A + I2 + B) (Wop (a ^ 2) B E j4) * (sh A (Wop (a ^ 2) C F j2) * (nestCup (a ^ 2) (A + C + F) B *
          (nestCap (a ^ 2) 0 h * (sh (2 * h + A + C + E + F) (Vop (a ^ 2) G D i1) * R))))))))))) := by
  set P1 := 2 * h + A + C + E + F with hP1
  -- the twist at the top vertex of `1̂`
  have hlam := twistEig_ne_zero a G D i1
  have t1 : sh P1 (Vop (a ^ 2) D G i1) =
      (twistEig a G D i1)⁻¹ • (bandCross a P1 G D * sh P1 (Vop (a ^ 2) G D i1)) := by
    unfold bandCross
    rw [twist_Vop_sh a P1 hi1G hi1D hd hN, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  -- the crossing `X = bundleX 0 G D`, translated, moves up the word
  set X := (bundleX (a : k) (eA a) 0 G D : Module.End k (ModelSpace k)) with hX
  have b0 : bandCross a P1 G D = sh (A + C + E + F + 2 * h) X := by
    unfold bandCross; rw [hX, sh_bundleX, hP1]; congr 1; ring
  have m1 : nestCap (a ^ 2) 0 h * sh (A + C + E + F + 2 * h) X = sh (A + C + E + F) X * nestCap (a ^ 2) 0 h :=
    nestCap_comm_sh (a ^ 2) (Nat.zero_le _) X h
  have m2 : nestCup (a ^ 2) (A + C + F) B * sh (A + C + E + F) X =
      sh (A + (C + F) + (E + 2 * B)) X * nestCup (a ^ 2) (A + C + F) B := by
    rw [nestCup_comm_sh (a ^ 2) (by omega) X B]; congr 2; ring
  have m3 : sh A (Wop (a ^ 2) C F j2) * sh (A + (C + F) + (E + 2 * B)) X =
      sh (A + I2 + B + (B + E)) X * sh A (Wop (a ^ 2) C F j2) := by
    have h3 := sh_Wop_comm_sh (a ^ 2) A hj2C hj2F (sh (E + 2 * B) X)
    rw [sh_sh, sh_sh, ← hI2] at h3
    rw [show A + (C + F) + (E + 2 * B) = A + (C + F) + (E + 2 * B) by rfl, h3]; congr 2; ring
  have m4 : sh (A + I2 + B) (Wop (a ^ 2) B E j4) * sh (A + I2 + B + (B + E)) X =
      sh (A + I2 + B + (A + G - 2 * i4)) X * sh (A + I2 + B) (Wop (a ^ 2) B E j4) := by
    have h4 := sh_Wop_comm_sh (a ^ 2) (A + I2 + B) hj4B hj4E X
    rwa [← hI4, hI4'] at h4
  have m5 : sh (A + I2 + B) (Vop (a ^ 2) A G i4) * sh (A + I2 + B + (A + G - 2 * i4)) X =
      sh (A + I2 + B + (A + G)) X * sh (A + I2 + B) (Vop (a ^ 2) A G i4) :=
    sh_Vop_comm_sh (a ^ 2) (A + I2 + B) hi4A hi4G X
  -- the two crossings merge
  have m6 : bandCross a (A + I2 + B) (A + G) D * sh (A + I2 + B + (A + G)) X = bandCross a (A + I2 + B) (A + G + G) D := by
    unfold bandCross
    rw [hX, sh_bundleX, ← sh_bundleX a (A + I2 + B) (A + G), ← sh_bundleX_add, ← sh_mul, ← bundleX_split, sh_bundleX]
  -- the cap of the two `023` bands moves down to the crossing
  set C1 := (nestCap (a ^ 2) 0 G : Module.End k (ModelSpace k)) with hC1
  have c1 : nestCap (a ^ 2) (2 * A) G = sh (2 * A) C1 := by rw [hC1, sh_nestCap, zero_add]
  have k1 : sh (2 * A) C1 * nestCap (a ^ 2) A D = nestCap (a ^ 2) A D * sh (2 * A + 2 * D) C1 :=
    (nestCap_comm_sh (a ^ 2) (by omega) C1 D).symm
  have k2 : sh (2 * A + 2 * D) C1 * nestCap (a ^ 2) (A + D) B =
      nestCap (a ^ 2) (A + D) B * sh (2 * A + 2 * D + 2 * B) C1 :=
    (nestCap_comm_sh (a ^ 2) (by omega) C1 B).symm
  have k3 : sh (2 * A + 2 * D + 2 * B) C1 * sh A (Vop (a ^ 2) D B i2) =
      sh A (Vop (a ^ 2) D B i2) * sh (A + I2 + B + D + A) C1 := by
    have h5 := sh_Vop_comm_sh (a ^ 2) A hi2D hi2B (sh (A + D + B) C1)
    rw [sh_sh, sh_sh, ← hI2'] at h5
    rw [show 2 * A + 2 * D + 2 * B = A + (D + B) + (A + D + B) by ring,
      show A + I2 + B + D + A = A + I2 + (A + D + B) by ring, h5]
  have k4 : sh (A + I2 + B + D + A) C1 * bandCross a (A + I2 + B) (A + G + G) D =
      bandCross a (A + I2 + B) A D * nestCap (a ^ 2) (A + I2 + B + A) G := by
    have h6 := bundleX_nestCap_crossed a (A + I2 + B) A D (j := A) le_rfl G
    rw [hC1, sh_nestCap, zero_add]
    unfold bandCross
    rw [show A + 2 * G = A + G + G by ring, show A + I2 + B + D + A = A + I2 + B + D + A by rfl] at h6
    rw [show A + I2 + B + D + A = A + I2 + B + D + A by rfl, ← h6]
  rw [show sh (2 * h + A + C + E + F) (Vop (a ^ 2) D G i1) = sh P1 (Vop (a ^ 2) D G i1) from rfl, t1, b0]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  congr 1
  rw [ra m1, ra m2, ra m3, ra m4, ra m5, ← mul_assoc (bandCross a _ _ _), m6, c1, ra k1, ra k2, ra k3, ra k4]

/-- **The crossing of `034` and `023` is the inverse twist of the top vertex of `1̂`**:
`net15j₃ = (twistEig a f₀₂₃ f₀₃₄ i₁)⁻¹ • net15j₄`. -/
theorem net15j₃_eq_twist (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : J {0, 2, 3} + J {0, 3, 4} + 2 ≤ N) :
    (net15j₃ a J I : Module.End k (ModelSpace k)) =
      (twistEig a (J {0, 2, 3}) (J {0, 3, 4}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2))⁻¹ • net15j₄ a J I := by
  obtain ⟨b1, b2, b3, b4⟩ := h2b
  obtain ⟨t1, t2, t3, t4⟩ := h2t
  obtain ⟨c1, c2, c3, c4⟩ := h4b
  obtain ⟨d1, d2, d3, d4⟩ := h4t
  obtain ⟨e1, e2, e3, e4⟩ := h1t
  unfold net15j₃ net15j₄
  simp only [mul_assoc]
  rw [move4b_step a (J {0, 2, 4}) (J {0, 1, 2}) (J {0, 1, 3}) (J {0, 1, 4}) (J {0, 3, 4}) (J {1, 2, 3}) (J {1, 3, 4})
    (J {0, 2, 3}) (I 2) (I 4) _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd hN]
  simp only [mul_smul_comm]

end Lightlike.TV
