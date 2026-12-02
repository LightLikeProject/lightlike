import Lightlike.TuraevViro.Star33Host3Refl
import Lightlike.TuraevViro.MidBandRect
import Lightlike.TuraevViro.Star33Cut3Root
import Lightlike.TuraevViro.Star33Opening
import Lightlike.TuraevViro.Star33Schur

/-!
# A band operator for the cut of `3̂` from the mid-band identity

The closed host at `3̂` (`net15jCut3`), reflected (`closedVal_host3_refl`), is a costate (the reflected bottom part)
and a state (the reflected top part) around the slot. The rectangular mid-band identity
(`closedVal_mid_band_eq_mtr_rect`) turns it into a trace on the band, with the band operator `midX3` from the lower legs
`(124, 014)` to the upper legs `(024, 012)`. Closed with the dumbbell of colour `e` it is the 15j network with `I 3 = e`
(`mtr_midX3`), with no isotopy: the mid-band identity, the reflection of a closed word and the closing of the host
(`net15jCut3_Vop_mul_Wop`) are exact. So the Schur coefficient of `midX3` in the channel `i` is the 15j network with
`I 3 = 124 + 014 - 2i` over `Δ` (`schurCoef_midX3`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

section words

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The reflected bottom part of the host at `3̂`: a costate on `024 + (124 + 014) + t` strands. -/
noncomputable def host3BotRefl : Module.End k (ModelSpace k) := evalWord a (wordRefl (host3BotWord J))

/-- The reflected top part of the host at `3̂`: a state on `024 + (024 + 012) + t` strands. -/
noncomputable def host3TopRefl : Module.End k (ModelSpace k) := evalWord a (wordRefl (host3TopWord J I))

/-- The width of the strands of the host at `3̂` beyond the slot: `t = 014 + 124 + 2·234 + 024`. -/
def host3Tail : ℕ := J {0, 1, 4} + J {1, 2, 4} + 2 * J {2, 3, 4} + J {0, 2, 4}

/-- **The band operator of the cut of `3̂`** from the mid-band identity: from the lower legs `(124, 014)` to the upper
legs `(024, 012)`. -/
noncomputable def midX3 : Module.End k (ModelSpace k) :=
  midBandOpRect a (J {0, 2, 4}) (J {0, 2, 4} + J {0, 1, 2}) (J {1, 2, 4} + J {0, 1, 4}) (host3Tail J)
    (host3BotRefl a J) (host3TopRefl a J I)

theorem isTLWord_host3BotRefl :
    IsTLWord (a ^ 2) (J {0, 2, 4} + (J {1, 2, 4} + J {0, 1, 4}) + host3Tail J) 0
      (host3BotRefl a J : Module.End k (ModelSpace k)) := by
  set q := a ^ 2
  set h := J {0, 2, 4}; set c := J {0, 1, 4}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  have e : (host3BotRefl a J : Module.End k (ModelSpace k)) =
      nestCap q 0 h * (nestCap q h i * (nestCap q (h + 2 * i) j * nestCap q (h + i) c)) := by
    simp [host3BotRefl, host3BotWord, wordRefl, evalWord, Gen.refl, Gen.eval, q, h, c, i, j]
  rw [e]
  have b1 : IsTLWord q (2 * h + 2 * i + 2 * j + 2 * c) (2 * h + 2 * i + 2 * j) (nestCap q (h + i) c) :=
    (isTLWord_nestCap q (m := 2 * h + 2 * i + 2 * j) (by omega) c).cast_counts (by omega) rfl
  have b2 : IsTLWord q (2 * h + 2 * i + 2 * j) (2 * h + 2 * i) (nestCap q (h + 2 * i) j) :=
    (isTLWord_nestCap q (m := 2 * h + 2 * i) (by omega) j).cast_counts (by omega) rfl
  have b3 : IsTLWord q (2 * h + 2 * i) (2 * h) (nestCap q h i) :=
    (isTLWord_nestCap q (m := 2 * h) (by omega) i).cast_counts (by omega) rfl
  have b4 : IsTLWord q (2 * h) 0 (nestCap q 0 h) :=
    (isTLWord_nestCap q (m := 0) (by omega) h).cast_counts (by omega) rfl
  exact (b4.mul (b3.mul (b2.mul b1))).cast_counts (by simp only [host3Tail]; omega) rfl

theorem isTLWord_host3TopRefl (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) 0 (J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2}) + host3Tail J)
      (host3TopRefl a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t1.arms; obtain ⟨_, _, _⟩ := t2.arms; obtain ⟨_, _, _⟩ := t3.arms
  obtain ⟨_, _, _⟩ := t4.arms; obtain ⟨_, _, _⟩ := t5.arms; obtain ⟨_, _, _⟩ := t6.arms
  obtain ⟨_, _, _⟩ := t7.arms; obtain ⟨_, _, _⟩ := t8.arms; obtain ⟨_, _, _⟩ := t9.arms
  obtain ⟨_, _, _⟩ := t10.arms
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  set q := a ^ 2
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I0 := I 0; set I1 := I 1; set I2 := I 2; set I3 := I 3; set I4 := I 4
  have e : (host3TopRefl a J I : Module.End k (ModelSpace k)) =
      sh (h + (h + A) + c) (Vop q i j ((i + j - I0) / 2)) * (sh (h + (h + A) + c + I0) (Vop q j h ((j + h - I1) / 2)) *
      (sh (2 * h + A + c) (Wop q E F ((E + F - I0) / 2)) * (sh (2 * h + A + c + E + F) (Wop q D G ((D + G - I1) / 2)) *
      (nestCup q 0 h * (bundleX (a : k) (eA a) (A + c) F E * (bundleX (a : k) (eA a) (A + c + F) D E *
      (nestCap q (A + c + F + D) B * (sh A (Vop q c F ((c + F - I2) / 2)) *
      (sh (A + I2 + D + B) (Vop q B E ((B + E - I4) / 2)) * (sh A (Wop q B D ((B + D - I2) / 2)) *
      (sh (A + 2 * B + 2 * D) (Wop q A G ((A + G - I4) / 2)) * (nestCup q (A + B) D * (nestCup q A B *
      (nestCup q (2 * A) G * nestCup q 0 A)))))))))))))) := by
    simp [host3TopRefl, host3TopWord, wordRefl, evalWord, Gen.refl, Gen.eval]
    rfl
  rw [e]
  have r1 : IsTLWord q (0) (2 * A) (nestCup q (0) (A)) :=
    (isTLWord_nestCup q (m := 0) (by omega) (A)).cast_counts rfl (by omega)
  have r2 : IsTLWord q (2 * A) (2 * A + 2 * G) (nestCup q (2 * A) (G)) :=
    (isTLWord_nestCup q (m := 2 * A) (by omega) (G)).cast_counts rfl (by omega)
  have r3 : IsTLWord q (2 * A + 2 * G) (2 * A + 2 * B + 2 * G) (nestCup q (A) (B)) :=
    (isTLWord_nestCup q (m := 2 * A + 2 * G) (by omega) (B)).cast_counts rfl (by omega)
  have r4 : IsTLWord q (2 * A + 2 * B + 2 * G) (2 * A + 2 * B + 2 * D + 2 * G) (nestCup q (A + B) (D)) :=
    (isTLWord_nestCup q (m := 2 * A + 2 * B + 2 * G) (by omega) (D)).cast_counts rfl (by omega)
  have r5 : IsTLWord q (2 * A + 2 * B + 2 * D + 2 * G) (A + 2 * B + 2 * D + G + I4) (sh (A + 2 * B + 2 * D) (Wop q
    (A) (G) ((A + G - I4) / 2))) :=
    (isTLWord_sh_Wop q (p := A + 2 * B + 2 * D) (x := A) (y := G) (f := ((A + G - I4) / 2)) (m := A + 2 * B + 2 * D +
      G + I4) (by omega) (by omega)
      (by omega)).cast_counts (by omega) rfl
  have r6 : IsTLWord q (A + 2 * B + 2 * D + G + I4) (A + B + D + G + I2 + I4) (sh (A) (Wop q (B) (D) ((B + D - I2) /
    2))) :=
    (isTLWord_sh_Wop q (p := A) (x := B) (y := D) (f := ((B + D - I2) / 2)) (m := A + B + D + G + I2 + I4) (by omega)
      (by omega)
      (by omega)).cast_counts (by omega) rfl
  have r7 : IsTLWord q (A + B + D + G + I2 + I4) (A + 2 * B + D + E + G + I2) (sh (A + I2 + D + B) (Vop q (B) (E) ((B
    + E - I4) / 2))) :=
    (isTLWord_sh_Vop q (p := A + I2 + D + B) (x := B) (y := E) (f := ((B + E - I4) / 2)) (m := A + B + D + G + I2 +
      I4) (by omega) (by omega)
      (by omega)).cast_counts rfl (by omega)
  have r8 : IsTLWord q (A + 2 * B + D + E + G + I2) (A + 2 * B + D + E + F + G + c) (sh (A) (Vop q (c) (F) ((c + F -
    I2) / 2))) :=
    (isTLWord_sh_Vop q (p := A) (x := c) (y := F) (f := ((c + F - I2) / 2)) (m := A + 2 * B + D + E + G + I2) (by
      omega) (by omega)
      (by omega)).cast_counts rfl (by omega)
  have r9 : IsTLWord q (A + 2 * B + D + E + F + G + c) (A + D + E + F + G + c) (nestCap q (A + c + F + D) (B)) :=
    (isTLWord_nestCap q (m := A + D + E + F + G + c) (by omega) (B)).cast_counts (by omega) rfl
  have r10 : IsTLWord q (A + D + E + F + G + c) (A + D + E + F + G + c) (bundleX (a : k) (eA a) (A + c + F) (D) (E)) :=
    isTLWord_bundleX (m := A + D + E + F + G + c) a (by omega)
  have r11 : IsTLWord q (A + D + E + F + G + c) (A + D + E + F + G + c) (bundleX (a : k) (eA a) (A + c) (F) (E)) :=
    isTLWord_bundleX (m := A + D + E + F + G + c) a (by omega)
  have r12 : IsTLWord q (A + D + E + F + G + c) (A + D + E + F + G + c + 2 * h) (nestCup q (0) (h)) :=
    (isTLWord_nestCup q (m := A + D + E + F + G + c) (by omega) (h)).cast_counts rfl (by omega)
  have r13 : IsTLWord q (A + D + E + F + G + c + 2 * h) (A + E + F + I1 + c + 2 * h) (sh (2 * h + A + c + E + F) (Wop
    q (D) (G) ((D + G - I1) / 2))) :=
    (isTLWord_sh_Wop q (p := 2 * h + A + c + E + F) (x := D) (y := G) (f := ((D + G - I1) / 2)) (m := A + E + F + I1
      + c + 2 * h) (by omega) (by omega)
      (by omega)).cast_counts (by omega) rfl
  have r14 : IsTLWord q (A + E + F + I1 + c + 2 * h) (A + I0 + I1 + c + 2 * h) (sh (2 * h + A + c) (Wop q (E) (F) ((E
    + F - I0) / 2))) :=
    (isTLWord_sh_Wop q (p := 2 * h + A + c) (x := E) (y := F) (f := ((E + F - I0) / 2)) (m := A + I0 + I1 + c + 2 *
      h) (by omega) (by omega)
      (by omega)).cast_counts (by omega) rfl
  have r15 : IsTLWord q (A + I0 + I1 + c + 2 * h) (A + I0 + c + 3 * h + j) (sh (h + (h + A) + c + I0) (Vop q (j) (h)
    ((j + h - I1) / 2))) :=
    (isTLWord_sh_Vop q (p := h + (h + A) + c + I0) (x := j) (y := h) (f := ((j + h - I1) / 2)) (m := A + I0 + I1 + c
      + 2 * h) (by omega) (by omega)
      (by omega)).cast_counts rfl (by omega)
  have r16 : IsTLWord q (A + I0 + c + 3 * h + j) (A + c + 3 * h + i + 2 * j) (sh (h + (h + A) + c) (Vop q (i) (j) ((i
    + j - I0) / 2))) :=
    (isTLWord_sh_Vop q (p := h + (h + A) + c) (x := i) (y := j) (f := ((i + j - I0) / 2)) (m := A + I0 + c + 3 * h +
      j) (by omega) (by omega)
      (by omega)).cast_counts rfl (by omega)
  exact (r16.mul (r15.mul (r14.mul (r13.mul (r12.mul (r11.mul (r10.mul (r9.mul (r8.mul (r7.mul (r6.mul (r5.mul
    (r4.mul (r3.mul (r2.mul r1))))))))))))))).cast_counts rfl
    (by simp only [host3Tail]; omega)

end words

/-- **The band operator closed with the dumbbell of colour `e` is the 15j network with `I 3 = e`**:
`tr_e (W(024, 012) · midX3 · V(124, 014)) = ⟨net15j (I 3 := e)⟩`. -/
theorem mtr_midX3 (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) (e : ℕ)
    (he : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) e) (he' : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) e)
    (hn : 1 ≤ J {0, 2, 4} + J {0, 1, 2}) (hm : 1 ≤ J {1, 2, 4} + J {0, 1, 4}) :
    mtr (a ^ 2) e (Wop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - e) / 2) * midX3 a J I *
        Vop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - e) / 2)) =
      closedVal (net15j a J (Function.update I 3 e) : Module.End k (ModelSpace k)) := by
  obtain ⟨u1, u2, u3⟩ := he.arms
  obtain ⟨v1, v2, v3⟩ := he'.arms
  have hW : IsTLWord (a ^ 2) (J {0, 2, 4} + J {0, 1, 2}) e
      (Wop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - e) / 2) : Module.End k (ModelSpace k)) := by
    have := isTLWord_sh_Wop (k := k) (a ^ 2) (p := 0) (x := J {0, 2, 4}) (y := J {0, 1, 2})
      (f := (J {0, 2, 4} + J {0, 1, 2} - e) / 2) (m := e) u2 u3 (by omega)
    rw [sh_zero_left] at this
    exact this.cast_counts (by omega) rfl
  have hV : IsTLWord (a ^ 2) e (J {1, 2, 4} + J {0, 1, 4})
      (Vop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - e) / 2) : Module.End k (ModelSpace k)) := by
    have := isTLWord_sh_Vop (k := k) (a ^ 2) (p := 0) (x := J {1, 2, 4}) (y := J {0, 1, 4})
      (f := (J {1, 2, 4} + J {0, 1, 4} - e) / 2) (m := e) v2 v3 (by omega)
    rw [sh_zero_left] at this
    exact this.cast_counts rfl (by omega)
  have hX : IsTLWord (a ^ 2) (J {1, 2, 4} + J {0, 1, 4}) (J {0, 2, 4} + J {0, 1, 2}) (midX3 a J I : Module.End k
    (ModelSpace k)) :=
    midBandOpRect_word a (isTLWord_host3BotRefl a J) (isTLWord_host3TopRefl a J I hT)
  rw [mul_assoc, mtr_mul_comm_word (a ^ 2) hW (hX.mul hV), mul_assoc]
  unfold midX3
  rw [← closedVal_mid_band_eq_mtr_rect a hn hm (isTLWord_host3BotRefl a J) (isTLWord_host3TopRefl a J I hT)
      (hV.mul hW)]
  rw [host3BotRefl, host3TopRefl, closedVal_host3_refl a J I hT e he he', net15jCut3_Vop_mul_Wop a J I e he]

/-- **The Schur coefficient of the band operator of the cut of `3̂`** in the channel `i` is the 15j network with
`I 3 = 124 + 014 - 2i` over the quantum dimension. -/
theorem schurCoef_midX3 (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) {i : ℕ}
    (he : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (J {1, 2, 4} + J {0, 1, 4} - 2 * i))
    (he' : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (J {1, 2, 4} + J {0, 1, 4} - 2 * i))
    (hn : 1 ≤ J {0, 2, 4} + J {0, 1, 2}) (hm : 1 ≤ J {1, 2, 4} + J {0, 1, 4})
    (hi : 2 * i ≤ J {1, 2, 4} + J {0, 1, 4}) :
    schurCoef (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) (J {0, 2, 4}) (J {0, 1, 2}) (midX3 a J I : Module.End k (ModelSpace
      k)) i =
      closedVal (net15j a J (Function.update I 3 (J {1, 2, 4} + J {0, 1, 4} - 2 * i)) : Module.End k (ModelSpace k)) /
        chebD (loopVal (a ^ 2)) (J {1, 2, 4} + J {0, 1, 4} - 2 * i) := by
  have h := mtr_midX3 (k := k) a J I hT (J {1, 2, 4} + J {0, 1, 4} - 2 * i) he he' hn hm
  rw [show (J {1, 2, 4} + J {0, 1, 4} - (J {1, 2, 4} + J {0, 1, 4} - 2 * i)) / 2 = i by
    omega] at h
  unfold schurCoef
  rw [h]

end Lightlike.TV
