import Lightlike.TuraevViro.Star33Host1ReflQ
import Lightlike.TuraevViro.Star33MidX3Q

/-!
# A band operator for the cut of `1̂` with any crossing coefficient

The closed host at `1̂` with crossing coefficient `c`, reflected (`closedVal_host1Q_refl`), is a costate (the reflected
bottom part) and a state (the reflected top part) around the slot at `024 + I3 + 014 + I0`, with no strands beyond it.
The rectangular mid-band identity (`closedVal_mid_band_eq_mtr_rect`) turns it into a trace on the band, with the band
operator `midX1Q a c` from the lower legs `(234, 024)` to the upper legs `(034, 023)`. For a coefficient of a
Temperley–Lieb family, closed with the dumbbell of colour `e` it is the 15j network `net15jQ (a²) c` with `I 1 = e`
(`mtr_midX1Q`), so its Schur coefficients are those networks over the quantum dimension (`schurCoef_midX1Q`). At
`c = a` it is the band operator of `net15j a` (`schurCoef_midX1Q_self`), at `c = a⁻¹` that of the network with all
crossings inverted, `net15j a⁻¹` (`schurCoef_midX1Q_inv`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

section words

variable (a : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The reflected bottom part of the host at `1̂`, with crossing coefficient `c` (it has no crossings). -/
noncomputable def host1BotReflQ : Module.End k (ModelSpace k) := evalWordQ a c (wordRefl (host1BotWord J I))

/-- The reflected top part of the host at `1̂`, with crossing coefficient `c`. -/
noncomputable def host1TopReflQ : Module.End k (ModelSpace k) := evalWordQ a c (wordRefl (host1TopWord J I))

/-- **The band operator of the cut of `1̂` with crossing coefficient `c`**: from the lower legs `(234, 024)` to the
upper legs `(034, 023)`. -/
noncomputable def midX1Q : Module.End k (ModelSpace k) :=
  midBandOpRect a (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) (J {0, 3, 4} + J {0, 2, 3}) (J {2, 3, 4} + J {0, 2, 4}) 0
    (host1BotReflQ a c J I) (host1TopReflQ a c J I)

theorem isTLWord_host1BotReflQ (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + (J {2, 3, 4} + J {0, 2, 4}) + 0) 0
      (host1BotReflQ a c J I : Module.End k (ModelSpace k)) := by
  obtain ⟨_, _, _, _, _, _, _, _, t0b, t3b⟩ := hT
  obtain ⟨_, _, _⟩ := t0b.arms; obtain ⟨_, _, _⟩ := t3b.arms
  clear t0b t3b
  set q := a ^ 2
  set h := J {0, 2, 4}; set c' := J {0, 1, 4}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I0 := I 0; set I3 := I 3
  have e : (host1BotReflQ a c J I : Module.End k (ModelSpace k)) =
      nestCap q 0 h * (nestCap q h i * (nestCap q (h + 2 * i) j * (nestCap q (h + i) c' *
        (sh h (Vop q i c' ((i + c' - I3) / 2)) * sh (h + I3 + c') (Vop q i j ((i + j - I0) / 2)))))) := by
    simp [host1BotReflQ, host1BotWord, wordRefl, evalWordQ, Gen.refl, Gen.evalQ, q, h, c', i, j, I0, I3]
  rw [e]
  have v0 : IsTLWord q (h + I3 + c' + I0 + j + h) (h + I3 + c' + i + 2 * j + h)
      (sh (h + I3 + c') (Vop q i j ((i + j - I0) / 2))) :=
    (isTLWord_sh_Vop q (p := h + I3 + c') (x := i) (y := j) (f := (i + j - I0) / 2) (m := h + I3 + c' + I0 + j + h)
      (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have v3 : IsTLWord q (h + I3 + c' + i + 2 * j + h) (2 * h + 2 * i + 2 * j + 2 * c')
      (sh h (Vop q i c' ((i + c' - I3) / 2))) :=
    (isTLWord_sh_Vop q (p := h) (x := i) (y := c') (f := (i + c' - I3) / 2) (m := h + I3 + c' + i + 2 * j + h)
      (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have b1 : IsTLWord q (2 * h + 2 * i + 2 * j + 2 * c') (2 * h + 2 * i + 2 * j) (nestCap q (h + i) c') :=
    (isTLWord_nestCap q (m := 2 * h + 2 * i + 2 * j) (by omega) c').cast_counts (by omega) rfl
  have b2 : IsTLWord q (2 * h + 2 * i + 2 * j) (2 * h + 2 * i) (nestCap q (h + 2 * i) j) :=
    (isTLWord_nestCap q (m := 2 * h + 2 * i) (by omega) j).cast_counts (by omega) rfl
  have b3 : IsTLWord q (2 * h + 2 * i) (2 * h) (nestCap q h i) :=
    (isTLWord_nestCap q (m := 2 * h) (by omega) i).cast_counts (by omega) rfl
  have b4 : IsTLWord q (2 * h) 0 (nestCap q 0 h) :=
    (isTLWord_nestCap q (m := 0) (by omega) h).cast_counts (by omega) rfl
  exact (b4.mul (b3.mul (b2.mul (b1.mul (v3.mul v0))))).cast_counts (by omega) rfl

theorem isTLWord_host1TopReflQ (cc : k) (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) 0 (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + (J {0, 3, 4} + J {0, 2, 3}) + 0)
      (host1TopReflQ a cc J I : Module.End k (ModelSpace k)) := by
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
  have e : (host1TopReflQ a cc J I : Module.End k (ModelSpace k)) =
      sh h (Wop q h A ((h + A - I3) / 2)) * (sh (2 * h + A + c) (Wop q E F ((E + F - I0) / 2)) *
      (nestCup q 0 h * (bundleX cc (eA a) (A + c) F E * (bundleX cc (eA a) (A + c + F) D E *
      (nestCap q (A + c + F + D) B * (sh A (Vop q c F ((c + F - I2) / 2)) *
      (sh (A + I2 + D + B) (Vop q B E ((B + E - I4) / 2)) * (sh A (Wop q B D ((B + D - I2) / 2)) *
      (sh (A + 2 * B + 2 * D) (Wop q A G ((A + G - I4) / 2)) * (nestCup q (A + B) D * (nestCup q A B *
      (nestCup q (2 * A) G * nestCup q 0 A)))))))))))) := by
    simp [host1TopReflQ, host1TopWord, wordRefl, evalWordQ, Gen.refl, Gen.evalQ]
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
  have r10 : IsTLWord q (A + D + E + F + G + c) (A + D + E + F + G + c) (bundleX cc (eA a) (A + c + F) (D) (E)) :=
    isTLWord_bundleX_coef (m := A + D + E + F + G + c) (a ^ 2) cc (by omega)
  have r11 : IsTLWord q (A + D + E + F + G + c) (A + D + E + F + G + c) (bundleX cc (eA a) (A + c) (F) (E)) :=
    isTLWord_bundleX_coef (m := A + D + E + F + G + c) (a ^ 2) cc (by omega)
  have r12 : IsTLWord q (A + D + E + F + G + c) (A + D + E + F + G + c + 2 * h) (nestCup q (0) (h)) :=
    (isTLWord_nestCup q (m := A + D + E + F + G + c) (by omega) (h)).cast_counts rfl (by omega)
  have r13 : IsTLWord q (A + D + E + F + G + c + 2 * h) (A + D + G + c + 2 * h + I0) (sh (2 * h + A + c) (Wop
    q E F ((E + F - I0) / 2))) :=
    (isTLWord_sh_Wop q (p := 2 * h + A + c) (x := E) (y := F) (f := ((E + F - I0) / 2)) (m := A + D + G + c + 2 * h
      + I0) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have r14 : IsTLWord q (A + D + G + c + 2 * h + I0) (D + G + c + h + I0 + I3) (sh h (Wop q h A ((h + A - I3) /
    2))) :=
    (isTLWord_sh_Wop q (p := h) (x := h) (y := A) (f := ((h + A - I3) / 2)) (m := D + G + c + h + I0 + I3) (by omega)
      (by omega) (by omega)).cast_counts (by omega) rfl
  exact (r14.mul (r13.mul (r12.mul (r11.mul (r10.mul (r9.mul (r8.mul (r7.mul (r6.mul (r5.mul
    (r4.mul (r3.mul (r2.mul r1))))))))))))).cast_counts rfl (by omega)

end words

/-- **The band operator of the cut of `1̂` with crossing coefficient `c`, closed with the dumbbell of colour `e`, is the
15j network with crossing coefficient `c` and `I 1 = e`**:
`tr_e (W(034, 023) · midX1Q · V(234, 024)) = ⟨net15jQ (a²) c (I 1 := e)⟩`. -/
theorem mtr_midX1Q (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (J : Finset (Fin 5) → ℕ)
    (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) (e : ℕ)
    (he : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) e) (he' : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) e)
    (hn : 1 ≤ J {0, 3, 4} + J {0, 2, 3}) (hm : 1 ≤ J {2, 3, 4} + J {0, 2, 4}) :
    mtr (a ^ 2) e (Wop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - e) / 2) * midX1Q a c J I *
        Vop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - e) / 2)) =
      closedVal (net15jQ (a ^ 2) c J (Function.update I 1 e) : Module.End k (ModelSpace k)) := by
  obtain ⟨u1, u2, u3⟩ := he.arms
  obtain ⟨v1, v2, v3⟩ := he'.arms
  have hW : IsTLWord (a ^ 2) (J {0, 3, 4} + J {0, 2, 3}) e
      (Wop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - e) / 2) : Module.End k (ModelSpace k)) := by
    have := isTLWord_sh_Wop (k := k) (a ^ 2) (p := 0) (x := J {0, 3, 4}) (y := J {0, 2, 3})
      (f := (J {0, 3, 4} + J {0, 2, 3} - e) / 2) (m := e) u2 u3 (by omega)
    rw [sh_zero_left] at this
    exact this.cast_counts (by omega) rfl
  have hV : IsTLWord (a ^ 2) e (J {2, 3, 4} + J {0, 2, 4})
      (Vop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - e) / 2) : Module.End k (ModelSpace k)) := by
    have := isTLWord_sh_Vop (k := k) (a ^ 2) (p := 0) (x := J {2, 3, 4}) (y := J {0, 2, 4})
      (f := (J {2, 3, 4} + J {0, 2, 4} - e) / 2) (m := e) v2 v3 (by omega)
    rw [sh_zero_left] at this
    exact this.cast_counts rfl (by omega)
  have hX : IsTLWord (a ^ 2) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3})
      (midX1Q a c J I : Module.End k (ModelSpace k)) :=
    midBandOpRect_word a (isTLWord_host1BotReflQ a c J I hT) (isTLWord_host1TopReflQ a J I c hT)
  rw [mul_assoc, mtr_mul_comm_word (a ^ 2) hW (hX.mul hV), mul_assoc]
  unfold midX1Q
  rw [← closedVal_mid_band_eq_mtr_rect a hn hm (isTLWord_host1BotReflQ a c J I hT)
      (isTLWord_host1TopReflQ a J I c hT) (hV.mul hW)]
  obtain ⟨_, _, _, _, _, t0t, t3t, _, _, _⟩ := id hT
  rw [host1BotReflQ, host1TopReflQ, closedVal_host1Q_refl a hTL J I hT e he he',
    host1Q_Vop_mul_Wop a c J I e t0t t3t]

/-- **The Schur coefficient of the band operator of the cut of `1̂` with crossing coefficient `c`** in the channel `i`
is the 15j network with crossing coefficient `c` and `I 1 = 234 + 024 - 2i` over the quantum dimension. -/
theorem schurCoef_midX1Q (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) {i : ℕ}
    (he : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (J {2, 3, 4} + J {0, 2, 4} - 2 * i))
    (he' : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (J {2, 3, 4} + J {0, 2, 4} - 2 * i))
    (hn : 1 ≤ J {0, 3, 4} + J {0, 2, 3}) (hm : 1 ≤ J {2, 3, 4} + J {0, 2, 4})
    (hi : 2 * i ≤ J {2, 3, 4} + J {0, 2, 4}) :
    schurCoef (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) (J {0, 3, 4}) (J {0, 2, 3})
        (midX1Q a c J I : Module.End k (ModelSpace k)) i =
      closedVal (net15jQ (a ^ 2) c J (Function.update I 1 (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) :
          Module.End k (ModelSpace k)) /
        chebD (loopVal (a ^ 2)) (J {2, 3, 4} + J {0, 2, 4} - 2 * i) := by
  have h := mtr_midX1Q (k := k) a hTL J I hT (J {2, 3, 4} + J {0, 2, 4} - 2 * i) he he' hn hm
  rw [show (J {2, 3, 4} + J {0, 2, 4} - (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) / 2 = i by
    omega] at h
  unfold schurCoef
  rw [h]

lemma net15jAdmissible_update1 {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ} (hT : Net15jAdmissible J I) {e : ℕ}
    (he : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) e) (he' : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) e) :
    Net15jAdmissible J (Function.update I 1 e) := by
  obtain ⟨t4t, t2t, t4b, t2b, _, t0t, t3t, _, t0b, t3b⟩ := hT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simpa [Function.update_apply] using ‹_›

/-- **The Schur coefficient of the band operator of the cut of `1̂`** (crossing coefficient `a`) in the channel `i` is
the 15j network with `I 1 = 234 + 024 - 2i` over the quantum dimension. -/
theorem schurCoef_midX1Q_self (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) {i : ℕ}
    (he : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (J {2, 3, 4} + J {0, 2, 4} - 2 * i))
    (he' : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (J {2, 3, 4} + J {0, 2, 4} - 2 * i))
    (hn : 1 ≤ J {0, 3, 4} + J {0, 2, 3}) (hm : 1 ≤ J {2, 3, 4} + J {0, 2, 4})
    (hi : 2 * i ≤ J {2, 3, 4} + J {0, 2, 4}) :
    schurCoef (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) (J {0, 3, 4}) (J {0, 2, 3})
        (midX1Q a (a : k) J I : Module.End k (ModelSpace k)) i =
      closedVal (net15j a J (Function.update I 1 (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) :
          Module.End k (ModelSpace k)) /
        chebD (loopVal (a ^ 2)) (J {2, 3, 4} + J {0, 2, 4} - 2 * i) :=
  schurCoef_midX1Q a (isTL_eA a) J I hT he he' hn hm hi

/-- **The Schur coefficient of the inverted band operator of the cut of `1̂`** in the channel `i` is the 15j network
with all crossings inverted, `net15j a⁻¹`, with `I 1 = 234 + 024 - 2i`, over the quantum dimension at `q = a²`. -/
theorem schurCoef_midX1Q_inv (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) {i : ℕ}
    (he : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (J {2, 3, 4} + J {0, 2, 4} - 2 * i))
    (he' : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (J {2, 3, 4} + J {0, 2, 4} - 2 * i))
    (hn : 1 ≤ J {0, 3, 4} + J {0, 2, 3}) (hm : 1 ≤ J {2, 3, 4} + J {0, 2, 4})
    (hi : 2 * i ≤ J {2, 3, 4} + J {0, 2, 4}) :
    schurCoef (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) (J {0, 3, 4}) (J {0, 2, 3})
        (midX1Q a ((a : k)⁻¹) J I : Module.End k (ModelSpace k)) i =
      closedVal (net15j a⁻¹ J (Function.update I 1 (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) :
          Module.End k (ModelSpace k)) /
        chebD (loopVal (a ^ 2)) (J {2, 3, 4} + J {0, 2, 4} - 2 * i) := by
  rw [schurCoef_midX1Q a (isTL_eA_inv a) J I hT he he' hn hm hi,
    closedVal_net15jQ_sq_inv a J _ (net15jAdmissible_update1 hT he he')]

end Lightlike.TV
