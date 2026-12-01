import Lightlike.TuraevViro.Star33Isotopy
import Lightlike.TuraevViro.CraneYetterNet15jMove
import Lightlike.TemperleyLieb.WordMembership

/-!
# The 15j network opened at the arc of `024` is a Temperley–Lieb element

The operator `net15jArc` on the band of the face `024` (the 15j network opened at the arc of that face) is a word of
the model from `f024` strands to `f024` strands (`isTLWord_net15jArc`), so it lies in the Temperley–Lieb subalgebra on
those strands (`net15jArc_mem`). Hence the rotation of the 15j network over the point at infinity keeps the closed
value with no hypothesis on the operator (`closedVal_net15j_eq_rot_of_triads`), for colourings whose ten vertices are
admissible.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- A word with its strand counts rewritten. -/
lemma _root_.Lightlike.TemperleyLieb.IsTLWord.cast_counts {q : kˣ} {n m n' m' : ℕ} {X : Module.End k (ModelSpace k)} (h : IsTLWord q n m X)
    (hn : n = n') (hm : m = m') : IsTLWord q n' m' X := by
  subst hn hm; exact h

section arc

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The part of the opened network below the arc is a word from `f024` strands to the six face bands above it. -/
theorem isTLWord_net15jLower
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1)) :
    IsTLWord (a ^ 2) (J {0, 2, 4})
      (J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3})
      (net15jLower a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨_, _, _, _⟩ := h3b; obtain ⟨_, _, _, _⟩ := h0b; obtain ⟨_, _, _, _⟩ := h1b
  obtain ⟨_, _, _, _⟩ := h3t; obtain ⟨_, _, _, _⟩ := h0t; obtain ⟨_, _, _, _⟩ := h1t
  set q := a ^ 2
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set c := J {0, 1, 4}; set E := J {1, 2, 3}
  set F := J {1, 3, 4}; set D := J {0, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I0 := I 0; set I1 := I 1; set I3 := I 3
  unfold net15jLower
  simp only []
  -- the cups
  have k1 : IsTLWord q h (h + 2 * i) (nestCup q 0 i) := isTLWord_nestCup q (by omega) i
  have k2 : IsTLWord q (h + 2 * i) (h + 2 * i + 2 * j) (nestCup q (2 * i) j) := isTLWord_nestCup q (by omega) j
  have k3 : IsTLWord q (h + 2 * i + 2 * j) (h + 2 * i + 2 * j + 2 * c) (nestCup q i c) :=
    isTLWord_nestCup q (by omega) c
  -- the bottom vertices
  have w3 : IsTLWord q (h + 2 * i + 2 * j + 2 * c) (I3 + c + i + 2 * j + h)
      (sh 0 (Wop q i c ((i + c - I3) / 2))) :=
    (isTLWord_sh_Wop q (p := 0) (x := i) (y := c) (f := (i + c - I3) / 2) (m := I3 + c + i + 2 * j + h) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have w0 : IsTLWord q (I3 + c + i + 2 * j + h) (I3 + c + I0 + j + h)
      (sh (I3 + c) (Wop q i j ((i + j - I0) / 2))) :=
    (isTLWord_sh_Wop q (p := I3 + c) (x := i) (y := j) (f := (i + j - I0) / 2) (m := I3 + c + I0 + j + h) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have w1 : IsTLWord q (I3 + c + I0 + j + h) (I3 + c + I0 + I1)
      (sh (I3 + c + I0) (Wop q j h ((j + h - I1) / 2))) :=
    (isTLWord_sh_Wop q (p := I3 + c + I0) (x := j) (y := h) (f := (j + h - I1) / 2) (m := I3 + c + I0 + I1) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  -- the top vertices
  have v3 : IsTLWord q (I3 + c + I0 + I1) (h + A + c + I0 + I1) (sh 0 (Vop q h A ((h + A - I3) / 2))) :=
    (isTLWord_sh_Vop q (p := 0) (x := h) (y := A) (f := (h + A - I3) / 2) (m := I3 + c + I0 + I1) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have v0 : IsTLWord q (h + A + c + I0 + I1) (h + A + c + E + F + I1)
      (sh (h + A + c) (Vop q E F ((E + F - I0) / 2))) :=
    (isTLWord_sh_Vop q (p := h + A + c) (x := E) (y := F) (f := (E + F - I0) / 2) (m := h + A + c + I0 + I1) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have v1 : IsTLWord q (h + A + c + E + F + I1) (h + A + c + E + F + D + G)
      (sh (h + A + c + E + F) (Vop q D G ((D + G - I1) / 2))) :=
    (isTLWord_sh_Vop q (p := h + A + c + E + F) (x := D) (y := G) (f := (D + G - I1) / 2) (m := h + A + c + E + F + I1) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  exact (((((((((v1.mul v0).mul v3).mul w1).mul w0).mul w3).mul k3).mul k2).mul k1)).cast_counts rfl (by omega)

/-- The part of the opened network above the arc is a word from the six face bands to no strands. -/
theorem isTLWord_net15jUpper
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    IsTLWord (a ^ 2) (J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3}) 0
      (net15jUpper a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨_, _, _, _⟩ := h2b; obtain ⟨_, _, _, _⟩ := h2t; obtain ⟨_, _, _, _⟩ := h4b; obtain ⟨_, _, _, _⟩ := h4t
  set q := a ^ 2
  set A := J {0, 1, 2}; set c := J {0, 1, 4}; set E := J {1, 2, 3}; set F := J {1, 3, 4}; set D := J {0, 3, 4}
  set G := J {0, 2, 3}; set B := J {0, 1, 3}
  set I2 := I 2; set I4 := I 4
  set K := A + c + E + F + D + G with hK
  unfold net15jUpper bandCross
  simp only []
  have x1 : IsTLWord q K K (bundleX (a : k) (eA a) (A + c) E F) := isTLWord_bundleX a (by omega)
  have x2 : IsTLWord q K K (bundleX (a : k) (eA a) (A + c + F) E D) := isTLWord_bundleX a (by omega)
  have u : IsTLWord q K (K + 2 * B) (nestCup q (A + c + F + D) B) := isTLWord_nestCup q (by omega) B
  have w2 : IsTLWord q (K + 2 * B) (A + I2 + D + 2 * B + E + G) (sh A (Wop q c F ((c + F - I2) / 2))) :=
    (isTLWord_sh_Wop q (p := A) (x := c) (y := F) (f := (c + F - I2) / 2) (m := A + I2 + D + 2 * B + E + G)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have w4 : IsTLWord q (A + I2 + D + 2 * B + E + G) (A + I2 + D + B + I4 + G)
      (sh (A + I2 + D + B) (Wop q B E ((B + E - I4) / 2))) :=
    (isTLWord_sh_Wop q (p := A + I2 + D + B) (x := B) (y := E) (f := (B + E - I4) / 2)
      (m := A + I2 + D + B + I4 + G) (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have v2 : IsTLWord q (A + I2 + D + B + I4 + G) (A + 2 * B + 2 * D + I4 + G)
      (sh A (Vop q B D ((B + D - I2) / 2))) :=
    (isTLWord_sh_Vop q (p := A) (x := B) (y := D) (f := (B + D - I2) / 2) (m := A + I2 + D + B + I4 + G)
      (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have v4 : IsTLWord q (A + 2 * B + 2 * D + I4 + G) (2 * A + 2 * B + 2 * D + 2 * G)
      (sh (A + 2 * B + 2 * D) (Vop q A G ((A + G - I4) / 2))) :=
    (isTLWord_sh_Vop q (p := A + 2 * B + 2 * D) (x := A) (y := G) (f := (A + G - I4) / 2)
      (m := A + 2 * B + 2 * D + I4 + G) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have c1 : IsTLWord q (2 * A + 2 * B + 2 * D + 2 * G) (2 * A + 2 * B + 2 * G) (nestCap q (A + B) D) :=
    (isTLWord_nestCap q (m := 2 * A + 2 * B + 2 * G) (by omega) D).cast_counts (by omega) rfl
  have c2 : IsTLWord q (2 * A + 2 * B + 2 * G) (2 * A + 2 * G) (nestCap q A B) :=
    (isTLWord_nestCap q (m := 2 * A + 2 * G) (by omega) B).cast_counts (by omega) rfl
  have c3 : IsTLWord q (2 * A + 2 * G) (2 * A) (nestCap q (2 * A) G) :=
    isTLWord_nestCap q (m := 2 * A) (by omega) G
  have c4 : IsTLWord q (2 * A) 0 (nestCap q 0 A) :=
    (isTLWord_nestCap q (m := 0) (by omega) A).cast_counts (by omega) rfl
  exact ((((((((((c4.mul c3).mul c2).mul c1).mul v4).mul v2).mul w4).mul w2).mul u).mul x2).mul x1)

/-- **The 15j network opened at the arc of `024` is a word** from the `f024` strands of that band to themselves. -/
theorem isTLWord_net15jArc
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    IsTLWord (a ^ 2) (J {0, 2, 4}) (J {0, 2, 4}) (net15jArc a J I : Module.End k (ModelSpace k)) := by
  have hU := (isTLWord_net15jUpper (k := k) a J I h2b h2t h4b h4t).sh (J {0, 2, 4})
  have hL := isTLWord_net15jLower (k := k) a J I h3b h0b h1b h3t h0t h1t
  unfold net15jArc
  exact (hU.mul (hL.cast_counts rfl (by omega))).cast_counts rfl (by omega)

/-- **The 15j network opened at the arc of `024` is a Temperley–Lieb element of `f024` strands.** -/
theorem net15jArc_mem
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    net15jArc a J I ∈ CSub (k := k) (a ^ 2) (J {0, 2, 4} - 1) :=
  (isTLWord_net15jArc a J I h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t).mem_CSub

/-- **The rotation of the 15j network over the point at infinity keeps the closed value**, for admissible
colourings of its ten vertices. -/
theorem closedVal_net15j_eq_rot_of_triads
    (hd : ∀ j, j < J {0, 2, 4} → chebD (loopVal (a ^ 2)) j ≠ 0)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    closedVal (net15j a J I : Module.End k (ModelSpace k)) = closedVal (net15jRot a J I) :=
  closedVal_net15j_eq_rot a J I hd (net15jArc_mem a J I h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t)

end arc

end Lightlike.TV
