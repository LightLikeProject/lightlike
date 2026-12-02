import Lightlike.TuraevViro.BandRotation
import Lightlike.TuraevViro.CraneYetterNet15jLevel
import Lightlike.TuraevViro.CraneYetterArcWord

/-!
# The 15j network as a Markov trace on two bands of one level

The network `net15j₅` is cut at the slice `(012, I 2, 013, I 4, I 1)` above the bottom vertices of `4̂` and `2̂`:
`net15j₅ = net15j₅Top · net15j₅Bot` (`net15j₅_eq_top_mul_bot`), with the state `net15j₅Bot` and the costate
`net15j₅Top` words of the model (`isTLWord_net15j₅Bot`, `isTLWord_net15j₅Top`). The bands `012` and `I 1` of that
slice are the two edges of one level of the Möbius ladder of the 15j graph. The band `012` is taken over the point at
infinity to the right end (`closedVal_rot_band_of_state`), so that the two bands are adjacent at the right end of the
slice. Then a right closure (two snakes, `right_closure`) writes the closed value as the Markov trace of an operator
on those two bands.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-! ### Generic statements -/

/-- A word carries an operator translated beyond its strands. -/
theorem _root_.Lightlike.TemperleyLieb.IsTLWord.comm_sh {q : kˣ} {n m : ℕ} {X : Module.End k (ModelSpace k)}
    (hX : IsTLWord q n m X) (Y : Module.End k (ModelSpace k)) : X * sh n Y = sh m Y * X := by
  induction hX with
  | one => rw [one_mul, mul_one]
  | @csub m X Z _ hZ ih => rw [mul_assoc, ih, ← mul_assoc, CSub_comm_sh_pred q hZ, mul_assoc]
  | @cup m X j _ hj ih => rw [mul_assoc, ih, ← mul_assoc, cupOp_comm_sh q hj, mul_assoc]
  | @cap m X j _ hj ih => rw [mul_assoc, ih, ← mul_assoc, capOp_comm_sh q hj, mul_assoc]

/-- **The right closure of a cut band**: for a state `B` on `s + n` strands and a costate `T` on them, the Markov
closure of `T · N(s, n) · N*(s, n) · B` (the last `n` strands cut and closed on the right) is `T · B`. -/
theorem right_closure (q : kˣ) {s n : ℕ} {B T : Module.End k (ModelSpace k)} (hB : IsCreation (s + n) B)
    (hT : ∀ Y : Module.End k (ModelSpace k), T * sh (s + n) Y = Y * T) :
    nestCap q 0 n * (T * nestCup q s n * nestCap q s n * B) * nestCup q 0 n = T * B := by
  have h1 : B * nestCup q 0 n = nestCup q (s + n) n * B := by
    rw [hB, sh_nestCup, zero_add]
  have h2 : nestCap q 0 n * T = T * nestCap q (s + n) n := by
    rw [← hT, sh_nestCap, zero_add]
  have s1 : nestCap q s n * nestCup q (s + n) n = (1 : Module.End k (ModelSpace k)) :=
    nestCap_mul_nestCup_shift q s n
  have s2 : nestCap q (s + n) n * nestCup q s n = (1 : Module.End k (ModelSpace k)) :=
    nestCap_shift_mul_nestCup q s n
  calc nestCap q 0 n * (T * nestCup q s n * nestCap q s n * B) * nestCup q 0 n
      = (nestCap q 0 n * T) * nestCup q s n * nestCap q s n * (B * nestCup q 0 n) := by simp only [mul_assoc]
    _ = T * (nestCap q (s + n) n * nestCup q s n) * (nestCap q s n * nestCup q (s + n) n) * B := by
        rw [h1, h2]; simp only [mul_assoc]
    _ = T * B := by rw [s1, s2, mul_one, mul_one]

/-- **The first band of a closed word taken to the right end**, the state absorbing the projector on that band. -/
theorem closedVal_rot_band_of_state (q : kˣ) {A s : ℕ} (hd : ∀ j, j < A → chebD (loopVal q) j ≠ 0)
    {B T : Module.End k (ModelSpace k)} (hB : IsTLWord q 0 (A + s) B) (hT : IsTLWord q (A + s) 0 T)
    (hBp : jwAt q 0 A * B = B) :
    closedVal (nestCap q 0 A * sh A T * nestCup q 0 A * rot q A B) = closedVal (T * B) := by
  have hO : bandOpen q A T B ∈ CSub q (A - 1) := (isTLWord_bandOpen hB hT).mem_CSub
  have hmem : (jwAt q 0 A : Module.End k (ModelSpace k)) ∈ CSub q (A - 1) := by
    simpa using jwAt_mem (k := k) q 0 A
  have hr : bandOpen q A T B * jwAt q 0 A = bandOpen q A T B := by
    have hc : sh A B * jwAt q 0 A = jwAt q 0 A * sh A B := (CSub_comm_sh_pred q hmem B).symm
    have hs := nestCap_mul_jwAt_slide (k := k) q 0 A 0 A (by omega) hd
    rw [show 0 + A + 0 = A by ring, show 0 + A - 0 - A = 0 by omega] at hs
    have hBA : jwAt q A A * sh A B = sh A B := by
      rw [show (jwAt q A A : Module.End k (ModelSpace k)) = sh A (jwAt q 0 A) by rw [sh_jwAt, zero_add], ← sh_mul,
        hBp]
    unfold bandOpen
    rw [mul_assoc, hc, ← mul_assoc, mul_assoc _ (nestCap q 0 A), ← hs]
    simp only [mul_assoc]
    rw [hBA]
  have hp : jwAt q 0 A * bandOpen q A T B = bandOpen q A T B := by
    obtain ⟨ε, h1, h2⟩ := proj_absorb q hd hO
    rw [h2, ← h1, hr]
  have key := Lightlike.TV.closedVal_left_eq_mtr (k := k) q hd hO hp
  rw [left_closure_bandOpen] at key
  rw [key, mtr, rot, bandOpen]
  simp only [mul_assoc]

/-! ### The cut of `net15j₅` at the slice `(012, I 2, 013, I 4, I 1)` -/

section cut

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The part of `net15j₅` above the slice: the caps of `012`, `034`, `013`, `023`, the top vertices of `2̂`, `1̂`,
`4̂` and the crossing of `I 1` over `012`. -/
noncomputable def net15j₅Top : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f023 := j 0 2 3; let f034 := j 0 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  nestCap q 0 f012 * nestCap q f012 f034 * nestCap q (f012 + f034) f013 *
  sh f012 (Vop q f034 f013 (arms f013 f034 (I 2))) *
  nestCap q (f012 + I 2 + f013) f023 *
  sh (f012 + I 2 + f013 + f023) (Vop q f023 f034 (arms f034 f023 (I 1))) *
  bandCross a (f012 + I 2 + f013 + f023) f012 (I 1) *
  sh (f012 + I 2 + f013) (Vop q f023 f012 (arms f012 f023 (I 4)))

/-- The part of `net15j₅` below the slice: the cups, the bottom vertices and the top vertices of `3̂` and `0̂`. -/
noncomputable def net15j₅Bot : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f024 := j 0 2 4
  let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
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

/-- **The cut at the slice**: `net15j₅` is the costate `net15j₅Top` above the slice times the state `net15j₅Bot` below
it. -/
theorem net15j₅_eq_top_mul_bot :
    (net15j₅ a J I : Module.End k (ModelSpace k)) = net15j₅Top a J I * net15j₅Bot a J I := by
  simp only [net15j₅, net15j₅Top, net15j₅Bot, mul_assoc]

/-- The upper part of the state: the bottom vertices of `4̂`, `2̂`, the cup of `013`, the cap of `024` and the top
vertices of `0̂`, `3̂`. -/
noncomputable def net15j₅BotU : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f024 := j 0 2 4
  let f123 := j 1 2 3; let f134 := j 1 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  sh (f012 + I 2 + f013) (Wop q f013 f123 (arms f013 f123 (I 4))) *
  sh f012 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (f012 + f014 + f134) f013 *
  nestCap q 0 f024 *
  sh (2 * f024 + f012 + f014) (Vop q f134 f123 (arms f123 f134 (I 0))) *
  sh f024 (Vop q f024 f012 (arms f024 f012 (I 3)))

/-- The lower part of the state: the cups and the bottom vertices of `0̂`, `3̂`. -/
noncomputable def net15j₅BotL : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f014 := j 0 1 4; let f024 := j 0 2 4; let f124 := j 1 2 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  sh (f024 + I 3 + f014) (Wop q f124 f234 (arms f124 f234 (I 0))) *
  sh f024 (Wop q f124 f014 (arms f124 f014 (I 3))) *
  nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024

theorem net15j₅Bot_eq :
    (net15j₅Bot a J I : Module.End k (ModelSpace k)) = net15j₅BotU a J I *
      sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0)
        (Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2)) * net15j₅BotL a J I := by
  simp only [net15j₅Bot, net15j₅BotU, net15j₅BotL, mul_assoc]

theorem isTLWord_net15j₅BotU
    (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3)) (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) :
    IsTLWord (a ^ 2) (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) (J {0, 1, 2} + I 2 + J {0, 1, 3} + I 4)
      (net15j₅BotU a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨_, _, _, _⟩ := h3t; obtain ⟨_, _, _, _⟩ := h0t; obtain ⟨_, _, _, _⟩ := h2b; obtain ⟨_, _, _, _⟩ := h4b
  set q := a ^ 2
  set A := J {0, 1, 2}; set B := J {0, 1, 3}; set C := J {0, 1, 4}; set E := J {1, 2, 3}
  set F := J {1, 3, 4}; set h := J {0, 2, 4}
  set I0 := I 0; set I2 := I 2; set I3 := I 3; set I4 := I 4
  unfold net15j₅BotU
  simp only []
  have v3 : IsTLWord q (h + I3 + C + I0) (2 * h + A + C + I0) (sh h (Vop q h A ((h + A - I3) / 2))) :=
    (isTLWord_sh_Vop q (p := h) (x := h) (y := A) (f := (h + A - I3) / 2) (m := h + I3 + C + I0)
      (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have v0 : IsTLWord q (2 * h + A + C + I0) (2 * h + A + C + F + E)
      (sh (2 * h + A + C) (Vop q F E ((E + F - I0) / 2))) :=
    (isTLWord_sh_Vop q (p := 2 * h + A + C) (x := F) (y := E) (f := (E + F - I0) / 2)
      (m := 2 * h + A + C + I0) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have c24 : IsTLWord q (2 * h + A + C + F + E) (A + C + F + E) (nestCap q 0 h) :=
    (isTLWord_nestCap q (m := A + C + F + E) (by omega) h).cast_counts (by omega) rfl
  have u13 : IsTLWord q (A + C + F + E) (A + C + F + E + 2 * B) (nestCup q (A + C + F) B) :=
    isTLWord_nestCup q (by omega) B
  have w2 : IsTLWord q (A + C + F + E + 2 * B) (A + I2 + 2 * B + E) (sh A (Wop q C F ((C + F - I2) / 2))) :=
    (isTLWord_sh_Wop q (p := A) (x := C) (y := F) (f := (C + F - I2) / 2) (m := A + I2 + 2 * B + E)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have w4 : IsTLWord q (A + I2 + 2 * B + E) (A + I2 + B + I4) (sh (A + I2 + B) (Wop q B E ((B + E - I4) / 2))) :=
    (isTLWord_sh_Wop q (p := A + I2 + B) (x := B) (y := E) (f := (B + E - I4) / 2) (m := A + I2 + B + I4)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  exact (((((w4.mul w2).mul u13).mul c24).mul v0).mul v3)

theorem isTLWord_net15j₅BotL
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0)) :
    IsTLWord (a ^ 2) 0 (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + J {2, 3, 4} + J {0, 2, 4})
      (net15j₅BotL a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨_, _, _, _⟩ := h3b; obtain ⟨_, _, _, _⟩ := h0b
  set q := a ^ 2
  set C := J {0, 1, 4}; set h := J {0, 2, 4}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I0 := I 0; set I3 := I 3
  unfold net15j₅BotL
  simp only []
  have k0 : IsTLWord q 0 (2 * h) (nestCup q 0 h) := (isTLWord_nestCup q (m := 0) (by omega) h).cast_counts rfl (by omega)
  have k1 : IsTLWord q (2 * h) (2 * h + 2 * i) (nestCup q h i) := isTLWord_nestCup q (by omega) i
  have k2 : IsTLWord q (2 * h + 2 * i) (2 * h + 2 * i + 2 * j) (nestCup q (h + 2 * i) j) :=
    isTLWord_nestCup q (by omega) j
  have k3 : IsTLWord q (2 * h + 2 * i + 2 * j) (2 * h + 2 * i + 2 * j + 2 * C) (nestCup q (h + i) C) :=
    isTLWord_nestCup q (by omega) C
  have w3 : IsTLWord q (2 * h + 2 * i + 2 * j + 2 * C) (h + I3 + C + i + 2 * j + h)
      (sh h (Wop q i C ((i + C - I3) / 2))) :=
    (isTLWord_sh_Wop q (p := h) (x := i) (y := C) (f := (i + C - I3) / 2) (m := h + I3 + C + i + 2 * j + h)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have w0 : IsTLWord q (h + I3 + C + i + 2 * j + h) (h + I3 + C + I0 + j + h)
      (sh (h + I3 + C) (Wop q i j ((i + j - I0) / 2))) :=
    (isTLWord_sh_Wop q (p := h + I3 + C) (x := i) (y := j) (f := (i + j - I0) / 2) (m := h + I3 + C + I0 + j + h)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  exact (((((w0.mul w3).mul k3).mul k2).mul k1).mul k0)

/-- The state below the slice is a word. -/
theorem isTLWord_net15j₅Bot
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) :
    IsTLWord (a ^ 2) 0 (J {0, 1, 2} + I 2 + J {0, 1, 3} + I 4 + I 1)
      (net15j₅Bot a J I : Module.End k (ModelSpace k)) := by
  have hU := (isTLWord_net15j₅BotU (k := k) a J I h3t h0t h2b h4b).add_right (I 1)
  have hL := isTLWord_net15j₅BotL (k := k) a J I h3b h0b
  obtain ⟨_, _, _, _⟩ := h1b
  have hW := isTLWord_sh_Wop (k := k) (a ^ 2) (p := J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) (x := J {2, 3, 4})
    (y := J {0, 2, 4}) (f := (J {2, 3, 4} + J {0, 2, 4} - I 1) / 2)
    (m := J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + I 1) (by omega) (by omega) (by omega)
  rw [net15j₅Bot_eq]
  exact (hU.mul hW).mul (hL.cast_counts rfl (by omega))

/-- The costate above the slice is a word. -/
theorem isTLWord_net15j₅Top
    (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    IsTLWord (a ^ 2) (J {0, 1, 2} + I 2 + J {0, 1, 3} + I 4 + I 1) 0
      (net15j₅Top a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨_, _, _, _⟩ := h1t; obtain ⟨_, _, _, _⟩ := h2t; obtain ⟨_, _, _, _⟩ := h4t
  set q := a ^ 2
  set A := J {0, 1, 2}; set B := J {0, 1, 3}; set D := J {0, 3, 4}; set G := J {0, 2, 3}
  set I1 := I 1; set I2 := I 2; set I4 := I 4
  unfold net15j₅Top bandCross
  simp only []
  have v4 : IsTLWord q (A + I2 + B + I4 + I1) (A + I2 + B + G + A + I1)
      (sh (A + I2 + B) (Vop q G A ((A + G - I4) / 2))) :=
    (isTLWord_sh_Vop q (p := A + I2 + B) (x := G) (y := A) (f := (A + G - I4) / 2) (m := A + I2 + B + I4 + I1)
      (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have x1 : IsTLWord q (A + I2 + B + G + A + I1) (A + I2 + B + G + A + I1)
      (bundleX (a : k) (eA a) (A + I2 + B + G) A I1) := isTLWord_bundleX a (by omega)
  have v1 : IsTLWord q (A + I2 + B + G + A + I1) (A + I2 + B + G + G + D + A)
      (sh (A + I2 + B + G) (Vop q G D ((D + G - I1) / 2))) :=
    (isTLWord_sh_Vop q (p := A + I2 + B + G) (x := G) (y := D) (f := (D + G - I1) / 2)
      (m := A + I2 + B + G + A + I1) (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have c23 : IsTLWord q (A + I2 + B + G + G + D + A) (A + I2 + B + D + A) (nestCap q (A + I2 + B) G) :=
    (isTLWord_nestCap q (m := A + I2 + B + D + A) (by omega) G).cast_counts (by omega) rfl
  have v2 : IsTLWord q (A + I2 + B + D + A) (A + D + B + B + D + A) (sh A (Vop q D B ((B + D - I2) / 2))) :=
    (isTLWord_sh_Vop q (p := A) (x := D) (y := B) (f := (B + D - I2) / 2) (m := A + I2 + B + D + A)
      (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have c2 : IsTLWord q (A + D + B + B + D + A) (A + D + D + A) (nestCap q (A + D) B) :=
    (isTLWord_nestCap q (m := A + D + D + A) (by omega) B).cast_counts (by omega) rfl
  have c1 : IsTLWord q (A + D + D + A) (A + A) (nestCap q A D) :=
    (isTLWord_nestCap q (m := A + A) (by omega) D).cast_counts (by omega) rfl
  have c0 : IsTLWord q (A + A) 0 (nestCap q 0 A) :=
    (isTLWord_nestCap q (m := 0) (by omega) A).cast_counts (by omega) rfl
  exact (((((((c0.mul c1).mul c2).mul v2).mul c23).mul v1).mul x1).mul v4)

/-! ### The projectors of the bands `012` and `I 1` -/

/-- The projector of the right leg of a vertex is absorbed. -/
theorem _root_.Lightlike.TemperleyLieb.jwAt_mul_Vop_right (q : kˣ) {x y f : ℕ}
    (hd : ∀ j, j < y → chebD (loopVal q) j ≠ 0) :
    jwAt q x y * Vop q x y f = (Vop q x y f : Module.End k (ModelSpace k)) := by
  have hc : (jwAt q x y : Module.End k (ModelSpace k)) * jwAt q 0 x = jwAt q 0 x * jwAt q x y := by
    rw [jwAt_eq_sh q x y]; exact (jwAt_comm_sh q (by omega) _).symm
  have hi : (jwAt q x y : Module.End k (ModelSpace k)) * jwAt q x y = jwAt q x y := by
    rw [jwAt_eq_sh q x y, ← sh_mul, jwAt_idem q le_rfl hd]
  unfold Vop Qab
  simp only [← mul_assoc]
  rw [hc, mul_assoc (jwAt q 0 x), hi]

/-- The projector of the channel of a dual vertex is absorbed. -/
theorem _root_.Lightlike.TemperleyLieb.jwAt_chan_mul_Wop (q : kˣ) {x y f : ℕ}
    (hd : ∀ j, j < x + y - 2 * f → chebD (loopVal q) j ≠ 0) :
    jwAt q 0 (x + y - 2 * f) * Wop q x y f = (Wop q x y f : Module.End k (ModelSpace k)) := by
  unfold Wop
  simp only [← mul_assoc]
  rw [jwAt_idem q le_rfl hd]

/-- The state absorbs the projector of its first band `012` (the projector of the top vertex of `3̂`). -/
theorem jwAt_mul_net15j₅Bot_first (hd : ∀ j, j < J {0, 1, 2} → chebD (loopVal (a ^ 2)) j ≠ 0) :
    jwAt (a ^ 2) 0 (J {0, 1, 2}) * net15j₅Bot a J I = (net15j₅Bot a J I : Module.End k (ModelSpace k)) := by
  set q := a ^ 2
  set A := J {0, 1, 2}; set h := J {0, 2, 4}
  have hc24 : (jwAt q 0 A : Module.End k (ModelSpace k)) * nestCap q 0 h = nestCap q 0 h * jwAt q (2 * h) A := by
    have := nestCap_comm_sh (k := k) q (le_refl 0) (jwAt q 0 A) h
    simp only [sh_jwAt, zero_add] at this
    exact this.symm
  have hv3 : ∀ f, (jwAt q (2 * h) A : Module.End k (ModelSpace k)) * sh h (Vop q h A f) = sh h (Vop q h A f) := by
    intro f
    rw [show (jwAt q (2 * h) A : Module.End k (ModelSpace k)) = sh h (jwAt q h A) by rw [sh_jwAt]; ring_nf, ← sh_mul,
      jwAt_mul_Vop_right q hd]
  have hcup : ∀ l i, A ≤ l → (jwAt q 0 A : Module.End k (ModelSpace k)) * nestCup q l i = nestCup q l i * jwAt q 0 A := by
    intro l i hl
    rw [show (nestCup q l i : Module.End k (ModelSpace k)) = sh l (nestCup q 0 i) by rw [sh_nestCup, zero_add]]
    exact jwAt_comm_sh q (by omega) _
  unfold net15j₅Bot
  simp only []
  simp only [mul_assoc]
  rw [← mul_assoc (jwAt q 0 A), jwAt_comm_sh q (by omega), mul_assoc, ← mul_assoc (jwAt q 0 A),
    jwAt_comm_sh q (by omega), mul_assoc, ← mul_assoc (jwAt q 0 A), hcup _ _ (by omega), mul_assoc,
    ← mul_assoc (jwAt q 0 A), hc24, mul_assoc, ← mul_assoc (jwAt q (2 * h) A), jwAt_comm_sh q (by omega), mul_assoc,
    ← mul_assoc (jwAt q (2 * h) A), hv3]

/-- The state absorbs the projector of its last band `I 1` (the projector of the bottom vertex of `1̂`). -/
theorem jwAt_mul_net15j₅Bot_last
    (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3)) (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (hd : ∀ j, j < I 1 → chebD (loopVal (a ^ 2)) j ≠ 0) :
    jwAt (a ^ 2) (J {0, 1, 2} + I 2 + J {0, 1, 3} + I 4) (I 1) * net15j₅Bot a J I =
      (net15j₅Bot a J I : Module.End k (ModelSpace k)) := by
  have hU := (isTLWord_net15j₅BotU (k := k) a J I h3t h0t h2b h4b).comm_sh (jwAt (a ^ 2) 0 (I 1))
  rw [sh_jwAt, sh_jwAt, zero_add, zero_add] at hU
  obtain ⟨_, _, _, _⟩ := h1b
  have hW : jwAt (a ^ 2) (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) (I 1) *
      sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0)
        (Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2)) =
      (sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0)
        (Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2)) :
        Module.End k (ModelSpace k)) := by
    have e : J {2, 3, 4} + J {0, 2, 4} - 2 * ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2) = I 1 := by omega
    have hw := jwAt_chan_mul_Wop (k := k) (a ^ 2) (x := J {2, 3, 4}) (y := J {0, 2, 4})
      (f := (J {2, 3, 4} + J {0, 2, 4} - I 1) / 2) (by rw [e]; exact hd)
    rw [e] at hw
    rw [jwAt_eq_sh, ← sh_mul, hw]
  rw [net15j₅Bot_eq, ← mul_assoc, ← mul_assoc, ← hU, mul_assoc (net15j₅BotU a J I), hW]

/-! ### The Markov form -/

/-- The costate with its first band taken to the right end. -/
noncomputable def net15j₅TopR : Module.End k (ModelSpace k) :=
  nestCap (a ^ 2) 0 (J {0, 1, 2}) * sh (J {0, 1, 2}) (net15j₅Top a J I) * nestCup (a ^ 2) 0 (J {0, 1, 2})

/-- **The 15j network opened at the level pair `(012, I 1)`**: the operator on the two bands, after the band `012`
was taken to the right end of the slice. -/
noncomputable def net15j₅Open : Module.End k (ModelSpace k) :=
  net15j₅TopR a J I * nestCup (a ^ 2) (I 2 + J {0, 1, 3} + I 4) (J {0, 1, 2} + I 1) *
    nestCap (a ^ 2) (I 2 + J {0, 1, 3} + I 4) (J {0, 1, 2} + I 1) * rot (a ^ 2) (J {0, 1, 2}) (net15j₅Bot a J I)

/-- The rotated state is a word, onto the slice `(I 2, 013, I 4, I 1, 012)`. -/
theorem isTLWord_rot_net15j₅Bot
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) :
    IsTLWord (a ^ 2) 0 (I 2 + J {0, 1, 3} + I 4 + (J {0, 1, 2} + I 1))
      (rot (a ^ 2) (J {0, 1, 2}) (net15j₅Bot a J I) : Module.End k (ModelSpace k)) := by
  have hB := isTLWord_net15j₅Bot (k := k) a J I h3b h0b h1b h3t h0t h2b h4b
  set A := J {0, 1, 2}
  have k1 : IsTLWord (a ^ 2) 0 (A + A) (nestCup (a ^ 2) 0 A) :=
    (isTLWord_nestCup (a ^ 2) (m := 0) le_rfl A).cast_counts rfl (by omega)
  have k2 := ((hB.sh A).add_right A).cast_counts (show 0 + A + A = A + A by omega)
    (show _ = I 2 + J {0, 1, 3} + I 4 + (A + I 1) + 2 * A by omega)
  have k3 := isTLWord_nestCap (k := k) (a ^ 2) (m := I 2 + J {0, 1, 3} + I 4 + (A + I 1)) (l := 0) (by omega) A
  unfold rot
  exact (k3.mul k2).mul k1

/-- The rotated costate is a word, from the slice `(I 2, 013, I 4, I 1, 012)`. -/
theorem isTLWord_net15j₅TopR
    (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    IsTLWord (a ^ 2) (I 2 + J {0, 1, 3} + I 4 + (J {0, 1, 2} + I 1)) 0
      (net15j₅TopR a J I : Module.End k (ModelSpace k)) := by
  have hT := isTLWord_net15j₅Top (k := k) a J I h1t h2t h4t
  set A := J {0, 1, 2}
  have k1 := isTLWord_nestCup (k := k) (a ^ 2) (l := 0) (m := I 2 + J {0, 1, 3} + I 4 + (A + I 1)) (by omega) A
  have k2 := ((hT.sh A).add_right A).cast_counts (show _ = I 2 + J {0, 1, 3} + I 4 + (A + I 1) + 2 * A by omega)
    (show 0 + A + A = 0 + 2 * A by omega)
  have k3 := isTLWord_nestCap (k := k) (a ^ 2) (m := 0) (l := 0) le_rfl A
  unfold net15j₅TopR
  exact (k3.mul k2).mul k1

/-- **The opened network is a Temperley–Lieb element of the two bands.** -/
theorem net15j₅Open_mem
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    net15j₅Open a J I ∈ CSub (k := k) (a ^ 2) (J {0, 1, 2} + I 1 - 1) := by
  set s' := I 2 + J {0, 1, 3} + I 4
  set n := J {0, 1, 2} + I 1
  have hB := ((isTLWord_rot_net15j₅Bot (k := k) a J I h3b h0b h1b h3t h0t h2b h4b).add_right n).cast_counts
    (zero_add n) rfl
  have hT := (isTLWord_net15j₅TopR (k := k) a J I h1t h2t h4t).add_right n
  have hc := isTLWord_nestCap (k := k) (a ^ 2) (l := s') (m := s') le_rfl n
  have hu := isTLWord_nestCup (k := k) (a ^ 2) (l := s') (m := s') le_rfl n
  have hw : IsTLWord (a ^ 2) n n (net15j₅Open a J I : Module.End k (ModelSpace k)) := by
    unfold net15j₅Open
    exact (((hT.cast_counts (by omega) (zero_add n)).mul hu).mul hc).mul (hB.cast_counts rfl (by omega))
  exact hw.mem_CSub

/-- The rotated state absorbs the projector of the band `I 1`. -/
theorem jwAt_mul_rot_net15j₅Bot_I1
    (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3)) (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (hd : ∀ j, j < I 1 → chebD (loopVal (a ^ 2)) j ≠ 0) :
    jwAt (a ^ 2) (I 2 + J {0, 1, 3} + I 4) (I 1) * rot (a ^ 2) (J {0, 1, 2}) (net15j₅Bot a J I) =
      (rot (a ^ 2) (J {0, 1, 2}) (net15j₅Bot a J I) : Module.End k (ModelSpace k)) := by
  have hL := jwAt_mul_net15j₅Bot_last (k := k) a J I h3t h0t h2b h4b h1b hd
  set q := a ^ 2
  set A := J {0, 1, 2}
  set s' := I 2 + J {0, 1, 3} + I 4
  have e1 : (jwAt q s' (I 1) : Module.End k (ModelSpace k)) * nestCap q 0 A =
      nestCap q 0 A * jwAt q (s' + 2 * A) (I 1) := by
    have := nestCap_comm_sh (k := k) q (s := s') (Nat.zero_le _) (jwAt q 0 (I 1)) A
    simp only [sh_jwAt, zero_add] at this
    exact this.symm
  have e2 : (jwAt q (s' + 2 * A) (I 1) : Module.End k (ModelSpace k)) * sh A (net15j₅Bot a J I) =
      sh A (net15j₅Bot a J I) := by
    rw [show (jwAt q (s' + 2 * A) (I 1) : Module.End k (ModelSpace k)) =
        sh A (jwAt q (J {0, 1, 2} + I 2 + J {0, 1, 3} + I 4) (I 1)) by rw [sh_jwAt]; congr 1; omega, ← sh_mul, hL]
  unfold rot
  rw [← mul_assoc, ← mul_assoc, e1, mul_assoc (nestCap q 0 A), e2]

/-- The rotated state absorbs the projector of the band `012` at the right end. -/
theorem jwAt_mul_rot_net15j₅Bot_012
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (hd : ∀ j, j < J {0, 1, 2} → chebD (loopVal (a ^ 2)) j ≠ 0) :
    jwAt (a ^ 2) (I 2 + J {0, 1, 3} + I 4 + I 1) (J {0, 1, 2}) * rot (a ^ 2) (J {0, 1, 2}) (net15j₅Bot a J I) =
      (rot (a ^ 2) (J {0, 1, 2}) (net15j₅Bot a J I) : Module.End k (ModelSpace k)) := by
  have hBc := (isTLWord_net15j₅Bot (k := k) a J I h3b h0b h1b h3t h0t h2b h4b).isCreation
  have hF := jwAt_mul_net15j₅Bot_first (k := k) a J I hd
  set q := a ^ 2
  set A := J {0, 1, 2}
  set t := I 2 + J {0, 1, 3} + I 4 + I 1
  set Bt := (net15j₅Bot a J I : Module.End k (ModelSpace k))
  have hmem : (jwAt q 0 A : Module.End k (ModelSpace k)) ∈ CSub q (A - 1) := by simpa using jwAt_mem (k := k) q 0 A
  have e1 : (jwAt q t A : Module.End k (ModelSpace k)) * nestCap q 0 A = nestCap q 0 A * jwAt q (t + 2 * A) A := by
    have := nestCap_comm_sh (k := k) q (s := t) (Nat.zero_le _) (jwAt q 0 A) A
    simp only [sh_jwAt, zero_add] at this
    exact this.symm
  have e2 : (jwAt q (t + 2 * A) A : Module.End k (ModelSpace k)) * sh A Bt = sh A Bt * jwAt q A A := by
    have := congrArg (sh A) (hBc (jwAt q 0 A))
    rw [sh_mul, sh_mul, sh_sh, sh_jwAt, sh_jwAt, zero_add, zero_add] at this
    rw [show t + 2 * A = A + (A + I 2 + J {0, 1, 3} + I 4 + I 1) by omega]
    exact this.symm
  have e3 : (jwAt q A A : Module.End k (ModelSpace k)) * nestCup q 0 A = jwAt q 0 A * nestCup q 0 A := by
    have := jwAt_mul_nestCup_slide (k := k) q (l := 0) (i := A) (m := A) le_rfl hd
    rwa [zero_add, Nat.sub_self] at this
  have e4 : sh A Bt * jwAt q 0 A = jwAt q 0 A * sh A Bt := (CSub_comm_sh_pred q hmem Bt).symm
  have e5 : nestCap q 0 A * jwAt q 0 A = (nestCap q 0 A * jwAt q A A : Module.End k (ModelSpace k)) := by
    have := nestCap_mul_jwAt_slide (k := k) q 0 A 0 A (by omega) hd
    rw [show 0 + A + 0 = A by ring, show 0 + A - 0 - A = 0 by omega] at this
    exact this.symm
  have e6 : (jwAt q A A : Module.End k (ModelSpace k)) * sh A Bt = sh A Bt := by
    rw [show (jwAt q A A : Module.End k (ModelSpace k)) = sh A (jwAt q 0 A) by rw [sh_jwAt, zero_add], ← sh_mul, hF]
  unfold rot
  calc jwAt q t A * (nestCap q 0 A * sh A Bt * nestCup q 0 A)
      = nestCap q 0 A * (jwAt q (t + 2 * A) A * sh A Bt) * nestCup q 0 A := by
        rw [← mul_assoc, ← mul_assoc, e1]; simp only [mul_assoc]
    _ = nestCap q 0 A * sh A Bt * (jwAt q A A * nestCup q 0 A) := by rw [e2]; simp only [mul_assoc]
    _ = nestCap q 0 A * (sh A Bt * jwAt q 0 A) * nestCup q 0 A := by rw [e3]; simp only [mul_assoc]
    _ = nestCap q 0 A * jwAt q 0 A * sh A Bt * nestCup q 0 A := by rw [e4]; simp only [mul_assoc]
    _ = nestCap q 0 A * (jwAt q A A * sh A Bt) * nestCup q 0 A := by rw [e5]; simp only [mul_assoc]
    _ = nestCap q 0 A * sh A Bt * nestCup q 0 A := by rw [e6]

/-- The opened network absorbs the projectors `Q(012, I 1)` of its two input bands. -/
theorem net15j₅Open_mul_Qab
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4))
    (hdA : ∀ j, j < J {0, 1, 2} → chebD (loopVal (a ^ 2)) j ≠ 0) (hdI : ∀ j, j < I 1 → chebD (loopVal (a ^ 2)) j ≠ 0) :
    net15j₅Open a J I * Qab (a ^ 2) (J {0, 1, 2}) (I 1) = (net15j₅Open a J I : Module.End k (ModelSpace k)) := by
  have hBc := (isTLWord_rot_net15j₅Bot (k := k) a J I h3b h0b h1b h3t h0t h2b h4b).isCreation
  have a1 := jwAt_mul_rot_net15j₅Bot_I1 (k := k) a J I h3t h0t h2b h4b h1b hdI
  have a2 := jwAt_mul_rot_net15j₅Bot_012 (k := k) a J I h3b h0b h1b h3t h0t h2b h4b hdA
  set q := a ^ 2
  set A := J {0, 1, 2}
  set y := I 1
  set s' := I 2 + J {0, 1, 3} + I 4
  set BR := (rot q A (net15j₅Bot a J I) : Module.End k (ModelSpace k))
  have hsQ : sh (s' + (A + y)) (Qab q A y) =
      (jwAt q (s' + (A + y) + 0) A * jwAt q (s' + (A + y) + A) y : Module.End k (ModelSpace k)) := by
    unfold Qab; rw [sh_mul, sh_jwAt, sh_jwAt]; congr 2 <;> ring
  have sl1 := nestCap_mul_jwAt_slide (k := k) q s' (A + y) 0 A (by omega) hdA
  have sl2 := nestCap_mul_jwAt_slide (k := k) q s' (A + y) A y (by omega) hdI
  rw [show s' + (A + y) - 0 - A = s' + y by omega] at sl1
  rw [show s' + (A + y) - A - y = s' by omega] at sl2
  have hc : (jwAt q (s' + y) A : Module.End k (ModelSpace k)) * jwAt q (s' + (A + y) + A) y =
      jwAt q (s' + (A + y) + A) y * jwAt q (s' + y) A := by
    rw [jwAt_eq_sh q (s' + (A + y) + A) y]; exact jwAt_comm_sh q (by omega) _
  have key : nestCap q s' (A + y) * (BR * Qab q A y) = nestCap q s' (A + y) * BR := by
    rw [hBc, hsQ]
    calc nestCap q s' (A + y) * (jwAt q (s' + (A + y) + 0) A * jwAt q (s' + (A + y) + A) y * BR)
        = nestCap q s' (A + y) * jwAt q (s' + (A + y) + 0) A * jwAt q (s' + (A + y) + A) y * BR := by
          simp only [mul_assoc]
      _ = nestCap q s' (A + y) * jwAt q (s' + (A + y) + A) y * jwAt q (s' + y) A * BR := by
          rw [sl1, mul_assoc (nestCap q s' (A + y)), hc]; simp only [mul_assoc]
      _ = nestCap q s' (A + y) * (jwAt q s' y * (jwAt q (s' + y) A * BR)) := by rw [sl2]; simp only [mul_assoc]
      _ = nestCap q s' (A + y) * BR := by rw [a2, a1]
  unfold net15j₅Open
  simp only [mul_assoc]
  rw [key]

/-- **The 15j network as a Markov trace on two bands of one level**: with the band `012` taken to the right end of
the slice `(012, I 2, 013, I 4, I 1)`, the closed value of `net15j₅` is the rainbow closure of the opened network
`net15j₅Open` against the projectors `Q(012, I 1)`, in the form of the gluing at the root of unity
(`closedVal_Qab_root`); `net15j₅Open` is a Temperley–Lieb element of the two bands (`net15j₅Open_mem`). -/
theorem closedVal_net15j₅_eq_markov
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    (hdA : ∀ j, j < J {0, 1, 2} → chebD (loopVal (a ^ 2)) j ≠ 0) (hdI : ∀ j, j < I 1 → chebD (loopVal (a ^ 2)) j ≠ 0) :
    closedVal (net15j₅ a J I : Module.End k (ModelSpace k)) =
      closedVal (nestCap (a ^ 2) 0 (J {0, 1, 2} + I 1) * net15j₅Open a J I * Qab (a ^ 2) (J {0, 1, 2}) (I 1) *
        nestCup (a ^ 2) 0 (J {0, 1, 2} + I 1)) := by
  have hB := isTLWord_net15j₅Bot (k := k) a J I h3b h0b h1b h3t h0t h2b h4b
  have hT := isTLWord_net15j₅Top (k := k) a J I h1t h2t h4t
  have hF := jwAt_mul_net15j₅Bot_first (k := k) a J I hdA
  have hBR := (isTLWord_rot_net15j₅Bot (k := k) a J I h3b h0b h1b h3t h0t h2b h4b).isCreation
  have hTR := (isTLWord_net15j₅TopR (k := k) a J I h1t h2t h4t).comm_sh
  have hQ := net15j₅Open_mul_Qab (k := k) a J I h3b h0b h1b h3t h0t h2b h4b hdA hdI
  have hrot := closedVal_rot_band_of_state (k := k) (a ^ 2) (A := J {0, 1, 2}) (s := I 2 + J {0, 1, 3} + I 4 + I 1)
    hdA (hB.cast_counts rfl (by omega)) (hT.cast_counts (by omega) rfl) hF
  have hrc := right_closure (k := k) (a ^ 2) (s := I 2 + J {0, 1, 3} + I 4) (n := J {0, 1, 2} + I 1) hBR
    (fun Y => by rw [hTR Y, sh_zero_left])
  rw [mul_assoc (nestCap _ _ _) (net15j₅Open a J I), hQ, net15j₅Open, hrc, net15j₅TopR, hrot,
    net15j₅_eq_top_mul_bot]

end cut

end Lightlike.TV
