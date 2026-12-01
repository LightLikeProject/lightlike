import Lightlike.TuraevViro.CraneYetterNet15jPeelSecond

/-!
# Peeling the third rung of the 15j ladder

After the second rung (`net15j₅Open₁_peel₁`), the network `net15j₅Open₂` on the inputs `(014, I 0)` is the same
network with the third rung removed, after that rung: `net15j₅Open₂ = net15j₅Open₃ · net15jRung₂`
(`net15j₅Open₂_peel₂`). The rung `net15jRung₂ = W(014, 134) · sh_{014} V(134, 123)` splits the band `I 0` into the rung
`134` and the next rail `123`, then merges the band `014` with the rung into the next rail `I 2`; `net15j₅Open₃` has
no vertex of `0̂`, no dual vertex of `2̂` and no cups of `014`, `I 0`, on the inputs `(I 2, 123)`.

No leg is bent: the two caps of the bands straighten the cups of `014` and `I 0` on one side and of `I 2` and `123` on
the other, and the dual vertex of `2̂` passes the cup of `013` (`peel₂_step`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- **The third peel, on plain colours** (arms as variables, `2 e + c = x + y`). -/
theorem peel₂_step (q : kˣ) (B C E F I0 I2 I4 g4 g2 v0 : ℕ)
    (e4 : 2 * g4 + I4 = B + E) (e2 : 2 * g2 + I2 = C + F) (e0 : 2 * v0 + I0 = E + F)
    (b4 : g4 ≤ B) (b4' : g4 ≤ E) (b2 : g2 ≤ C) (b2' : g2 ≤ F) (b0 : v0 ≤ F) (b0' : v0 ≤ E) :
    nestCap q (I2 + B + I4) I0 * nestCap q 0 C *
      sh C (sh (C + I2 + B) (Wop q B E g4) * sh C (Wop q C F g2) * nestCup q (2 * C + F) B *
        sh (2 * C) (Vop q F E v0) * nestCup q (2 * C) I0 * nestCup q 0 C) =
    nestCap q (I2 + B + I4) E * nestCap q 0 I2 *
      sh I2 (sh (2 * I2 + B) (Wop q B E g4) * nestCup q (2 * I2) B * nestCup q (2 * I2) E * nestCup q 0 I2) *
      (Wop q C F g2 * sh C (Vop q F E v0)) := by
  rw [← mul_one (nestCup q 0 C), ← mul_one (sh C (Vop q F E v0))]
  simp only [sh_mul, sh_sh, sh_nestCup, sh_one, mul_assoc, zero_add]
  conv_lhs =>
    rw [capP q (l := 0) (i := C) (s := I2 + B) (t := C + (C + I2 + B)) (by omega) (by omega) (Wop q B E g4),
      capP q (l := 0) (i := C) (s := 0) (t := C + C) (by omega) (by omega) (Wop q C F g2),
      capP_cup q (l := 0) (i := C) (s := C + F) (t := 2 * C + F + C) (m := B) (by omega) (by omega),
      capP q (l := 0) (i := C) (s := C) (t := C + 2 * C) (by omega) (by omega) (Vop q F E v0),
      capP_cup q (l := 0) (i := C) (s := C) (t := 2 * C + C) (m := I0) (by omega) (by omega),
      snakeT q (l := 0) (n := C) (m := C) (by omega)]
    rw [order_Wop_cap q (p := I2 + B) (r := I2 + B + I4) (j := I0) b4 b4' (by omega),
      order_Wop_cap q (p := 0) (r := I2 + B + I4 + 2 * g4) (j := I0) b2 b2' (by omega),
      order_cup_cap q (l := C + F) (i := B) (r := I2 + B + I4 + 2 * g4 + 2 * g2) (j := I0) (by omega),
      order_Vop_cap q (p := C) (r := I2 + B + I4 + 2 * g4 + 2 * g2 - 2 * B) (j := I0) b0 b0' (by omega),
      snakeT' q (l := C) (n := I0) (m := I2 + B + I4 + 2 * g4 + 2 * g2 - 2 * B - 2 * v0) (by omega),
      Lightlike.TemperleyLieb.sh_zero_left,
      wP_cup q (x := C) (y := F) (f := g2) (t := C + F) (s := I2) (m := B) b2 b2' (by omega) (by omega)]
  conv_rhs =>
    rw [capP q (l := 0) (i := I2) (s := I2 + B) (t := I2 + (2 * I2 + B)) (by omega) (by omega) (Wop q B E g4),
      capP_cup q (l := 0) (i := I2) (s := I2) (t := 2 * I2 + I2) (m := B) (by omega) (by omega),
      capP_cup q (l := 0) (i := I2) (s := I2) (t := 2 * I2 + I2) (m := E) (by omega) (by omega),
      snakeT q (l := 0) (n := I2) (m := I2) (by omega)]
    rw [order_Wop_cap q (p := I2 + B) (r := I2 + B + I4) (j := E) b4 b4' (by omega),
      order_cup_cap q (l := I2) (i := B) (r := I2 + B + I4 + 2 * g4) (j := E) (by omega),
      snakeT' q (l := I2) (n := E) (m := I2 + B + I4 + 2 * g4 - 2 * B) (by omega)]

section peel

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The state below the slice without the first three rungs: the cups of `I 2`, `123`, `013` and the dual vertex of
`4̂`; its slice is `(I 2, I 2, 013, I 4, 123)`. -/
noncomputable def net15j₅Bot₃ : Module.End k (ModelSpace k) :=
  sh (2 * I 2 + J {0, 1, 3}) (Wop (a ^ 2) (J {0, 1, 3}) (J {1, 2, 3}) ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2)) *
    nestCup (a ^ 2) (2 * I 2) (J {0, 1, 3}) * nestCup (a ^ 2) (2 * I 2) (J {1, 2, 3}) * nestCup (a ^ 2) 0 (I 2)

/-- **The third rung of the ladder** on the bands `(014, I 0)`: `V(134, 123)` splits `I 0`, then `W(014, 134)` merges
`014` with the rung into `I 2`. -/
noncomputable def net15jRung₂ : Module.End k (ModelSpace k) :=
  Wop (a ^ 2) (J {0, 1, 4}) (J {1, 3, 4}) ((J {0, 1, 4} + J {1, 3, 4} - I 2) / 2) *
    sh (J {0, 1, 4}) (Vop (a ^ 2) (J {1, 3, 4}) (J {1, 2, 3}) ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2))

/-- The opened network without the first three rungs, on the inputs `(I 2, 123)`. -/
noncomputable def net15j₅Open₃ : Module.End k (ModelSpace k) :=
  net15j₅TopR a J I * nestCup (a ^ 2) (I 2 + J {0, 1, 3} + I 4) (J {0, 1, 2} + I 1) *
    nestCap (a ^ 2) (I 2 + J {0, 1, 3} + I 4) (J {1, 2, 3} + I 2) * rot (a ^ 2) (I 2) (net15j₅Bot₃ a J I)

/-- The state without the first three rungs is a word onto its slice. -/
theorem isTLWord_net15j₅Bot₃ (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) :
    IsTLWord (a ^ 2) 0 (I 2 + (I 2 + J {0, 1, 3} + I 4) + J {1, 2, 3})
      (net15j₅Bot₃ a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨z1, z2, z3, z4⟩ := h4b
  unfold net15j₅Bot₃
  set q := a ^ 2
  set B := J {0, 1, 3}; set E := J {1, 2, 3}; set I2 := I 2; set I4 := I 4
  clear_value B E I2 I4
  have k1 : IsTLWord q 0 (2 * I2) (nestCup q 0 I2) :=
    (isTLWord_nestCup q (m := 0) (by omega) I2).cast_counts rfl (by omega)
  have k2 : IsTLWord q (2 * I2) (2 * I2 + 2 * E) (nestCup q (2 * I2) E) := isTLWord_nestCup q (by omega) E
  have k3 : IsTLWord q (2 * I2 + 2 * E) (2 * I2 + 2 * E + 2 * B) (nestCup q (2 * I2) B) := isTLWord_nestCup q (by omega) B
  have w4 : IsTLWord q (2 * I2 + 2 * E + 2 * B) (I2 + (I2 + B + I4) + E)
      (sh (2 * I2 + B) (Wop q B E ((B + E - I4) / 2))) :=
    (isTLWord_sh_Wop q (p := 2 * I2 + B) (x := B) (y := E) (f := (B + E - I4) / 2) (m := I2 + (I2 + B + I4) + E)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  exact ((w4.mul k3).mul k2).mul k1

/-- **The third peel**: `net15j₅Open₂ = net15j₅Open₃ · net15jRung₂`. -/
theorem net15j₅Open₂_peel₂
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) :
    (net15j₅Open₂ a J I : Module.End k (ModelSpace k)) = net15j₅Open₃ a J I * net15jRung₂ a J I := by
  have hB₂ := (isTLWord_net15j₅Bot₂ (k := k) a J I h0t h2b h4b).isCreation
  have hB₃ := (isTLWord_net15j₅Bot₃ (k := k) a J I h4b).isCreation
  obtain ⟨x1, x2, x3, x4⟩ := h0t; obtain ⟨y1, y2, y3, y4⟩ := h2b; obtain ⟨z1, z2, z3, z4⟩ := h4b
  have cancel₂ := nestCap_mul_rot (k := k) (a ^ 2) hB₂
  have cancel₃ := nestCap_mul_rot (k := k) (a ^ 2) hB₃
  have step := peel₂_step (k := k) (a ^ 2) (J {0, 1, 3}) (J {0, 1, 4}) (J {1, 2, 3}) (J {1, 3, 4}) (I 0) (I 2) (I 4)
    ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2) ((J {0, 1, 4} + J {1, 3, 4} - I 2) / 2)
    ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold net15j₅Open₂ net15j₅Open₃
  rw [mul_assoc (_ * _) (nestCap _ _ _) (rot _ _ _), cancel₂, mul_assoc (_ * _) (nestCap _ _ _) (rot _ _ _), cancel₃]
  unfold net15j₅Bot₂ net15j₅Bot₃ net15jRung₂
  simp only []
  rw [step]
  simp only [mul_assoc]

end peel

end Lightlike.TV
