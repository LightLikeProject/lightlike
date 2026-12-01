import Lightlike.TuraevViro.CraneYetterNet15jPeel

/-!
# Peeling the second rung of the 15j ladder

After the first rung (`net15j₅Open_peel₀`), the network `net15j₅Open₁` on the inputs `(I 3, 234)` is the same network
with the second rung removed, after that rung: `net15j₅Open₁ = net15j₅Open₂ · net15jRung₁` (`net15j₅Open₁_peel₁`).
The rung `net15jRung₁ = sh_{014} W(124, 234) · V(014, 124)` splits the band `I 3` into the next rail `014` and the rung
`124`, then merges the rung with the band `234` into the next rail `I 0`; `net15j₅Open₂` has no bottom vertices of
`3̂`, `0̂` and no cups of `124`, `234`, on the inputs `(014, I 0)`.

The proof: the cap of the band `I 3` bends the bottom vertex of `3̂` into a dual vertex (`nestCap_Wop_channel_left`),
whose input `124` is bent up into the vertex of the rung (`Wop_nestCup_right`); the cap of the band `234` straightens
the cup of `234`. The remaining factors are passed one at a time (`peel₁_step`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- A cap followed by the cup it straightens, with a tail. -/
lemma snakeT (q : kˣ) {l n m : ℕ} (h : m = l + n) (Z : Module.End k (ModelSpace k)) :
    nestCap q l n * (nestCup q m n * Z) = Z := by
  subst h; rw [← mul_assoc, nestCap_mul_nestCup_shift, one_mul]

lemma snakeT' (q : kˣ) {l n m : ℕ} (h : m = l + n) (Z : Module.End k (ModelSpace k)) :
    nestCap q m n * (nestCup q l n * Z) = Z := by
  subst h; rw [← mul_assoc, nestCap_shift_mul_nestCup, one_mul]

/-- **The second peel, on plain colours** (arms as variables, `2 e + c = x + y`). -/
theorem peel₁_step (q : kˣ) (B C E F i j I0 I2 I3 I4 g4 g2 v0 w0 w3 : ℕ) {N : ℕ}
    (e4 : 2 * g4 + I4 = B + E) (e2 : 2 * g2 + I2 = C + F) (e0 : 2 * v0 + I0 = E + F)
    (e0b : 2 * w0 + I0 = i + j) (e3b : 2 * w3 + I3 = i + C)
    (b4 : g4 ≤ B) (b4' : g4 ≤ E) (b2 : g2 ≤ C) (b2' : g2 ≤ F) (b0 : v0 ≤ F) (b0' : v0 ≤ E)
    (c0 : w0 ≤ i) (c0' : w0 ≤ j) (c3 : w3 ≤ i) (c3' : w3 ≤ C)
    (hd : ∀ t, t < N → chebD (loopVal q) t ≠ 0) (hN : i + C ≤ N) :
    nestCap q (I2 + B + I4) j * nestCap q 0 I3 *
      sh I3 (sh (I3 + I2 + B) (Wop q B E g4) * sh I3 (Wop q C F g2) * nestCup q (I3 + C + F) B *
        sh (I3 + C) (Vop q F E v0) * sh (I3 + C) (Wop q i j w0) * Wop q i C w3 * nestCup q i C *
        nestCup q (2 * i) j * nestCup q 0 i) =
    nestCap q (I2 + B + I4) I0 * nestCap q 0 C *
      sh C (sh (C + I2 + B) (Wop q B E g4) * sh C (Wop q C F g2) * nestCup q (2 * C + F) B *
        sh (2 * C) (Vop q F E v0) * nestCup q (2 * C) I0 * nestCup q 0 C) *
      (sh C (Wop q i j w0) * Vop q C i w3) := by
  have hd1 : ∀ t, t < i → chebD (loopVal q) t ≠ 0 := fun t ht => hd t (by omega)
  have hd2 : ∀ t, t < i + C → chebD (loopVal q) t ≠ 0 := fun t ht => hd t (by omega)
  have B1 : ∀ Z : Module.End k (ModelSpace k), nestCap q 0 I3 * (sh I3 (Wop q i C w3) * Z) =
      nestCap q 0 C * (Wop q I3 i (i - w3) * Z) := fun Z => by
    have := nestCap_Wop_channel_left (k := k) q (x := i) (y := C) (g := w3) c3 c3' hd2
    rw [show i + C - 2 * w3 = I3 by omega] at this
    rw [← mul_assoc, this, mul_assoc]
  have B2 : ∀ Z : Module.End k (ModelSpace k), Wop q I3 i (i - w3) * (nestCup q I3 i * Z) = Vop q C i w3 * Z :=
    fun Z => by
    have := Wop_nestCup_right (k := k) q (a := I3) (b := i) (f := i - w3) (by omega) (by omega) hd1
    rw [show I3 + i - 2 * (i - w3) = C by omega, show i - (i - w3) = w3 by omega] at this
    rw [← mul_assoc, this]
  rw [← mul_one (nestCup q 0 i), ← mul_one (Vop q C i w3)]
  simp only [sh_mul, sh_sh, sh_nestCup, sh_one, mul_assoc, zero_add]
  -- the cap of the band `I 3` goes down to the bottom vertex of `3̂` and bends it; its input `124` is bent up
  conv_lhs =>
    rw [capP q (l := 0) (i := I3) (s := I2 + B) (t := I3 + (I3 + I2 + B)) (by omega) (by omega) (Wop q B E g4),
      capP q (l := 0) (i := I3) (s := 0) (t := I3 + I3) (by omega) (by omega) (Wop q C F g2),
      capP_cup q (l := 0) (i := I3) (s := C + F) (t := I3 + C + F + I3) (m := B) (by omega) (by omega),
      capP q (l := 0) (i := I3) (s := C) (t := I3 + (I3 + C)) (by omega) (by omega) (Vop q F E v0),
      capP q (l := 0) (i := I3) (s := C) (t := I3 + (I3 + C)) (by omega) (by omega) (Wop q i j w0), B1,
      wP_cup q (x := I3) (y := i) (f := i - w3) (t := i + I3) (s := C) (m := C) (by omega) (by omega) (by omega)
        (by omega),
      wP_cup q (x := I3) (y := i) (f := i - w3) (t := 2 * i + I3) (s := C + i) (m := j) (by omega) (by omega)
        (by omega) (by omega), B2, snakeT q (l := 0) (n := C) (m := C) (by omega)]
    -- the cap of the band `234` goes down and straightens the cup of `234`
    rw [order_Wop_cap q (p := I2 + B) (r := I2 + B + I4) (j := j) b4 b4' (by omega),
      order_Wop_cap q (p := 0) (r := I2 + B + I4 + 2 * g4) (j := j) b2 b2' (by omega),
      order_cup_cap q (l := C + F) (i := B) (r := I2 + B + I4 + 2 * g4 + 2 * g2) (j := j) (by omega),
      order_Vop_cap q (p := C) (r := I2 + B + I4 + 2 * g4 + 2 * g2 - 2 * B) (j := j) b0 b0' (by omega),
      order_Wop_cap q (p := C) (r := I2 + B + I4 + 2 * g4 + 2 * g2 - 2 * B - 2 * v0) (j := j) c0 c0' (by omega),
      snakeT' q (l := C + i) (n := j) (m := I2 + B + I4 + 2 * g4 + 2 * g2 - 2 * B - 2 * v0 + 2 * w0) (by omega)]
  -- on the right: the two caps straighten the two cups of `Bot₂`
  conv_rhs =>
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
      snakeT' q (l := C) (n := I0) (m := I2 + B + I4 + 2 * g4 + 2 * g2 - 2 * B - 2 * v0) (by omega)]

section peel

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The state below the slice without the first two rungs: the cups of `014` and `I 0`, the vertex of `0̂`, the cup
of `013` and the dual vertices of `2̂`, `4̂`; its slice is `(014, I 2, 013, I 4, I 0)`. -/
noncomputable def net15j₅Bot₂ : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f013 := j 0 1 3; let f014 := j 0 1 4; let f123 := j 1 2 3; let f134 := j 1 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  sh (f014 + I 2 + f013) (Wop q f013 f123 (arms f013 f123 (I 4))) *
  sh f014 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (2 * f014 + f134) f013 *
  sh (2 * f014) (Vop q f134 f123 (arms f123 f134 (I 0))) *
  nestCup q (2 * f014) (I 0) * nestCup q 0 f014

/-- **The second rung of the ladder** on the bands `(I 3, 234)`: `V(014, 124)` splits `I 3`, then `W(124, 234)`
merges the rung with `234` into `I 0`. -/
noncomputable def net15jRung₁ : Module.End k (ModelSpace k) :=
  sh (J {0, 1, 4}) (Wop (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) *
    Vop (a ^ 2) (J {0, 1, 4}) (J {1, 2, 4}) ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2)

/-- The opened network without the first two rungs, on the inputs `(014, I 0)`. -/
noncomputable def net15j₅Open₂ : Module.End k (ModelSpace k) :=
  net15j₅TopR a J I * nestCup (a ^ 2) (I 2 + J {0, 1, 3} + I 4) (J {0, 1, 2} + I 1) *
    nestCap (a ^ 2) (I 2 + J {0, 1, 3} + I 4) (I 0 + J {0, 1, 4}) * rot (a ^ 2) (J {0, 1, 4}) (net15j₅Bot₂ a J I)

/-- The state without the first two rungs is a word onto its slice. -/
theorem isTLWord_net15j₅Bot₂
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) :
    IsTLWord (a ^ 2) 0 (J {0, 1, 4} + (I 2 + J {0, 1, 3} + I 4) + I 0)
      (net15j₅Bot₂ a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨x1, x2, x3, x4⟩ := h0t; obtain ⟨y1, y2, y3, y4⟩ := h2b; obtain ⟨z1, z2, z3, z4⟩ := h4b
  unfold net15j₅Bot₂
  simp only []
  set q := a ^ 2
  set B := J {0, 1, 3}; set C := J {0, 1, 4}; set E := J {1, 2, 3}; set F := J {1, 3, 4}
  set I0 := I 0; set I2 := I 2; set I4 := I 4
  clear_value B C E F I0 I2 I4
  have k1 : IsTLWord q 0 (2 * C) (nestCup q 0 C) := (isTLWord_nestCup q (m := 0) (by omega) C).cast_counts rfl (by omega)
  have k2 : IsTLWord q (2 * C) (2 * C + 2 * I0) (nestCup q (2 * C) I0) := isTLWord_nestCup q (by omega) I0
  have v0 : IsTLWord q (2 * C + 2 * I0) (2 * C + I0 + F + E) (sh (2 * C) (Vop q F E ((E + F - I0) / 2))) :=
    (isTLWord_sh_Vop q (p := 2 * C) (x := F) (y := E) (f := (E + F - I0) / 2) (m := 2 * C + 2 * I0)
      (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have u13 : IsTLWord q (2 * C + I0 + F + E) (2 * C + I0 + F + E + 2 * B) (nestCup q (2 * C + F) B) :=
    isTLWord_nestCup q (by omega) B
  have w2 : IsTLWord q (2 * C + I0 + F + E + 2 * B) (C + I2 + 2 * B + E + I0) (sh C (Wop q C F ((C + F - I2) / 2))) :=
    (isTLWord_sh_Wop q (p := C) (x := C) (y := F) (f := (C + F - I2) / 2) (m := C + I2 + 2 * B + E + I0)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have w4 : IsTLWord q (C + I2 + 2 * B + E + I0) (C + (I2 + B + I4) + I0)
      (sh (C + I2 + B) (Wop q B E ((B + E - I4) / 2))) :=
    (isTLWord_sh_Wop q (p := C + I2 + B) (x := B) (y := E) (f := (B + E - I4) / 2) (m := C + (I2 + B + I4) + I0)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  exact (((((w4.mul w2).mul u13).mul v0).mul k2).mul k1)

/-- **The second peel**: `net15j₅Open₁ = net15j₅Open₂ · net15jRung₁`. -/
theorem net15j₅Open₁_peel₁
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4))
    {N : ℕ} (hd : ∀ t, t < N → chebD (loopVal (a ^ 2)) t ≠ 0) (hN : J {1, 2, 4} + J {0, 1, 4} ≤ N) :
    (net15j₅Open₁ a J I : Module.End k (ModelSpace k)) = net15j₅Open₂ a J I * net15jRung₁ a J I := by
  have hB₁ := (isTLWord_net15j₅Bot₁ (k := k) a J I h3b h0b h0t h2b h4b).isCreation
  have hB₂ := (isTLWord_net15j₅Bot₂ (k := k) a J I h0t h2b h4b).isCreation
  obtain ⟨t1, t2, t3, t4⟩ := h3b; obtain ⟨u1, u2, u3, u4⟩ := h0b; obtain ⟨x1, x2, x3, x4⟩ := h0t
  obtain ⟨y1, y2, y3, y4⟩ := h2b; obtain ⟨z1, z2, z3, z4⟩ := h4b
  have cancel₁ := nestCap_mul_rot (k := k) (a ^ 2) hB₁
  have cancel₂ := nestCap_mul_rot (k := k) (a ^ 2) hB₂
  have step := peel₁_step (k := k) (a ^ 2) (J {0, 1, 3}) (J {0, 1, 4}) (J {1, 2, 3}) (J {1, 3, 4})
    (J {1, 2, 4}) (J {2, 3, 4}) (I 0) (I 2) (I 3) (I 4)
    ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2) ((J {0, 1, 4} + J {1, 3, 4} - I 2) / 2)
    ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)
    ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hd hN
  unfold net15j₅Open₁ net15j₅Open₂
  rw [mul_assoc (_ * _) (nestCap _ _ _) (rot _ _ _), cancel₁, mul_assoc (_ * _) (nestCap _ _ _) (rot _ _ _), cancel₂]
  unfold net15j₅Bot₁ net15j₅Bot₂ net15jRung₁
  simp only []
  rw [step]
  simp only [mul_assoc]

end peel

end Lightlike.TV
