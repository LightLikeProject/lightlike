import Lightlike.TuraevViro.CraneYetterNet15jPeelThird

/-!
# Peeling the fourth rung of the 15j ladder

After the third rung (`net15j₅Open₂_peel₂`), the network `net15j₅Open₃` on the inputs `(I 2, 123)` is the top part on
the inputs `(034, I 4)` after the fourth rung: `net15j₅Open₃ = net15j₅Open₄ · net15jRung₃` (`net15j₅Open₃_peel₃`). The
rung `net15jRung₃ = sh_{034} W(013, 123) · V(034, 013)` splits the band `I 2` into the next rail `034` and the rung
`013`, then merges the rung with `123` into the next rail `I 4`; `net15j₅Open₄` is the top part without the top vertex
of `2̂` and the cap of `013`.

The proof: the top vertex of `2̂` is moved down out of the top part, past the crossing and the other vertices (which it
commutes with as translates), and the cap of `013` follows it and straightens the cup of `013` (`peel₃_step`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-! ### A vertex moving down -/

lemma vR_sh (q : kˣ) {p x y f t : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y - 2 * f) ≤ t)
    (Y Z : Module.End k (ModelSpace k)) :
    sh p (Vop q x y f) * (sh t Y * Z) = sh (t + 2 * f) Y * (sh p (Vop q x y f) * Z) := by
  have h1 := sh_Vop_comm_sh q p hfx hfy (sh (t - (p + (x + y - 2 * f))) Y)
  rw [sh_sh, sh_sh, show p + (x + y - 2 * f) + (t - (p + (x + y - 2 * f))) = t by omega,
    show p + (x + y) + (t - (p + (x + y - 2 * f))) = t + 2 * f by omega] at h1
  exact push_aux h1 Z

lemma vR_cap (q : kˣ) {p x y f r j : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y - 2 * f) ≤ r)
    (Z : Module.End k (ModelSpace k)) :
    sh p (Vop q x y f) * (nestCap q r j * Z) = nestCap q (r + 2 * f) j * (sh p (Vop q x y f) * Z) := by
  rw [nestCap_eq_sh q r, nestCap_eq_sh q (r + 2 * f)]; exact vR_sh q hfx hfy h _ Z

lemma vR_cupR (q : kˣ) {p x y f r j : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y - 2 * f) ≤ r)
    (Z : Module.End k (ModelSpace k)) :
    sh p (Vop q x y f) * (nestCup q r j * Z) = nestCup q (r + 2 * f) j * (sh p (Vop q x y f) * Z) := by
  rw [nestCup_eq_sh q r, nestCup_eq_sh q (r + 2 * f)]; exact vR_sh q hfx hfy h _ Z

lemma vR_cupL (q : kˣ) {p l i s : ℕ} (h : l ≤ s) (hp : p = s + 2 * i) (V Z : Module.End k (ModelSpace k)) :
    sh p V * (nestCup q l i * Z) = nestCup q l i * (sh s V * Z) := by
  subst hp; exact (push_aux (nestCup_comm_sh q h V i) Z).symm

lemma capR_cap (q : kˣ) {r j l i s : ℕ} (h : r ≤ s) (hl : l = s + 2 * j) (Z : Module.End k (ModelSpace k)) :
    nestCap q r j * (nestCap q l i * Z) = nestCap q s i * (nestCap q r j * Z) := by
  subst hl; exact (order_cap_cap q (l := r) (i := j) (r := s) (j := i) h Z).symm

/-- **The fourth peel, on plain colours** (arms as variables, `2 e + c = x + y`; `Y` is the crossing). -/
theorem peel₃_step (q : kˣ) (A B D E G I1 I2 I4 g4 v2 v1 v4 : ℕ) (Y : Module.End k (ModelSpace k))
    (e4 : 2 * g4 + I4 = B + E) (e2 : 2 * v2 + I2 = D + B)
    (b4 : g4 ≤ B) (b4' : g4 ≤ E) (b2 : v2 ≤ D) (b2' : v2 ≤ B) :
    nestCap q 0 A *
      sh A (nestCap q 0 A * nestCap q A D * nestCap q (A + D) B * sh A (Vop q D B v2) * nestCap q (A + I2 + B) G *
        sh (A + I2 + B + G) (Vop q G D v1) * sh (A + I2 + B + G) Y * sh (A + I2 + B) (Vop q G A v4)) *
      nestCup q 0 A * nestCup q (I2 + B + I4) (A + I1) *
      (nestCap q (I2 + B + I4) E * nestCap q 0 I2 *
        sh I2 (sh (2 * I2 + B) (Wop q B E g4) * nestCup q (2 * I2) B * nestCup q (2 * I2) E * nestCup q 0 I2)) =
    nestCap q 0 A *
      sh A (nestCap q 0 A * nestCap q A D * nestCap q (A + D) G * sh (A + D + G) (Vop q G D v1) *
        sh (A + D + G) Y * sh (A + D) (Vop q G A v4)) *
      nestCup q 0 A * nestCup q (D + I4) (A + I1) * (sh D (Wop q B E g4) * Vop q D B v2) := by
  rw [← mul_one (nestCup q 0 I2), ← mul_one (Vop q D B v2)]
  simp only [sh_mul, sh_sh, sh_nestCap, sh_nestCup, sh_one, mul_assoc, zero_add, one_mul]
  -- the two caps of the bands straighten the cups of `I 2` and `123`
  rw [capP q (l := 0) (i := I2) (s := I2 + B) (t := I2 + (2 * I2 + B)) (by omega) (by omega) (Wop q B E g4),
    capP_cup q (l := 0) (i := I2) (s := I2) (t := 2 * I2 + I2) (m := B) (by omega) (by omega),
    capP_cup q (l := 0) (i := I2) (s := I2) (t := 2 * I2 + I2) (m := E) (by omega) (by omega),
    snakeT q (l := 0) (n := I2) (m := I2) (by omega),
    order_Wop_cap q (p := I2 + B) (r := I2 + B + I4) (j := E) b4 b4' (by omega),
    order_cup_cap q (l := I2) (i := B) (r := I2 + B + I4 + 2 * g4) (j := E) (by omega),
    snakeT' q (l := I2) (n := E) (m := I2 + B + I4 + 2 * g4 - 2 * B) (by omega)]
  -- the top vertex of `2̂` moves down out of the top part
  rw [vR_cap q (p := A + A) (r := A + I2 + B + A) (j := G) b2 b2' (by omega),
    vR_sh q (p := A + A) (t := A + (A + I2 + B + G)) b2 b2' (by omega) (Vop q G D v1),
    vR_sh q (p := A + A) (t := A + (A + I2 + B + G)) b2 b2' (by omega) Y,
    vR_sh q (p := A + A) (t := A + (A + I2 + B)) b2 b2' (by omega) (Vop q G A v4),
    vR_cupL q (p := A + A) (l := 0) (i := A) (s := 0) le_rfl (by omega),
    vR_cupR q (p := 0) (r := I2 + B + I4) (j := A + I1) b2 b2' (by omega),
    vR_sh q (p := 0) (t := I2 + B) b2 b2' (by omega) (Wop q B E g4),
    vR_cupR q (p := 0) (r := I2) (j := B) b2 b2' (by omega)]
  -- the cap of `013` follows it and straightens the cup of `013`
  rw [capR_cap q (r := A + D + A) (j := B) (l := A + I2 + B + A + 2 * v2) (i := G) (s := A + D + A) le_rfl (by omega),
    capP q (l := A + D + A) (i := B) (s := A + (A + D + G)) (t := A + (A + I2 + B + G) + 2 * v2) (by omega) (by omega)
      (Vop q G D v1),
    capP q (l := A + D + A) (i := B) (s := A + (A + D + G)) (t := A + (A + I2 + B + G) + 2 * v2) (by omega) (by omega) Y,
    capP q (l := A + D + A) (i := B) (s := A + (A + D)) (t := A + (A + I2 + B) + 2 * v2) (by omega) (by omega)
      (Vop q G A v4),
    order_cup_cap q (l := 0) (i := A) (r := A + D + A) (j := B) (by omega),
    capP_cup q (l := A + D + A - 2 * A) (i := B) (s := D + I4) (t := I2 + B + I4 + 2 * v2) (m := A + I1) (by omega)
      (by omega),
    capP q (l := A + D + A - 2 * A) (i := B) (s := D) (t := I2 + B + 2 * v2) (by omega) (by omega) (Wop q B E g4),
    snakeT q (l := A + D + A - 2 * A) (n := B) (m := I2 + 2 * v2) (by omega), Lightlike.TemperleyLieb.sh_zero_left]

section peel

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The top part without the top vertex of `2̂` and the cap of `013`, on the inputs `(012, 034, I 4, 012, I 1)`. -/
noncomputable def net15j₅Top₄ : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f023 := j 0 2 3; let f034 := j 0 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  nestCap q 0 f012 * nestCap q f012 f034 * nestCap q (f012 + f034) f023 *
  sh (f012 + f034 + f023) (Vop q f023 f034 (arms f034 f023 (I 1))) *
  bandCross a (f012 + f034 + f023) f012 (I 1) *
  sh (f012 + f034) (Vop q f023 f012 (arms f012 f023 (I 4)))

/-- The opened network without the first four rungs, on the inputs `(034, I 4)`. -/
noncomputable def net15j₅Open₄ : Module.End k (ModelSpace k) :=
  nestCap (a ^ 2) 0 (J {0, 1, 2}) * sh (J {0, 1, 2}) (net15j₅Top₄ a J I) * nestCup (a ^ 2) 0 (J {0, 1, 2}) *
    nestCup (a ^ 2) (J {0, 3, 4} + I 4) (J {0, 1, 2} + I 1)

/-- **The fourth rung of the ladder** on the bands `(I 2, 123)`: `V(034, 013)` splits `I 2`, then `W(013, 123)`
merges the rung with `123` into `I 4`. -/
noncomputable def net15jRung₃ : Module.End k (ModelSpace k) :=
  sh (J {0, 3, 4}) (Wop (a ^ 2) (J {0, 1, 3}) (J {1, 2, 3}) ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2)) *
    Vop (a ^ 2) (J {0, 3, 4}) (J {0, 1, 3}) ((J {0, 1, 3} + J {0, 3, 4} - I 2) / 2)

/-- **The fourth peel**: `net15j₅Open₃ = net15j₅Open₄ · net15jRung₃`. -/
theorem net15j₅Open₃_peel₃
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2)) :
    (net15j₅Open₃ a J I : Module.End k (ModelSpace k)) = net15j₅Open₄ a J I * net15jRung₃ a J I := by
  have hB₃ := (isTLWord_net15j₅Bot₃ (k := k) a J I h4b).isCreation
  obtain ⟨z1, z2, z3, z4⟩ := h4b; obtain ⟨w1, w2, w3, w4⟩ := h2t
  have cancel₃ := nestCap_mul_rot (k := k) (a ^ 2) hB₃
  have hX : ∀ s, (bandCross a s (J {0, 1, 2}) (I 1) : Module.End k (ModelSpace k)) =
      sh s (bandCross a 0 (J {0, 1, 2}) (I 1)) := fun s => by unfold bandCross; exact (sh_bundleX a s _ _).symm
  have step := peel₃_step (k := k) (a ^ 2) (J {0, 1, 2}) (J {0, 1, 3}) (J {0, 3, 4}) (J {1, 2, 3}) (J {0, 2, 3})
    (I 1) (I 2) (I 4) ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2) ((J {0, 1, 3} + J {0, 3, 4} - I 2) / 2)
    ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) ((J {0, 1, 2} + J {0, 2, 3} - I 4) / 2)
    (bandCross a 0 (J {0, 1, 2}) (I 1)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold net15j₅Open₃ net15j₅Open₄ net15j₅TopR
  rw [mul_assoc (_ * _) (nestCap _ _ _) (rot _ _ _), cancel₃]
  unfold net15j₅Top net15j₅Top₄ net15j₅Bot₃ net15jRung₃
  simp only []
  rw [hX (J {0, 1, 2} + I 2 + J {0, 1, 3} + J {0, 2, 3}), hX (J {0, 1, 2} + J {0, 3, 4} + J {0, 2, 3}), step]

end peel

end Lightlike.TV
