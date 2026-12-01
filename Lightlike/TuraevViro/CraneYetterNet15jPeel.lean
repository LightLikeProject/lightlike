import Lightlike.TuraevViro.CraneYetterNet15jMarkov
import Lightlike.TemperleyLieb.VertexBendChannel
import Lightlike.TemperleyLieb.VertexBendCup

/-!
# Peeling the first rung of the 15j ladder

The opened 15j network `net15j₅Open` (the operator on the bands `(012, I 1)` of one level of the Möbius ladder) is the
same network with the first rung removed, after that rung: `net15j₅Open = net15j₅Open₁ · net15jRung₀`
(`net15j₅Open_peel₀`). The rung `net15jRung₀ = sh_{I 3} W(024, I 1) · V(I 3, 024)` splits the band `012` into the
next rail `I 3` and the rung `024`, then merges the rung with the band `I 1` into the next rail `234`;
`net15j₅Open₁` is `net15j₅Open` without the top vertex of `3̂`, the bottom vertex of `1̂` and the cup and cap of the
face `024`, on the inputs `(I 3, 234)`.

The proof: the rotation of the band `012` cancels against the cap of the slot (`nestCap_mul_rot`), the cap of the
band `012` bends the top vertex of `3̂` into the vertex of the rung (`nestCap_Vop_left`, `nestCap_Wop_channel_left`,
`Wop_nestCup_right`), and the cap of the band `I 1` bends the bottom vertex of `1̂` into the dual vertex of the rung
(`nestCap_Wop_channel_right`); the other factors are moved one at a time (`peel₀_step`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- **The rotation of a band cancels against the cap of the slot**:
`N*(s, y + A) · rot A B = N*(s, y) · N*(0, A) · sh_A B` for a creation operator `B` of `A + s + y` strands. -/
theorem nestCap_mul_rot (q : kˣ) {A s y : ℕ} {B : Module.End k (ModelSpace k)} (hB : IsCreation (A + s + y) B) :
    nestCap q s (y + A) * rot q A B = nestCap q s y * nestCap q 0 A * sh A B := by
  have h1 : (nestCap q s (y + A) : Module.End k (ModelSpace k)) = nestCap q s y * nestCap q (s + y) A := nestCap_add q s y A
  have h2 : (nestCap q (s + y) A : Module.End k (ModelSpace k)) * nestCap q 0 A =
      nestCap q 0 A * nestCap q (s + y + 2 * A) A := by
    have := nestCap_comm_sh (k := k) q (s := s + y) (Nat.zero_le _) (nestCap q 0 A) A
    rw [sh_nestCap, sh_nestCap, zero_add, zero_add] at this
    exact this.symm
  have h3 : (nestCap q (s + y + 2 * A) A : Module.End k (ModelSpace k)) * sh A B = sh A B * nestCap q A A := by
    have := congrArg (sh A) (hB (nestCap q 0 A))
    rw [sh_mul, sh_mul, sh_sh, sh_nestCap, sh_nestCap, zero_add, zero_add,
      show A + (A + s + y) = s + y + 2 * A by ring] at this
    exact this.symm
  have h4 : (nestCap q A A : Module.End k (ModelSpace k)) * nestCup q 0 A = 1 := by
    have := nestCap_shift_mul_nestCup (k := k) q 0 A; rwa [zero_add] at this
  unfold rot
  rw [h1]
  calc nestCap q s y * nestCap q (s + y) A * (nestCap q 0 A * sh A B * nestCup q 0 A)
      = nestCap q s y * (nestCap q (s + y) A * nestCap q 0 A) * sh A B * nestCup q 0 A := by simp only [mul_assoc]
    _ = nestCap q s y * nestCap q 0 A * (nestCap q (s + y + 2 * A) A * sh A B) * nestCup q 0 A := by
        rw [h2]; simp only [mul_assoc]
    _ = nestCap q s y * nestCap q 0 A * sh A B * (nestCap q A A * nestCup q 0 A) := by rw [h3]; simp only [mul_assoc]
    _ = nestCap q s y * nestCap q 0 A * sh A B := by rw [h4, mul_one]

/-! ### Moves with a tail -/

lemma capP (q : kˣ) {l i s t : ℕ} (hl : l ≤ s) (ht : t = s + 2 * i) (Y Z : Module.End k (ModelSpace k)) :
    nestCap q l i * (sh t Y * Z) = sh s Y * (nestCap q l i * Z) := by
  subst ht; exact push_aux (nestCap_comm_sh q hl Y i) Z

lemma capP_cup (q : kˣ) {l i s t m : ℕ} (hl : l ≤ s) (ht : t = s + 2 * i) (Z : Module.End k (ModelSpace k)) :
    nestCap q l i * (nestCup q t m * Z) = nestCup q s m * (nestCap q l i * Z) := by
  rw [show (nestCup q t m : Module.End k (ModelSpace k)) = sh t (nestCup q 0 m) by rw [sh_nestCup, zero_add],
    show (nestCup q s m : Module.End k (ModelSpace k)) = sh s (nestCup q 0 m) by rw [sh_nestCup, zero_add]]
  exact capP q hl ht _ Z

lemma wP (q : kˣ) {x y f t s : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (hxy : x + y ≤ t) (hs : s = t - 2 * f)
    (Y Z : Module.End k (ModelSpace k)) : Wop q x y f * (sh t Y * Z) = sh s Y * (Wop q x y f * Z) := by
  have h := Wop_comm_sh q hfx hfy (sh (t - (x + y)) Y)
  rw [sh_sh, sh_sh, show x + y + (t - (x + y)) = t by omega, show x + y - 2 * f + (t - (x + y)) = s by omega] at h
  exact push_aux h Z

lemma wP_cup (q : kˣ) {x y f t s m : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (hxy : x + y ≤ t) (hs : s = t - 2 * f)
    (Z : Module.End k (ModelSpace k)) : Wop q x y f * (nestCup q t m * Z) = nestCup q s m * (Wop q x y f * Z) := by
  rw [show (nestCup q t m : Module.End k (ModelSpace k)) = sh t (nestCup q 0 m) by rw [sh_nestCup, zero_add],
    show (nestCup q s m : Module.End k (ModelSpace k)) = sh s (nestCup q 0 m) by rw [sh_nestCup, zero_add]]
  exact wP q hfx hfy hxy hs _ Z

set_option maxHeartbeats 1600000 in
/-- **The first peel, on plain colours** (arms as variables, `2 e + c = x + y`). -/
theorem peel₀_step (q : kˣ) (A B C E F h i j I0 I1 I2 I3 I4 g4 g2 v0 v3 w1 w0 w3 : ℕ) {N : ℕ}
    (e4 : 2 * g4 + I4 = B + E) (e2 : 2 * g2 + I2 = C + F) (e0 : 2 * v0 + I0 = E + F) (e3 : 2 * v3 + I3 = h + A)
    (e1 : 2 * w1 + I1 = j + h) (e0b : 2 * w0 + I0 = i + j) (e3b : 2 * w3 + I3 = i + C)
    (b4 : g4 ≤ B) (b4' : g4 ≤ E) (b2 : g2 ≤ C) (b2' : g2 ≤ F) (b0 : v0 ≤ F) (b0' : v0 ≤ E) (b3 : v3 ≤ h)
    (b3' : v3 ≤ A) (b1 : w1 ≤ j) (b1' : w1 ≤ h) (c0 : w0 ≤ i) (c0' : w0 ≤ j) (c3 : w3 ≤ i) (c3' : w3 ≤ C)
    (hd : ∀ t, t < N → chebD (loopVal q) t ≠ 0) (hN : h + I3 ≤ N) (hN' : j + h ≤ N) :
    nestCap q (I2 + B + I4) I1 * nestCap q 0 A *
      sh A (sh (A + I2 + B) (Wop q B E g4) * sh A (Wop q C F g2) * nestCup q (A + C + F) B * nestCap q 0 h *
        sh (2 * h + A + C) (Vop q F E v0) * sh h (Vop q h A v3) * sh (h + I3 + C + I0) (Wop q j h w1) *
        sh (h + I3 + C) (Wop q i j w0) * sh h (Wop q i C w3) * nestCup q (h + i) C * nestCup q (h + 2 * i) j *
        nestCup q h i * nestCup q 0 h) =
    nestCap q (I2 + B + I4) j * nestCap q 0 I3 *
      sh I3 (sh (I3 + I2 + B) (Wop q B E g4) * sh I3 (Wop q C F g2) * nestCup q (I3 + C + F) B *
        sh (I3 + C) (Vop q F E v0) * sh (I3 + C) (Wop q i j w0) * Wop q i C w3 * nestCup q i C *
        nestCup q (2 * i) j * nestCup q 0 i) *
      (sh I3 (Wop q h I1 (h - w1)) * Vop q I3 h (h - v3)) := by
  have hd1 : ∀ t, t < h → chebD (loopVal q) t ≠ 0 := fun t ht => hd t (by omega)
  have hd2 : ∀ t, t < h + I3 → chebD (loopVal q) t ≠ 0 := fun t ht => hd t (by omega)
  have hd3 : ∀ t, t < j + h → chebD (loopVal q) t ≠ 0 := fun t ht => hd t (by omega)
  -- the bends
  have B1 : ∀ Z : Module.End k (ModelSpace k), nestCap q A h * (sh (A + h) (Vop q h A v3) * Z) =
      sh A (Wop q h I3 (h - v3)) * Z := fun Z => by
    have := congrArg (sh A) (nestCap_Vop_left (k := k) q b3 b3' hd1)
    rw [sh_mul, sh_nestCap, sh_sh, zero_add, show h + A - 2 * v3 = I3 by omega] at this
    rw [← mul_assoc, this]
  have B2 : ∀ Z : Module.End k (ModelSpace k), nestCap q 0 A * (sh A (Wop q h I3 (h - v3)) * Z) =
      nestCap q 0 I3 * (Wop q A h v3 * Z) := fun Z => by
    have := nestCap_Wop_channel_left (k := k) q (x := h) (y := I3) (g := h - v3) (by omega) (by omega) hd2
    rw [show h + I3 - 2 * (h - v3) = A by omega, show h - (h - v3) = v3 by omega] at this
    rw [← mul_assoc, this, mul_assoc]
  have B3 : ∀ Z : Module.End k (ModelSpace k), Wop q A h v3 * (nestCup q A h * Z) = Vop q I3 h (h - v3) * Z :=
    fun Z => by
    have := Wop_nestCup_right (k := k) q b3' b3 hd1
    rw [show A + h - 2 * v3 = I3 by omega] at this
    rw [← mul_assoc, this]
  have B4 : ∀ (R : ℕ) (Z : Module.End k (ModelSpace k)), nestCap q R I1 * (sh R (Wop q j h w1) * Z) =
      nestCap q R j * (sh (R + j) (Wop q h I1 (h - w1)) * Z) := fun R Z => by
    have := congrArg (sh R) (nestCap_Wop_channel_right (k := k) q b1 b1' hd3)
    rw [sh_mul, sh_mul, sh_nestCap, sh_nestCap, sh_sh] at this
    simp only [zero_add] at this
    rw [show j + h - 2 * w1 = I1 by omega] at this
    rw [← mul_assoc, this, mul_assoc]
  -- unfold the translates, append a unit at the end
  rw [← mul_one (nestCup q 0 h)]
  simp only [sh_mul, sh_sh, sh_nestCap, sh_nestCup, mul_assoc, zero_add, mul_one]
  rw [← mul_one (nestCup q A h)]
  -- the cap of the band `012` goes down to the top vertex of `3̂`
  rw [capP q (l := 0) (i := A) (s := I2 + B) (t := A + (A + I2 + B)) (by omega) (by omega) (Wop q B E g4),
    capP q (l := 0) (i := A) (s := 0) (t := A + A) (by omega) (by omega) (Wop q C F g2),
    capP_cup q (l := 0) (i := A) (s := C + F) (t := A + C + F + A) (m := B) (by omega) (by omega),
    capP q (l := A) (i := h) (s := 2 * A + C) (t := A + (2 * h + A + C)) (by omega) (by omega) (Vop q F E v0),
    capP q (l := 0) (i := A) (s := C) (t := 2 * A + C) (by omega) (by omega) (Vop q F E v0)]
  -- the bend of the top vertex of `3̂` into the vertex of the rung
  rw [B1, B2]
  rw [wP q (x := A) (y := h) (f := v3) (t := A + (h + I3 + C + I0)) (s := I3 + I3 + C + I0) b3' b3 (by omega)
      (by omega) (Wop q j h w1),
    wP q (x := A) (y := h) (f := v3) (t := A + (h + I3 + C)) (s := I3 + I3 + C) b3' b3 (by omega) (by omega)
      (Wop q i j w0),
    wP q (x := A) (y := h) (f := v3) (t := A + h) (s := I3) b3' b3 (by omega) (by omega) (Wop q i C w3),
    wP_cup q (x := A) (y := h) (f := v3) (t := h + i + A) (s := I3 + i) (m := C) b3' b3 (by omega) (by omega),
    wP_cup q (x := A) (y := h) (f := v3) (t := h + 2 * i + A) (s := I3 + 2 * i) (m := j) b3' b3 (by omega)
      (by omega),
    wP_cup q (x := A) (y := h) (f := v3) (t := h + A) (s := I3) (m := i) b3' b3 (by omega) (by omega), B3]
  -- the cap of the band `I 1` goes down to the bottom vertex of `1̂`
  rw [order_Wop_cap q (p := I2 + B) (r := I2 + B + I4) (j := I1) b4 b4' (by omega),
    order_Wop_cap q (p := 0) (r := I2 + B + I4 + 2 * g4) (j := I1) b2 b2' (by omega),
    order_cup_cap q (l := C + F) (i := B) (r := I2 + B + I4 + 2 * g4 + 2 * g2) (j := I1) (by omega),
    order_Vop_cap q (p := C) (r := I2 + B + I4 + 2 * g4 + 2 * g2 - 2 * B) (j := I1) b0 b0' (by omega),
    order_cap_cap q (l := 0) (i := I3) (r := I2 + B + I4 + 2 * g4 + 2 * g2 - 2 * B - 2 * v0) (j := I1)
      (Nat.zero_le _),
    show I2 + B + I4 + 2 * g4 + 2 * g2 - 2 * B - 2 * v0 + 2 * I3 = I3 + I3 + C + I0 by omega]
  -- the bend of the bottom vertex of `1̂` into the dual vertex of the rung, which goes down to the vertex
  rw [B4, order_Wop q (p := I3 + I3 + C) (r := I3 + I3 + C + I0 + j) c0 c0' (by omega),
    order_Wop q (p := I3) (r := I3 + I3 + C + I0 + j + 2 * w0) c3 c3' (by omega),
    order_cup q (l := I3 + i) (i := C) (r := I3 + I3 + C + I0 + j + 2 * w0 + 2 * w3) (by omega),
    order_cup q (l := I3 + 2 * i) (i := j) (r := I3 + I3 + C + I0 + j + 2 * w0 + 2 * w3 - 2 * C) (by omega),
    order_cup q (l := I3) (i := i) (r := I3 + I3 + C + I0 + j + 2 * w0 + 2 * w3 - 2 * C - 2 * j) (by omega),
    show I3 + I3 + C + I0 + j + 2 * w0 + 2 * w3 - 2 * C - 2 * j - 2 * i = I3 by omega]
  -- the two caps go up to the top
  rw [show I3 + I3 + C + I0 = C + I0 + 2 * I3 by omega,
    ← order_cap_cap q (l := 0) (i := I3) (r := C + I0) (j := j) (Nat.zero_le _),
    show C + I0 = C + E + F - 2 * v0 by omega,
    ← order_Vop_cap q (p := C) (r := C + E + F) (j := j) b0 b0' (by omega),
    show C + E + F = C + E + F + 2 * B - 2 * B by omega,
    ← order_cup_cap q (l := C + F) (i := B) (r := C + E + F + 2 * B) (j := j) (by omega),
    show C + E + F + 2 * B = I2 + E + 2 * B + 2 * g2 by omega,
    ← order_Wop_cap q (p := 0) (r := I2 + E + 2 * B) (j := j) b2 b2' (by omega),
    show I2 + E + 2 * B = I2 + B + I4 + 2 * g4 by omega,
    ← order_Wop_cap q (p := I2 + B) (r := I2 + B + I4) (j := j) b4 b4' (by omega)]
  rw [order_cap q (l := 0) (i := I3) (r := C) (Nat.zero_le _) (Vop q F E v0),
    order_cap_cup q (l := 0) (i := I3) (r := C + F) (j := B) (Nat.zero_le _),
    order_cap q (l := 0) (i := I3) (r := 0) (Nat.zero_le _) (Wop q C F g2),
    order_cap q (l := 0) (i := I3) (r := I2 + B) (Nat.zero_le _) (Wop q B E g4), mul_one]
  all_goals repeat' (first | omega | congr 1)

section peel

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The state below the slice without the first rung: no cup and cap of the face `024`, no top vertex of `3̂`, no
bottom vertex of `1̂`; its slice is `(I 3, I 2, 013, I 4, 234)`. -/
noncomputable def net15j₅Bot₁ : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f013 := j 0 1 3; let f014 := j 0 1 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4
  let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  sh (I 3 + I 2 + f013) (Wop q f013 f123 (arms f013 f123 (I 4))) *
  sh (I 3) (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (I 3 + f014 + f134) f013 *
  sh (I 3 + f014) (Vop q f134 f123 (arms f123 f134 (I 0))) *
  sh (I 3 + f014) (Wop q f124 f234 (arms f124 f234 (I 0))) *
  Wop q f124 f014 (arms f124 f014 (I 3)) *
  nestCup q f124 f014 * nestCup q (2 * f124) f234 * nestCup q 0 f124

/-- **The first rung of the ladder** on the bands `(012, I 1)`: `V(I 3, 024)` splits `012`, then `W(024, I 1)` merges
the rung with `I 1` into `234`. -/
noncomputable def net15jRung₀ : Module.End k (ModelSpace k) :=
  sh (I 3) (Wop (a ^ 2) (J {0, 2, 4}) (I 1) ((J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2)) *
    Vop (a ^ 2) (I 3) (J {0, 2, 4}) ((I 3 + J {0, 2, 4} - J {0, 1, 2}) / 2)

/-- The opened network without the first rung, on the inputs `(I 3, 234)`. -/
noncomputable def net15j₅Open₁ : Module.End k (ModelSpace k) :=
  net15j₅TopR a J I * nestCup (a ^ 2) (I 2 + J {0, 1, 3} + I 4) (J {0, 1, 2} + I 1) *
    nestCap (a ^ 2) (I 2 + J {0, 1, 3} + I 4) (J {2, 3, 4} + I 3) * rot (a ^ 2) (I 3) (net15j₅Bot₁ a J I)


/-- The state without the first rung is a word onto its slice. -/
theorem isTLWord_net15j₅Bot₁
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) :
    IsTLWord (a ^ 2) 0 (I 3 + (I 2 + J {0, 1, 3} + I 4) + J {2, 3, 4})
      (net15j₅Bot₁ a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨t1, t2, t3, t4⟩ := h3b; obtain ⟨u1, u2, u3, u4⟩ := h0b; obtain ⟨x1, x2, x3, x4⟩ := h0t
  obtain ⟨y1, y2, y3, y4⟩ := h2b; obtain ⟨z1, z2, z3, z4⟩ := h4b
  unfold net15j₅Bot₁
  simp only []
  set q := a ^ 2
  set B := J {0, 1, 3}; set C := J {0, 1, 4}; set E := J {1, 2, 3}; set F := J {1, 3, 4}
  set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I0 := I 0; set I2 := I 2; set I3 := I 3; set I4 := I 4
  clear_value B C E F i j I0 I2 I3 I4
  have k1 : IsTLWord q 0 (2 * i) (nestCup q 0 i) := (isTLWord_nestCup q (m := 0) (by omega) i).cast_counts rfl (by omega)
  have k2 : IsTLWord q (2 * i) (2 * i + 2 * j) (nestCup q (2 * i) j) := isTLWord_nestCup q (by omega) j
  have k3 : IsTLWord q (2 * i + 2 * j) (2 * i + 2 * j + 2 * C) (nestCup q i C) := isTLWord_nestCup q (by omega) C
  have w3 : IsTLWord q (2 * i + 2 * j + 2 * C) (I3 + C + i + 2 * j) (Wop q i C ((i + C - I3) / 2)) := by
    have h0 := isTLWord_sh_Wop (k := k) q (p := 0) (x := i) (y := C) (f := (i + C - I3) / 2)
      (m := I3 + C + i + 2 * j) (by omega) (by omega) (by omega)
    rw [Lightlike.TemperleyLieb.sh_zero_left] at h0
    exact h0.cast_counts (by omega) rfl
  have w0 : IsTLWord q (I3 + C + i + 2 * j) (I3 + C + I0 + j) (sh (I3 + C) (Wop q i j ((i + j - I0) / 2))) :=
    (isTLWord_sh_Wop q (p := I3 + C) (x := i) (y := j) (f := (i + j - I0) / 2) (m := I3 + C + I0 + j)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have v0 : IsTLWord q (I3 + C + I0 + j) (I3 + C + F + E + j) (sh (I3 + C) (Vop q F E ((E + F - I0) / 2))) :=
    (isTLWord_sh_Vop q (p := I3 + C) (x := F) (y := E) (f := (E + F - I0) / 2) (m := I3 + C + I0 + j)
      (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have u13 : IsTLWord q (I3 + C + F + E + j) (I3 + C + F + E + j + 2 * B) (nestCup q (I3 + C + F) B) :=
    isTLWord_nestCup q (by omega) B
  have w2 : IsTLWord q (I3 + C + F + E + j + 2 * B) (I3 + I2 + 2 * B + E + j) (sh I3 (Wop q C F ((C + F - I2) / 2))) :=
    (isTLWord_sh_Wop q (p := I3) (x := C) (y := F) (f := (C + F - I2) / 2) (m := I3 + I2 + 2 * B + E + j)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have w4 : IsTLWord q (I3 + I2 + 2 * B + E + j) (I3 + (I2 + B + I4) + j)
      (sh (I3 + I2 + B) (Wop q B E ((B + E - I4) / 2))) :=
    (isTLWord_sh_Wop q (p := I3 + I2 + B) (x := B) (y := E) (f := (B + E - I4) / 2) (m := I3 + (I2 + B + I4) + j)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  exact (((((((((w4.mul w2).mul u13).mul v0).mul w0).mul w3).mul k3).mul k2).mul k1))

/-- **The first peel**: `net15j₅Open = net15j₅Open₁ · net15jRung₀`. -/
theorem net15j₅Open_peel₀
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4))
    {N : ℕ} (hd : ∀ t, t < N → chebD (loopVal (a ^ 2)) t ≠ 0) (hN : J {0, 2, 4} + I 3 ≤ N)
    (hN' : J {2, 3, 4} + J {0, 2, 4} ≤ N) :
    (net15j₅Open a J I : Module.End k (ModelSpace k)) = net15j₅Open₁ a J I * net15jRung₀ a J I := by
  have hB := (isTLWord_net15j₅Bot (k := k) a J I h3b h0b h1b h3t h0t h2b h4b).isCreation
  have hB₁ := (isTLWord_net15j₅Bot₁ (k := k) a J I h3b h0b h0t h2b h4b).isCreation
  obtain ⟨t1, t2, t3, t4⟩ := h3b; obtain ⟨u1, u2, u3, u4⟩ := h0b; obtain ⟨v1, v2, v3, v4⟩ := h1b
  obtain ⟨w1, w2, w3, w4⟩ := h3t; obtain ⟨x1, x2, x3, x4⟩ := h0t; obtain ⟨y1, y2, y3, y4⟩ := h2b
  obtain ⟨z1, z2, z3, z4⟩ := h4b
  rw [show J {0, 1, 2} + I 2 + J {0, 1, 3} + I 4 + I 1 = J {0, 1, 2} + (I 2 + J {0, 1, 3} + I 4) + I 1 by ring] at hB
  have cancel := nestCap_mul_rot (k := k) (a ^ 2) hB
  have cancel₁ := nestCap_mul_rot (k := k) (a ^ 2) hB₁
  have step := peel₀_step (k := k) (a ^ 2) (J {0, 1, 2}) (J {0, 1, 3}) (J {0, 1, 4}) (J {1, 2, 3}) (J {1, 3, 4})
    (J {0, 2, 4}) (J {1, 2, 4}) (J {2, 3, 4}) (I 0) (I 1) (I 2) (I 3) (I 4)
    ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2) ((J {0, 1, 4} + J {1, 3, 4} - I 2) / 2)
    ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2)
    ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)
    ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hd (by omega) (by omega)
  unfold net15j₅Open net15j₅Open₁
  rw [show J {0, 1, 2} + I 1 = I 1 + J {0, 1, 2} from add_comm _ _, mul_assoc (_ * _) (nestCap _ _ _) (rot _ _ _),
    cancel, mul_assoc (_ * _) (nestCap _ _ _) (rot _ _ _), cancel₁]
  unfold net15j₅Bot net15j₅Bot₁ net15jRung₀
  simp only []
  rw [step, show J {0, 2, 4} - (J {2, 3, 4} + J {0, 2, 4} - I 1) / 2 = (J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2 by omega,
    show J {0, 2, 4} - (J {0, 2, 4} + J {0, 1, 2} - I 3) / 2 = (I 3 + J {0, 2, 4} - J {0, 1, 2}) / 2 by omega]
  simp only [mul_assoc]

end peel

end Lightlike.TV
