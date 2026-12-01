import Lightlike.TuraevViro.CraneYetterNet15jPeelFourth

/-!
# Peeling the fifth rung of the 15j ladder

After the fourth rung (`net15j₅Open₃_peel₃`), the top part `net15j₅Open₄` on the inputs `(034, I 4)` is the closure
`net15j₅Open₅` on the inputs `(I 1, 012)` after the fifth rung: `net15j₅Open₄ = net15j₅Open₅ · net15jRung₄`
(`net15j₅Open₄_peel₄`). The rung `net15jRung₄ = W(034, 023) · sh_{034} V(023, 012)` splits the band `I 4` into the rung
`023` and the rail `012`, then merges `034` with the rung into the rail `I 1`; `net15j₅Open₅` is the crossing of
`012` with `I 1` closed by the caps and cups of the top part.

The proof: the two caps of `034` and `023` bend the top vertex of `1̂` into the dual vertex of the rung
(`nestCap_Vop_left`, `nestCap_Wop_channel_left`); the rung is then moved down past the crossing and the cups
(`peel₄_step`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

lemma wR_sh (q : kˣ) {p x y f t s : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y) ≤ t) (hs : s = t - 2 * f)
    (Y Z : Module.End k (ModelSpace k)) :
    sh p (Wop q x y f) * (sh t Y * Z) = sh s Y * (sh p (Wop q x y f) * Z) := by
  have h1 := sh_Wop_comm_sh q p hfx hfy (sh (t - (p + (x + y))) Y)
  rw [sh_sh, sh_sh, show p + (x + y) + (t - (p + (x + y))) = t by omega,
    show p + (x + y - 2 * f) + (t - (p + (x + y))) = s by omega] at h1
  exact push_aux h1 Z

lemma wR_cupR (q : kˣ) {p x y f r s j : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y) ≤ r) (hs : s = r - 2 * f)
    (Z : Module.End k (ModelSpace k)) :
    sh p (Wop q x y f) * (nestCup q r j * Z) = nestCup q s j * (sh p (Wop q x y f) * Z) := by
  rw [nestCup_eq_sh q r, nestCup_eq_sh q s]; exact wR_sh q hfx hfy h hs _ Z

/-- **The fifth peel, on plain colours** (arms as variables, `2 e + c = x + y`; `Y` is the crossing). -/
theorem peel₄_step (q : kˣ) (A D G I1 I4 v1 v4 : ℕ) (Y : Module.End k (ModelSpace k)) {N : ℕ}
    (e1 : 2 * v1 + I1 = G + D) (e4 : 2 * v4 + I4 = G + A) (b1 : v1 ≤ G) (b1' : v1 ≤ D) (c4 : v4 ≤ G)
    (c4' : v4 ≤ A) (hd : ∀ t, t < N → chebD (loopVal q) t ≠ 0) (hN : G + I1 ≤ N) :
    nestCap q 0 A *
      sh A (nestCap q 0 A * nestCap q A D * nestCap q (A + D) G * sh (A + D + G) (Vop q G D v1) *
        sh (A + D + G) Y * sh (A + D) (Vop q G A v4)) *
      nestCup q 0 A * nestCup q (D + I4) (A + I1) =
    nestCap q 0 A * sh A (nestCap q 0 A * nestCap q A I1 * sh (A + I1) Y) * nestCup q 0 A *
      nestCup q (I1 + A) (A + I1) * (Wop q D G v1 * sh D (Vop q G A v4)) := by
  have hd1 : ∀ t, t < G → chebD (loopVal q) t ≠ 0 := fun t ht => hd t (by omega)
  have hd2 : ∀ t, t < G + I1 → chebD (loopVal q) t ≠ 0 := fun t ht => hd t (by omega)
  -- the bend of the top vertex of `1̂` into the dual vertex of the rung
  have B1 : ∀ Z : Module.End k (ModelSpace k), nestCap q (A + D + A) G * (sh (A + (A + D + G)) (Vop q G D v1) * Z) =
      sh (A + (A + D)) (Wop q G I1 (G - v1)) * Z := fun Z => by
    have := congrArg (sh (A + (A + D))) (nestCap_Vop_left (k := k) q b1 b1' hd1)
    rw [sh_mul, sh_nestCap, sh_sh, zero_add, show G + D - 2 * v1 = I1 by omega,
      show A + (A + D) + G = A + (A + D + G) by omega, show A + (A + D) = A + D + A by omega] at this
    rw [← mul_assoc, this, show A + D + A = A + (A + D) by omega]
  have B2 : ∀ Z : Module.End k (ModelSpace k), nestCap q (A + A) D * (sh (A + (A + D)) (Wop q G I1 (G - v1)) * Z) =
      nestCap q (A + A) I1 * (sh (A + A) (Wop q D G v1) * Z) := fun Z => by
    have := congrArg (sh (A + A))
      (nestCap_Wop_channel_left (k := k) q (x := G) (y := I1) (g := G - v1) (by omega) (by omega) hd2)
    rw [show G + I1 - 2 * (G - v1) = D by omega, show G - (G - v1) = v1 by omega, sh_mul, sh_mul, sh_nestCap,
      sh_nestCap, sh_sh] at this
    simp only [zero_add] at this
    rw [show A + A + D = A + (A + D) by omega] at this
    rw [← mul_assoc, this, mul_assoc]
  rw [← mul_one (nestCup q (D + I4) (A + I1)), ← mul_one (sh D (Vop q G A v4))]
  simp only [sh_mul, sh_sh, sh_nestCap, mul_assoc, zero_add]
  -- the bend, then the rung moves down past the crossing and the cups
  rw [B1, B2, wR_sh q (p := A + A) (x := D) (y := G) (f := v1) (t := A + (A + D + G)) (s := A + (A + I1)) b1' b1
      (by omega) (by omega) Y,
    vR_cupL q (p := A + (A + D)) (l := 0) (i := A) (s := D) (Nat.zero_le _) (by omega) (Vop q G A v4),
    vR_cupL q (p := A + A) (l := 0) (i := A) (s := 0) le_rfl (by omega) (Wop q D G v1),
    vR_cupR q (p := D) (r := D + I4) (j := A + I1) c4 c4' (by omega),
    wR_cupR q (p := 0) (x := D) (y := G) (f := v1) (r := D + I4 + 2 * v4) (s := I1 + A) (j := A + I1) b1' b1
      (by omega) (by omega), Lightlike.TemperleyLieb.sh_zero_left]

section peel

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The closure left after the five rungs**, on the inputs `(I 1, 012)`: the crossing of `012` with `I 1`, closed by
the caps and cups of the top part. -/
noncomputable def net15j₅Open₅ : Module.End k (ModelSpace k) :=
  nestCap (a ^ 2) 0 (J {0, 1, 2}) *
    sh (J {0, 1, 2}) (nestCap (a ^ 2) 0 (J {0, 1, 2}) * nestCap (a ^ 2) (J {0, 1, 2}) (I 1) *
      bandCross a (J {0, 1, 2} + I 1) (J {0, 1, 2}) (I 1)) *
    nestCup (a ^ 2) 0 (J {0, 1, 2}) * nestCup (a ^ 2) (I 1 + J {0, 1, 2}) (J {0, 1, 2} + I 1)

/-- **The fifth rung of the ladder** on the bands `(034, I 4)`: `V(023, 012)` splits `I 4`, then `W(034, 023)` merges
`034` with the rung into `I 1`. -/
noncomputable def net15jRung₄ : Module.End k (ModelSpace k) :=
  Wop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) *
    sh (J {0, 3, 4}) (Vop (a ^ 2) (J {0, 2, 3}) (J {0, 1, 2}) ((J {0, 1, 2} + J {0, 2, 3} - I 4) / 2))

/-- **The fifth peel**: `net15j₅Open₄ = net15j₅Open₅ · net15jRung₄`. -/
theorem net15j₅Open₄_peel₄
    (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    {N : ℕ} (hd : ∀ t, t < N → chebD (loopVal (a ^ 2)) t ≠ 0) (hN : J {0, 2, 3} + I 1 ≤ N) :
    (net15j₅Open₄ a J I : Module.End k (ModelSpace k)) = net15j₅Open₅ a J I * net15jRung₄ a J I := by
  obtain ⟨w1, w2, w3, w4⟩ := h1t; obtain ⟨x1, x2, x3, x4⟩ := h4t
  have hX : ∀ s, (bandCross a s (J {0, 1, 2}) (I 1) : Module.End k (ModelSpace k)) =
      sh s (bandCross a 0 (J {0, 1, 2}) (I 1)) := fun s => by unfold bandCross; exact (sh_bundleX a s _ _).symm
  have step := peel₄_step (k := k) (a ^ 2) (J {0, 1, 2}) (J {0, 3, 4}) (J {0, 2, 3}) (I 1) (I 4)
    ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) ((J {0, 1, 2} + J {0, 2, 3} - I 4) / 2)
    (bandCross a 0 (J {0, 1, 2}) (I 1)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd hN
  unfold net15j₅Open₄ net15j₅Open₅ net15j₅Top₄ net15jRung₄
  simp only []
  rw [hX (J {0, 1, 2} + J {0, 3, 4} + J {0, 2, 3}), hX (J {0, 1, 2} + I 1), step]

end peel

end Lightlike.TV
