import Lightlike.TuraevViro.Star33Glued012
import Lightlike.TuraevViro.Star33CutClose

/-!
# Closing the host cut at `3̂` and `4̂`

The host `net15jCut34` with both dumbbells of `3̂` and `4̂` cut out (`Star33Glued012.lean`) closes exactly: with the
dumbbell of `4̂` in its slot, the part above the cap of `024` is the part of the host at `3̂` above it (the bottom vertex
of `4̂` is carried past the top vertex of `2̂`, a far commutation, `net15jCutTop4_dumbbell`), so the host is the host at
`3̂` (`net15jCut34_dumbbell4`), and with the dumbbell of `3̂` as well it is the 15j network with `I 4` and `I 3` the
colours of the two dumbbells (`net15jCut34_Vop_mul_Wop`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

section close34

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The top of the host at `4̂` with its dumbbell is the top of the host at `3̂`**, above the cap of `024`. -/
theorem net15jCutTop4_dumbbell (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2)) :
    (net15jCutTop4 a J * sh (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4})
        (Vop (a ^ 2) (J {0, 1, 2}) (J {0, 2, 3}) ((J {0, 1, 2} + J {0, 2, 3} - I 4) / 2) *
          Wop (a ^ 2) (J {0, 1, 3}) (J {1, 2, 3}) ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2)) *
        net15jCutMid4 a J I : Module.End k (ModelSpace k)) =
      nestCap (a ^ 2) 0 (J {0, 1, 2}) * sh (J {0, 1, 2}) (net15jCutTop3Up a J I) := by
  obtain ⟨t1, t2, t3, t4⟩ := h2t
  set g := (J {0, 1, 3} + J {0, 3, 4} - I 2) / 2 with hg
  have hcomm : ∀ Y : Module.End k (ModelSpace k),
      sh (J {0, 1, 2}) (Vop (a ^ 2) (J {0, 1, 3}) (J {0, 3, 4}) g) *
        sh (J {0, 1, 2} + I 2 + J {0, 3, 4} + J {0, 1, 3}) Y =
      sh (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4}) Y *
        sh (J {0, 1, 2}) (Vop (a ^ 2) (J {0, 1, 3}) (J {0, 3, 4}) g) := fun Y => by
    have h := Vop_comm_sh (a ^ 2) (a := J {0, 1, 3}) (b := J {0, 3, 4}) (e := g) (by omega) (by omega)
      (sh (J {0, 3, 4} + J {0, 1, 3}) Y)
    have h' := congrArg (sh (J {0, 1, 2})) h
    rw [sh_mul, sh_mul, sh_sh, sh_sh, sh_sh, sh_sh] at h'
    rw [show J {0, 1, 2} + I 2 + J {0, 3, 4} + J {0, 1, 3} =
        J {0, 1, 2} + (J {0, 1, 3} + J {0, 3, 4} - 2 * g) + (J {0, 3, 4} + J {0, 1, 3}) by omega,
      show J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} =
        J {0, 1, 2} + (J {0, 1, 3} + J {0, 3, 4}) + (J {0, 3, 4} + J {0, 1, 3}) by omega]
    exact h'
  have shX : ∀ p s m n : ℕ, sh p (bundleX (a : k) (eA a) s m n) = bundleX (a : k) (eA a) (s + p) m n :=
    fun p s m n => by rw [← sh_bundleX a s m n, sh_sh, ← sh_bundleX a (s + p) m n, add_comm]
  unfold net15jCutTop4 net15jCutMid4 net15jCutTop3Up
  simp only []
  rw [sh_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (sh (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4}) (Wop _ _ _ _)) (sh (J {0, 1, 2}) _),
    ← hcomm]
  simp only [sh_mul, sh_sh, sh_nestCap, sh_nestCup, bandCross, shX, mul_assoc, hg]
  simp only [two_mul, zero_add, add_comm, add_left_comm, add_assoc]

/-- **With the dumbbell of `4̂` in its slot, the host cut at `3̂` and `4̂` is the host at `3̂`.** -/
theorem net15jCut34_dumbbell4 (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2)) (X : Module.End k (ModelSpace k)) :
    (net15jCut34 a J I X
        (Vop (a ^ 2) (J {0, 1, 2}) (J {0, 2, 3}) ((J {0, 1, 2} + J {0, 2, 3} - I 4) / 2) *
          Wop (a ^ 2) (J {0, 1, 3}) (J {1, 2, 3}) ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2)) :
      Module.End k (ModelSpace k)) = net15jCut3 a J I X := by
  have h := net15jCutTop4_dumbbell (k := k) a J I h2t
  unfold net15jCut34 net15jCut3
  rw [net15jCutTop3_eq, ← h]

/-- **With the channel idempotents of colours `e₃`, `e₄` in its slots, the host cut at `3̂` and `4̂` is the 15j network
with `I 3 = e₃` and `I 4 = e₄`.** -/
theorem net15jCut34_Vop_mul_Wop (e₃ e₄ : ℕ) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) e₃)
    (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2)) :
    (net15jCut34 a J I
        (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - e₃) / 2) *
          Wop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - e₃) / 2))
        (Vop (a ^ 2) (J {0, 1, 2}) (J {0, 2, 3}) ((J {0, 1, 2} + J {0, 2, 3} - e₄) / 2) *
          Wop (a ^ 2) (J {0, 1, 3}) (J {1, 2, 3}) ((J {0, 1, 3} + J {1, 2, 3} - e₄) / 2)) :
      Module.End k (ModelSpace k)) = net15j a J (Function.update (Function.update I 4 e₄) 3 e₃) := by
  have h2t' : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (Function.update I 4 e₄ 2) := by
    rwa [Function.update_of_ne (by decide)]
  have h := net15jCut34_dumbbell4 (k := k) a J (Function.update I 4 e₄) h2t'
    (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - e₃) / 2) *
      Wop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - e₃) / 2))
  rw [Function.update_self] at h
  rw [← net15jCut3_Vop_mul_Wop a J (Function.update I 4 e₄) e₃ h3t, ← h]
  rfl

end close34

end Lightlike.TV
