import Lightlike.TuraevViro.Star33Cut
import Lightlike.TemperleyLieb.ShiftComm
import Lightlike.TuraevViro.CraneYetterNet15jMove

/-!
# Closing the host cuts with a channel idempotent

The hosts `net15jCut3`, `net15jCut1`, `net15jCut0` of `Star33Cut.lean` are the 15j network with the dumbbell of one
tetrahedron cut out; to put the cut where an operator can be inserted, a top vertex was moved past bottom vertices of
other tetrahedra. Each move is a far commutation (`Vop_comm_sh`, `sh_Vop_comm_sh`), so with the dumbbell `V_e W_e` of
colour `e` back in the cut the host is the 15j network with that tetrahedron coloured `e` (`net15jCut3_Vop_mul_Wop`,
`net15jCut1_Vop_mul_Wop`, `net15jCut0_Vop_mul_Wop`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- **A shifted vertex carries a translate of the tail through**: `Vop_comm_sh` at the position `p`, with a tail `s`. -/
theorem sh_Vop_comm_sh (q : kˣ) {p a b e s : ℕ} (hea : e ≤ a) (heb : e ≤ b) (Y : Module.End k (ModelSpace k)) :
    sh p (Vop q a b e) * sh (p + (a + b - 2 * e) + s) Y = sh (p + (a + b) + s) Y * sh p (Vop q a b e) := by
  have h := congrArg (sh p) (Vop_comm_sh q (a := a) (b := b) (e := e) hea heb (sh s Y))
  rw [sh_mul, sh_mul, sh_sh, sh_sh, sh_sh, sh_sh] at h
  exact h

section close3

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The 15j network is its host at `3̂` with the dumbbell of `3̂` in the cut**: the top vertex of `3̂` carries the
bottom vertices of `1̂` and `0̂` through. -/
theorem net15j_eq_net15jCut3 (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3)) :
    (net15j a J I : Module.End k (ModelSpace k)) = net15jCut3 a J I
      (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2) *
        Wop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2)) := by
  obtain ⟨t1, t2, t3, t4⟩ := h3t
  set g := (J {0, 2, 4} + J {0, 1, 2} - I 3) / 2 with hg
  have hcomm : ∀ (s : ℕ) (Y : Module.End k (ModelSpace k)),
      sh (J {0, 2, 4}) (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) g) * sh (J {0, 2, 4} + I 3 + s) Y =
      sh (J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2}) + s) Y *
        sh (J {0, 2, 4}) (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) g) :=
    fun s Y => by
    have h := Vop_comm_sh (a ^ 2) (a := J {0, 2, 4}) (b := J {0, 1, 2}) (e := g) (by omega) (by omega) (sh s Y)
    have h' := congrArg (sh (J {0, 2, 4})) h
    rw [sh_mul, sh_mul, sh_sh, sh_sh, sh_sh, sh_sh] at h'
    rw [show J {0, 2, 4} + I 3 + s = J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2} - 2 * g) + s by omega]
    exact h'
  have c1 := hcomm (J {0, 1, 4} + I 0)
    (Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2))
  have c0 := hcomm (J {0, 1, 4}) (Wop (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2))
  rw [show J {0, 2, 4} + I 3 + (J {0, 1, 4} + I 0) = J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 by ring,
    show J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2}) + (J {0, 1, 4} + I 0) =
      J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2}) + J {0, 1, 4} + I 0 by ring] at c1
  unfold net15j net15jCut3 net15jCutTop3 net15jCutBot3
  simp only []
  rw [sh_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (sh (J {0, 2, 4}) _) (sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) _), c1, mul_assoc,
    ← mul_assoc (sh (J {0, 2, 4}) _) (sh (J {0, 2, 4} + I 3 + J {0, 1, 4}) _), c0]
  simp only [mul_assoc, hg]

/-- **With the channel idempotent of colour `e` in its cut, the host at `3̂` is the 15j network with `I 3 = e`.** -/
theorem net15jCut3_Vop_mul_Wop (e : ℕ) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) e) :
    (net15jCut3 a J I (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - e) / 2) *
        Wop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - e) / 2)) :
      Module.End k (ModelSpace k)) = net15j a J (Function.update I 3 e) := by
  have h3t' : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (Function.update I 3 e 3) := by rwa [Function.update_self]
  rw [net15j_eq_net15jCut3 a J (Function.update I 3 e) h3t', Function.update_self]
  rfl

end close3

section close10

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The 15j network is its host at `1̂` with the dumbbell of `1̂` in the cut**: the top vertex of `1̂` is carried past
the top vertices of `0̂` and `3̂`. -/
theorem net15j_eq_net15jCut1 (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0))
    (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3)) :
    (net15j a J I : Module.End k (ModelSpace k)) = net15jCut1 a J I
      (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) *
        Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2)) := by
  have e0 := h0t.1; have e0' := h0t.2.1; have e0'' := h0t.2.2.1; have e0p := h0t.2.2.2
  have e3 := h3t.1; have e3' := h3t.2.1; have e3'' := h3t.2.2.1; have e3p := h3t.2.2.2
  set V1 := Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) with hV1
  have c0 : sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4}) V1 *
      sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4})
        (Vop (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2)) =
      sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4})
        (Vop (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2)) *
      sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + I 0) V1 := by
    have h := sh_Vop_comm_sh (a ^ 2) (p := 2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4}) (a := J {1, 2, 3})
      (b := J {1, 3, 4}) (e := (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) (s := 0) (by omega) (by omega) V1
    rw [show 2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4} - 2 * ((J {1, 2, 3} +
        J {1, 3, 4} - I 0) / 2)) + 0 = 2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + I 0 by omega,
      show 2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) + 0 =
        2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} by omega] at h
    exact h.symm
  have c3 : sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + I 0) V1 *
      sh (J {0, 2, 4}) (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2)) =
      sh (J {0, 2, 4}) (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2)) *
      sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) V1 := by
    have h := sh_Vop_comm_sh (a ^ 2) (p := J {0, 2, 4}) (a := J {0, 2, 4}) (b := J {0, 1, 2})
      (e := (J {0, 2, 4} + J {0, 1, 2} - I 3) / 2) (s := J {0, 1, 4} + I 0) (by omega) (by omega) V1
    rw [show J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2} - 2 * ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2)) +
        (J {0, 1, 4} + I 0) = J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 by omega,
      show J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2}) + (J {0, 1, 4} + I 0) =
        2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + I 0 by omega] at h
    exact h.symm
  unfold net15j net15jCut1 net15jCutTop1 net15jCutBot1
  simp only []
  rw [sh_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (sh _ V1) (sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4}) _), c0, mul_assoc,
    ← mul_assoc (sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + I 0) V1) (sh (J {0, 2, 4}) _), c3]
  simp only [mul_assoc]

/-- **With the channel idempotent of colour `e` in its cut, the host at `1̂` is the 15j network with `I 1 = e`.** -/
theorem net15jCut1_Vop_mul_Wop (e : ℕ) (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0))
    (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3)) :
    (net15jCut1 a J I (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - e) / 2) *
        Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - e) / 2)) :
      Module.End k (ModelSpace k)) = net15j a J (Function.update I 1 e) := by
  have h0t' : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (Function.update I 1 e 0) := by
    rwa [Function.update_of_ne (by decide)]
  have h3t' : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (Function.update I 1 e 3) := by
    rwa [Function.update_of_ne (by decide)]
  rw [net15j_eq_net15jCut1 a J (Function.update I 1 e) h0t' h3t', Function.update_self]
  rfl

/-- **The 15j network is its host at `0̂` with the dumbbell of `0̂` in the cut**: the top vertex of `0̂` is carried past
the top vertex of `3̂` and the bottom vertex of `1̂`. -/
theorem net15j_eq_net15jCut0 (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0))
    (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3)) :
    (net15j a J I : Module.End k (ModelSpace k)) = net15jCut0 a J I
      (Vop (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) *
        Wop (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) := by
  have e0 := h0t.1; have e0' := h0t.2.1; have e0'' := h0t.2.2.1; have e0p := h0t.2.2.2
  have e3 := h3t.1; have e3' := h3t.2.1; have e3'' := h3t.2.2.1; have e3p := h3t.2.2.2
  set V0 := Vop (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) with hV0
  have c3 : sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4}) V0 *
      sh (J {0, 2, 4}) (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2)) =
      sh (J {0, 2, 4}) (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2)) *
      sh (J {0, 2, 4} + I 3 + J {0, 1, 4}) V0 := by
    have h := sh_Vop_comm_sh (a ^ 2) (p := J {0, 2, 4}) (a := J {0, 2, 4}) (b := J {0, 1, 2})
      (e := (J {0, 2, 4} + J {0, 1, 2} - I 3) / 2) (s := J {0, 1, 4}) (by omega) (by omega) V0
    rw [show J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2} - 2 * ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2)) +
        J {0, 1, 4} = J {0, 2, 4} + I 3 + J {0, 1, 4} by omega,
      show J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2}) + J {0, 1, 4} =
        2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} by omega] at h
    exact h.symm
  have c1 : sh (J {0, 2, 4} + I 3 + J {0, 1, 4}) V0 *
      sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0)
        (Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2)) =
      sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}))
        (Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2)) *
      sh (J {0, 2, 4} + I 3 + J {0, 1, 4}) V0 := by
    have h := sh_Vop_comm_sh (a ^ 2) (p := J {0, 2, 4} + I 3 + J {0, 1, 4}) (a := J {1, 2, 3}) (b := J {1, 3, 4})
      (e := (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) (s := 0) (by omega) (by omega)
      (Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2))
    rw [show J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4} - 2 * ((J {1, 2, 3} + J {1, 3, 4} -
        I 0) / 2)) + 0 = J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 by omega, Nat.add_zero] at h
    exact h
  unfold net15j net15jCut0 net15jCutTop0 net15jCutBot0
  simp only []
  rw [sh_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4}) V0) (sh (J {0, 2, 4}) _), c3, mul_assoc,
    ← mul_assoc (sh (J {0, 2, 4} + I 3 + J {0, 1, 4}) V0) (sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) _), c1]
  simp only [mul_assoc]

/-- **With the channel idempotent of colour `e` in its cut, the host at `0̂` is the 15j network with `I 0 = e`.** -/
theorem net15jCut0_Vop_mul_Wop (e : ℕ) (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) e)
    (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3)) :
    (net15jCut0 a J I (Vop (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) ((J {1, 2, 3} + J {1, 3, 4} - e) / 2) *
        Wop (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - e) / 2)) :
      Module.End k (ModelSpace k)) = net15j a J (Function.update I 0 e) := by
  have h0t' : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (Function.update I 0 e 0) := by rwa [Function.update_self]
  have h3t' : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (Function.update I 0 e 3) := by
    rwa [Function.update_of_ne (by decide)]
  rw [net15j_eq_net15jCut0 a J (Function.update I 0 e) h0t' h3t', Function.update_self]
  rfl

end close10

end Lightlike.TV
