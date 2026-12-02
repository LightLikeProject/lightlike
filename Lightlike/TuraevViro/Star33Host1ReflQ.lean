import Lightlike.TuraevViro.Star33Host3ReflQ

/-!
# The host at `1̂` of the 15j network with another crossing coefficient, and its reflection

The generators of the parts of the host at `1̂` above and below the cut (`host1TopWord`, `host1BotWord`). The 15j network
`net15jQ (a²) c` with crossing coefficient `c` is the top word evaluated with that coefficient, the dumbbell of `1̂` in
the cut at `024 + I3 + 014 + I0`, and the bottom word (`net15jQ_eq_host1Q`): the top vertex of `1̂` is carried past the
top vertices of `0̂` and `3̂` by far commutations, which do not see the crossings. With the reflection of words of any
coefficient of a Temperley–Lieb family (`closedVal_evalWordQ_refl`) the closed host with a dumbbell is the reflection
of the closed reflected host (`closedVal_host1Q_refl`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

section words

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The generators of the part of the host at `1̂` above the cut, the first applied last. -/
def host1TopWord : List Gen :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f134 := j 1 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  [Gen.cap 0 f012, Gen.cap (2 * f012) f023, Gen.cap f012 f013, Gen.cap (f012 + f013) f034,
    Gen.V (f012 + 2 * f013 + 2 * f034) f012 f023 (arms f012 f023 (I 4)),
    Gen.V f012 f013 f034 (arms f013 f034 (I 2)),
    Gen.W (f012 + I 2 + f034 + f013) f013 f123 (arms f013 f123 (I 4)),
    Gen.W f012 f014 f134 (arms f014 f134 (I 2)),
    Gen.cup (f012 + f014 + f134 + f034) f013,
    Gen.X (f012 + f014 + f134) f123 f034, Gen.X (f012 + f014) f123 f134,
    Gen.cap 0 f024,
    Gen.V (2 * f024 + f012 + f014) f123 f134 (arms f123 f134 (I 0)),
    Gen.V f024 f024 f012 (arms f024 f012 (I 3))]

/-- The generators of the part of the host at `1̂` below the cut. -/
def host1BotWord : List Gen :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f014 := j 0 1 4; let f024 := j 0 2 4; let f124 := j 1 2 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  [Gen.W (f024 + I 3 + f014) f124 f234 (arms f124 f234 (I 0)), Gen.W f024 f124 f014 (arms f124 f014 (I 3)),
    Gen.cup (f024 + f124) f014, Gen.cup (f024 + 2 * f124) f234, Gen.cup f024 f124, Gen.cup 0 f024]

end words

section close1Q

variable (a : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The 15j network with crossing coefficient `c` is its host at `1̂` with the dumbbell of `1̂` in the cut.** -/
theorem net15jQ_eq_host1Q (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0))
    (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3)) :
    (net15jQ (a ^ 2) c J I : Module.End k (ModelSpace k)) = evalWordQ a c (host1TopWord J I) *
      sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0)
        (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) *
          Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2)) *
      evalWordQ a c (host1BotWord J I) := by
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
  unfold net15jQ
  simp only [evalWordQ, host1TopWord, host1BotWord, List.map, List.prod_cons, List.prod_nil, mul_one, Gen.evalQ]
  rw [sh_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (sh _ V1) (sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4}) _), c0, mul_assoc,
    ← mul_assoc (sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + I 0) V1) (sh (J {0, 2, 4}) _), c3]
  simp only [mul_assoc]
  rfl

/-- **With the channel idempotent of colour `e` in its cut, the host at `1̂` is the 15j network with `I 1 = e`**, for
any crossing coefficient. -/
theorem host1Q_Vop_mul_Wop (e : ℕ) (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0))
    (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3)) :
    (evalWordQ a c (host1TopWord J I) *
      sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0)
        (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - e) / 2) *
          Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - e) / 2)) *
      evalWordQ a c (host1BotWord J I) : Module.End k (ModelSpace k)) =
      net15jQ (a ^ 2) c J (Function.update I 1 e) := by
  have h0t' : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (Function.update I 1 e 0) := by
    rwa [Function.update_of_ne (by decide)]
  have h3t' : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (Function.update I 1 e 3) := by
    rwa [Function.update_of_ne (by decide)]
  rw [net15jQ_eq_host1Q a c J (Function.update I 1 e) h0t' h3t', Function.update_self,
    Function.update_of_ne (show (0 : Fin 5) ≠ 1 by decide), Function.update_of_ne (show (3 : Fin 5) ≠ 1 by decide)]
  rfl

end close1Q

/-- **The closed host at `1̂` with a dumbbell is the reflection of the closed reflected host**, for any crossing
coefficient of a Temperley–Lieb family: with the reflected bottom part above, the reflected dumbbell
`V(234, 024) W(034, 023)` in the slot and the reflected top part below, the closed value is that of the host with the
dumbbell `V(034, 023) W(234, 024)`. -/
theorem closedVal_host1Q_refl (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) (e : ℕ)
    (he : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) e) (he' : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) e) :
    closedVal (evalWordQ (k := k) a c (wordRefl (host1BotWord J I)) *
        sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0)
          (Vop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - e) / 2) *
            Wop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - e) / 2)) *
        evalWordQ a c (wordRefl (host1TopWord J I))) =
      closedVal (evalWordQ a c (host1TopWord J I) *
        sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0)
          (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - e) / 2) *
            Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - e) / 2)) *
        evalWordQ a c (host1BotWord J I) : Module.End k (ModelSpace k)) := by
  set s := J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 with hs
  set D : List Gen := [Gen.V s (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - e) / 2),
    Gen.W s (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - e) / 2)] with hD
  have hDe : evalWordQ (k := k) a c D = sh s (Vop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4})
      ((J {2, 3, 4} + J {0, 2, 4} - e) / 2) * Wop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3})
        ((J {0, 3, 4} + J {0, 2, 3} - e) / 2)) := by
    simp [hD, evalWordQ, Gen.evalQ, sh_mul]
  have hDr : evalWordQ (k := k) a c (wordRefl D) = sh s (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3})
      ((J {0, 3, 4} + J {0, 2, 3} - e) / 2) * Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4})
        ((J {2, 3, 4} + J {0, 2, 4} - e) / 2)) := by
    simp [hD, wordRefl, Gen.refl, evalWordQ, Gen.evalQ, sh_mul]
  set L := wordRefl (host1BotWord J I) ++ D ++ wordRefl (host1TopWord J I) with hL
  have hw : wordWt L = 0 := by
    obtain ⟨T4, T2, T4', T2', _, T0, T3, _, T0', T3'⟩ := hT
    have a1 := T4.arms.1; have a2 := T2.arms.1; have a3 := T4'.arms.1; have a4 := T2'.arms.1
    have a6 := T0.arms.1; have a7 := T3.arms.1; have a8 := T0'.arms.1; have a5 := T3'.arms.1
    have a9 := he.arms.1; have a10 := he'.arms.1
    simp only [hL, hD, wordWt, wordRefl, host1BotWord, host1TopWord, List.map_append, List.map_reverse,
      List.map, List.sum_append, List.sum_reverse, List.sum_cons, List.sum_nil, Gen.refl, Gen.wt]
    generalize (J {0, 1, 2} + J {0, 2, 3} - I 4) / 2 = b1 at *
    generalize (J {0, 1, 3} + J {0, 3, 4} - I 2) / 2 = b2 at *
    generalize (J {0, 1, 3} + J {1, 2, 3} - I 4) / 2 = b3 at *
    generalize (J {0, 1, 4} + J {1, 3, 4} - I 2) / 2 = b4 at *
    generalize (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2 = b6 at *
    generalize (J {0, 2, 4} + J {0, 1, 2} - I 3) / 2 = b5 at *
    generalize (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2 = b8 at *
    generalize (J {1, 2, 4} + J {0, 1, 4} - I 3) / 2 = b7 at *
    generalize (J {0, 3, 4} + J {0, 2, 3} - e) / 2 = b9 at *
    generalize (J {2, 3, 4} + J {0, 2, 4} - e) / 2 = b10 at *
    omega
  have h := closedVal_evalWordQ_refl (k := k) a hTL hw
  rw [hL, wordRefl_append, wordRefl_append, wordRefl_wordRefl, wordRefl_wordRefl, evalWordQ_append,
    evalWordQ_append, evalWordQ_append, evalWordQ_append, hDr, hDe] at h
  rw [← h]
  simp only [mul_assoc]

end Lightlike.TV
