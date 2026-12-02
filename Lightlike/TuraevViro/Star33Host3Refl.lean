import Lightlike.TuraevViro.Star33CutClose
import Lightlike.TemperleyLieb.Reflection
import Lightlike.TuraevViro.Star33Opening

/-!
# The host at `3̂` as a word of generators, and its reflection

The parts of the host `net15jCut3` above and below its slot (`net15jCutTop3`, `net15jCutBot3`) are words of the
generators of `Reflection.lean` (`host3TopWord`, `host3BotWord`, `evalWord_host3TopWord`, `evalWord_host3BotWord`).
The closed host with the dumbbell `V_e W_e` of colour `e` in its slot is the reflection of the closed word with the
reflected parts and the reflected dumbbell, with no scalar (`closedVal_host3_refl`): the reflected bottom part is a
costate on the lower legs, the reflected top part a state on the upper legs, and the reflected dumbbell goes from the
upper legs to the lower legs.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

section words

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The generators of `net15jCutTop3`, the first applied last. -/
def host3TopWord : List Gen :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  [Gen.cap 0 f012, Gen.cap (2 * f012) f023, Gen.cap f012 f013, Gen.cap (f012 + f013) f034,
    Gen.V (f012 + 2 * f013 + 2 * f034) f012 f023 (arms f012 f023 (I 4)),
    Gen.V f012 f013 f034 (arms f013 f034 (I 2)),
    Gen.W (f012 + I 2 + f034 + f013) f013 f123 (arms f013 f123 (I 4)),
    Gen.W f012 f014 f134 (arms f014 f134 (I 2)),
    Gen.cup (f012 + f014 + f134 + f034) f013,
    Gen.X (f012 + f014 + f134) f123 f034, Gen.X (f012 + f014) f123 f134,
    Gen.cap 0 f024,
    Gen.V (2 * f024 + f012 + f014 + f123 + f134) f034 f023 (arms f034 f023 (I 1)),
    Gen.V (2 * f024 + f012 + f014) f123 f134 (arms f123 f134 (I 0)),
    Gen.W (f024 + (f024 + f012) + f014 + I 0) f234 f024 (arms f234 f024 (I 1)),
    Gen.W (f024 + (f024 + f012) + f014) f124 f234 (arms f124 f234 (I 0))]

/-- The generators of `net15jCutBot3`. -/
def host3BotWord : List Gen :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f014 := j 0 1 4; let f024 := j 0 2 4; let f124 := j 1 2 4; let f234 := j 2 3 4
  [Gen.cup (f024 + f124) f014, Gen.cup (f024 + 2 * f124) f234, Gen.cup f024 f124, Gen.cup 0 f024]

theorem evalWord_host3TopWord (a : kˣ) :
    evalWord (k := k) a (host3TopWord J I) = net15jCutTop3 a J I := by
  simp only [evalWord, host3TopWord, List.map, List.prod_cons, List.prod_nil, mul_one, Gen.eval, net15jCutTop3,
    bandCross, mul_assoc]

theorem evalWord_host3BotWord (a : kˣ) :
    evalWord (k := k) a (host3BotWord J) = net15jCutBot3 a J := by
  simp only [evalWord, host3BotWord, List.map, List.prod_cons, List.prod_nil, mul_one, Gen.eval, net15jCutBot3,
    mul_assoc]

end words

lemma wordRefl_wordRefl (L : List Gen) : wordRefl (wordRefl L) = L := by
  have h : ∀ g : Gen, g.refl.refl = g := fun g => by cases g <;> rfl
  simp [wordRefl, List.map_reverse, List.map_map, Function.comp_def, h]

lemma evalWord_append (a : kˣ) (L M : List Gen) :
    evalWord (k := k) a (L ++ M) = evalWord a L * evalWord a M := by
  simp [evalWord, List.prod_append]

lemma wordRefl_append (L M : List Gen) : wordRefl (L ++ M) = wordRefl M ++ wordRefl L := by
  simp [wordRefl, List.map_append, List.reverse_append]

/-- **The closed host at `3̂` with a dumbbell is the reflection of the closed reflected host**: with the reflected bottom
part above, the reflected dumbbell `V(124, 014) W(024, 012)` (from the upper legs to the lower legs) in the slot and the
reflected top part below, the closed value is that of the host with the dumbbell `V(024, 012) W(124, 014)`. -/
theorem closedVal_host3_refl (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) (e : ℕ)
    (he : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) e) (he' : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) e) :
    closedVal (evalWord (k := k) a (wordRefl (host3BotWord J)) *
        sh (J {0, 2, 4}) (Vop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - e) / 2) *
          Wop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - e) / 2)) *
        evalWord a (wordRefl (host3TopWord J I))) =
      closedVal (net15jCut3 a J I (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - e) / 2) *
        Wop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - e) / 2))) := by
  set D : List Gen := [Gen.V (J {0, 2, 4}) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - e) / 2),
    Gen.W (J {0, 2, 4}) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - e) / 2)] with hD
  have hDe : evalWord (k := k) a D = sh (J {0, 2, 4}) (Vop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4})
      ((J {1, 2, 4} + J {0, 1, 4} - e) / 2) * Wop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2})
        ((J {0, 2, 4} + J {0, 1, 2} - e) / 2)) := by
    simp [hD, evalWord, Gen.eval, sh_mul]
  have hDr : evalWord (k := k) a (wordRefl D) = sh (J {0, 2, 4}) (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2})
      ((J {0, 2, 4} + J {0, 1, 2} - e) / 2) * Wop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4})
        ((J {1, 2, 4} + J {0, 1, 4} - e) / 2)) := by
    simp [hD, wordRefl, Gen.refl, evalWord, Gen.eval, sh_mul]
  set L := wordRefl (host3BotWord J) ++ D ++ wordRefl (host3TopWord J I) with hL
  have hw : wordWt L = 0 := by
    obtain ⟨T4, T2, T4', T2', T1, T0, T3, T1', T0', T3'⟩ := hT
    have a1 := T4.arms.1; have a2 := T2.arms.1; have a3 := T4'.arms.1; have a4 := T2'.arms.1
    have a5 := T1.arms.1; have a6 := T0.arms.1; have a7 := T1'.arms.1; have a8 := T0'.arms.1
    have a9 := he.arms.1; have a10 := he'.arms.1
    simp only [hL, hD, wordWt, wordRefl, host3BotWord, host3TopWord, List.map_append, List.map_reverse,
      List.map, List.sum_append, List.sum_reverse, List.sum_cons, List.sum_nil, Gen.refl, Gen.wt]
    generalize (J {0, 1, 2} + J {0, 2, 3} - I 4) / 2 = b1 at *
    generalize (J {0, 1, 3} + J {0, 3, 4} - I 2) / 2 = b2 at *
    generalize (J {0, 1, 3} + J {1, 2, 3} - I 4) / 2 = b3 at *
    generalize (J {0, 1, 4} + J {1, 3, 4} - I 2) / 2 = b4 at *
    generalize (J {0, 3, 4} + J {0, 2, 3} - I 1) / 2 = b5 at *
    generalize (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2 = b6 at *
    generalize (J {2, 3, 4} + J {0, 2, 4} - I 1) / 2 = b7 at *
    generalize (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2 = b8 at *
    generalize (J {0, 2, 4} + J {0, 1, 2} - e) / 2 = b9 at *
    generalize (J {1, 2, 4} + J {0, 1, 4} - e) / 2 = b10 at *
    omega
  have h := closedVal_evalWord_refl (k := k) a hw
  rw [hL, wordRefl_append, wordRefl_append, wordRefl_wordRefl, wordRefl_wordRefl, evalWord_append, evalWord_append,
    evalWord_append, evalWord_append, hDr, hDe, evalWord_host3TopWord, evalWord_host3BotWord] at h
  rw [← h]
  simp only [net15jCut3, mul_assoc]

end Lightlike.TV
