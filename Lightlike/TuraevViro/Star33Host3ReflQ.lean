import Lightlike.TuraevViro.Star33Host3Refl
import Lightlike.TuraevViro.Star33CutClose
import Lightlike.TuraevViro.ModelFlip
import Lightlike.TemperleyLieb.ReflectionQ

/-!
# The host at `3̂` of the 15j network with another crossing coefficient

The 15j network `net15jQ (a²) c` at `q = a²` with the crossings of coefficient `c` (`c = a⁻¹`: all crossings
inverted) is the word `host3TopWord` evaluated with that coefficient, the dumbbell of `3̂`, and `host3BotWord`
(`net15jQ_eq_host3Q`): the moves are far commutations of vertices and do not see the crossings. With the reflection of
words of any coefficient of a Temperley–Lieb family (`closedVal_evalWordQ_refl`) the closed host with a dumbbell is the
reflection of the closed reflected host (`closedVal_host3Q_refl`), as for `net15j` (`closedVal_host3_refl`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

section close3Q

variable (a : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The 15j network with crossing coefficient `c` is its host at `3̂` with the dumbbell of `3̂` in the cut.** -/
theorem net15jQ_eq_host3Q (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3)) :
    (net15jQ (a ^ 2) c J I : Module.End k (ModelSpace k)) = evalWordQ a c (host3TopWord J I) *
      sh (J {0, 2, 4}) (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2) *
        Wop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2)) *
      evalWordQ a c (host3BotWord J) := by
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
  unfold net15jQ
  simp only [evalWordQ, host3TopWord, host3BotWord, List.map, List.prod_cons, List.prod_nil, mul_one, Gen.evalQ]
  rw [sh_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (sh (J {0, 2, 4}) _) (sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) _), c1, mul_assoc,
    ← mul_assoc (sh (J {0, 2, 4}) _) (sh (J {0, 2, 4} + I 3 + J {0, 1, 4}) _), c0]
  simp only [mul_assoc, hg]
  rfl


/-- **With the channel idempotent of colour `e` in its cut, the host at `3̂` is the 15j network with `I 3 = e`**, for
any crossing coefficient. -/
theorem host3Q_Vop_mul_Wop (e : ℕ) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) e) :
    (evalWordQ a c (host3TopWord J I) *
      sh (J {0, 2, 4}) (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - e) / 2) *
        Wop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - e) / 2)) *
      evalWordQ a c (host3BotWord J) : Module.End k (ModelSpace k)) = net15jQ (a ^ 2) c J (Function.update I 3 e) := by
  have h3t' : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (Function.update I 3 e 3) := by rwa [Function.update_self]
  rw [net15jQ_eq_host3Q a c J (Function.update I 3 e) h3t', Function.update_self]
  rfl

end close3Q

lemma evalWordQ_append (a : kˣ) (c : k) (L M : List Gen) :
    evalWordQ (k := k) a c (L ++ M) = evalWordQ a c L * evalWordQ a c M := by
  simp [evalWordQ, List.prod_append]

/-- **The closed host at `3̂` with a dumbbell is the reflection of the closed reflected host**: with the reflected bottom
part above, the reflected dumbbell `V(124, 014) W(024, 012)` (from the upper legs to the lower legs) in the slot and the
reflected top part below, the closed value is that of the host with the dumbbell `V(024, 012) W(124, 014)`. -/
theorem closedVal_host3Q_refl (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) (e : ℕ)
    (he : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) e) (he' : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) e) :
    closedVal (evalWordQ (k := k) a c (wordRefl (host3BotWord J)) *
        sh (J {0, 2, 4}) (Vop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - e) / 2) *
          Wop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - e) / 2)) *
        evalWordQ a c (wordRefl (host3TopWord J I))) =
      closedVal (evalWordQ a c (host3TopWord J I) *
        sh (J {0, 2, 4}) (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - e) / 2) *
          Wop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - e) / 2)) *
        evalWordQ a c (host3BotWord J) : Module.End k (ModelSpace k)) := by
  set D : List Gen := [Gen.V (J {0, 2, 4}) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - e) / 2),
    Gen.W (J {0, 2, 4}) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - e) / 2)] with hD
  have hDe : evalWordQ (k := k) a c D = sh (J {0, 2, 4}) (Vop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4})
      ((J {1, 2, 4} + J {0, 1, 4} - e) / 2) * Wop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2})
        ((J {0, 2, 4} + J {0, 1, 2} - e) / 2)) := by
    simp [hD, evalWordQ, Gen.evalQ, sh_mul]
  have hDr : evalWordQ (k := k) a c (wordRefl D) = sh (J {0, 2, 4}) (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2})
      ((J {0, 2, 4} + J {0, 1, 2} - e) / 2) * Wop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4})
        ((J {1, 2, 4} + J {0, 1, 4} - e) / 2)) := by
    simp [hD, wordRefl, Gen.refl, evalWordQ, Gen.evalQ, sh_mul]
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
  have h := closedVal_evalWordQ_refl (k := k) a hTL hw
  rw [hL, wordRefl_append, wordRefl_append, wordRefl_wordRefl, wordRefl_wordRefl, evalWordQ_append, evalWordQ_append,
    evalWordQ_append, evalWordQ_append, hDr, hDe] at h
  rw [← h]
  simp only [mul_assoc]

end Lightlike.TV
