import Lightlike.TuraevViro.Star33JoinBand

/-!
# The mirror symmetry of the joined word, from one identity of band words

`star33JoinBefore r c` is the gated closed value of the joined word of the 3-3 star before the move. Its mirror
symmetry `star33JoinBefore r (star33Mirror c) = star33JoinBefore r c` follows from a single identity of closed band
words: the joined band word `star33JBWord` and its mirror relabelling `star33JBWordMirror` have the same closed value at
every colouring with the boundary triads (`Star33JBWordsAgree`). That identity is the only step that compares two
drawings (drawing independence of the closed value, after the planar moves between the two words); everything else is
proved here, through the three cases of the gate:

* both gates hold: the two gated values are the closed values of the two band words (`star33JoinWord_eq_eval`,
  `star33JoinWord_mirror_eq_eval`), equal by the identity;
* exactly one gate holds: the word off its gate vanishes (`star33JoinWord_eq_zero`, at `c` or at `star33Mirror c`,
  with `star33BeforeBdry_mirror`), so by the identity the word on its gate vanishes too;
* neither holds: both values are `0`.
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- **The joined band word and its mirror have the same closed value** at the colouring `c`, `q = e^{-iπ/r}`. -/
def Star33JBWordsAgree (r : ℕ) (c : Finset (Fin 6) → ℕ) : Prop :=
  closedVal (BWord.eval (aHalf (-(Real.pi / r))) c star33JBWord) =
    closedVal (BWord.eval (aHalf (-(Real.pi / r))) c star33JBWordMirror)

/-- **The mirror symmetry of the joined word before the 3-3 move, from the band-word identity**: for every colouring
within the level, if the joined band word and its mirror relabelling have the same closed value whenever the
boundary triads hold, then `star33JoinBefore r (star33Mirror c) = star33JoinBefore r c`. -/
theorem star33JoinBefore_mirror_of_map (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hmap : star33BeforeBdry r c → Star33JBWordsAgree r c) :
    star33JoinBefore r (star33Mirror c) = star33JoinBefore r c := by
  unfold star33JoinBefore
  by_cases hr : 2 ≤ r
  swap
  · simp only [hr, false_and, ite_false]
  by_cases hA : star33JoinAdm r c <;> by_cases hAm : star33JoinAdm r (star33Mirror c)
  · have hB := star33BeforeBdry_of_joinAdm hA
    simp only [hr, hA, hAm, and_self, ite_true]
    rw [star33JoinWord_mirror_eq_eval hr c hc hB, star33JoinWord_eq_eval hr c hc hB, hmap hB]
  · have hB := star33BeforeBdry_of_joinAdm hA
    have h0 := star33JoinWord_eq_zero r (star33Mirror c) (star33Mirror_le hc)
      ((star33BeforeBdry_mirror r c).2 hB) hAm
    simp only [hr, hA, hAm, and_self, and_false, ite_true, ite_false]
    rw [star33JoinWord_eq_eval hr c hc hB, hmap hB, ← star33JoinWord_mirror_eq_eval hr c hc hB, h0]
  · have hB := (star33BeforeBdry_mirror r c).1 (star33BeforeBdry_of_joinAdm hAm)
    have h0 := star33JoinWord_eq_zero r c hc hB hA
    simp only [hr, hA, hAm, and_self, and_false, ite_true, ite_false]
    rw [star33JoinWord_mirror_eq_eval hr c hc hB, ← hmap hB, ← star33JoinWord_eq_eval hr c hc hB, h0]
  · simp only [hr, hA, hAm, and_false, ite_false]

end Lightlike.TV
