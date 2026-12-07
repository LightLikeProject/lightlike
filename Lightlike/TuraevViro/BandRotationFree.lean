import Lightlike.TuraevViro.BandRotation
import Lightlike.TuraevViro.GlobalJoinSpherical

/-!
# Moving the first band of a closed word to the right end, with no projector

The rotation identity `closedVal_rot_band` holds for every state word `B` and costate word `T`, with no projector
absorbed by `T` and no condition on the quantum integers (`closedVal_rot_band_free`): the left closure of the opened
band `bandOpen` is its Markov trace by sphericality (`closedVal_left_eq_mtr_of_mem`), which holds for every element of
the Temperley–Lieb subalgebra on the band.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- **The first band of a closed word taken to the right end, with no projector**: for a state word `B` and a costate
word `T` on the slice of `A + s` strands, `closedVal (N*(0, A) sh_A T N(0, A) · rot A B) = closedVal (T B)`. -/
theorem closedVal_rot_band_free (q : kˣ) {A s : ℕ} {B T : Module.End k (ModelSpace k)}
    (hB : IsTLWord q 0 (A + s) B) (hT : IsTLWord q (A + s) 0 T) :
    closedVal (nestCap q 0 A * sh A T * nestCup q 0 A * rot q A B) = closedVal (T * B) := by
  rcases Nat.eq_zero_or_pos A with h0 | hpos
  · subst h0
    simp [rot, nestCap, nestCup, sh_zero_left]
  have hO : bandOpen q A T B ∈ CSub q (A - 1) := (isTLWord_bandOpen hB hT).mem_CSub
  have key := closedVal_left_eq_mtr_of_mem (k := k) q hpos hO
  rw [left_closure_bandOpen] at key
  rw [key, mtr, rot, bandOpen]
  simp only [mul_assoc]

end Lightlike.TV
