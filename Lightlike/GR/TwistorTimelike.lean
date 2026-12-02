import Lightlike.GR.ComplexMinkowski
import Lightlike.Spacetime.Minkowski

/-!
# Timelike-separated points give skew twistor lines

For real points `a, b` of Minkowski space, embedded in complexified Minkowski space `ℂ⁴`, the complex Minkowski form
of the separation is minus its squared Minkowski length in the library's signature (`qC_ofReal`: `qC v = −η(v, v)`,
since `qC` has signature `(+, −, −, −)` and `η` has `(−, +, +, +)`). So a timelike separation, `η(a − b, a − b) < 0`,
is not null, and by `twistorLine_inf_ne_bot_iff` the twistor lines of `a` and `b` do not meet: they are skew lines of
`CP³` (`twistorLine_inf_eq_bot_of_timelike`). Wrong-input control: a null separation gives lines that meet
(`twistorLine_inf_ne_bot_of_null`), for example `a − b = (1, 1, 0, 0)` (`twistorLine_meet_null_example`).
-/

open Complex

noncomputable section

namespace Lightlike

/-- **The complex Minkowski form of a real vector** is minus its squared Minkowski length: `qC v = −η(v, v)`. -/
theorem qC_ofReal (v : Fin 4 → ℝ) : qC (fun i => (v i : ℂ)) = ((-mSq v : ℝ) : ℂ) := by
  simp only [qC, mSq, minkowskiForm_apply, Fin.sum_univ_four, etaDiag]
  push_cast
  norm_num
  ring

/-- The complexification of a difference is the difference of the complexifications. -/
lemma ofReal_sub_fun (a b : Fin 4 → ℝ) :
    (fun i => (a i : ℂ)) - (fun i => (b i : ℂ)) = fun i => ((a - b) i : ℂ) := by
  funext i; simp

/-- **Timelike-separated points give skew lines**: for real points `a, b` with `η(a − b, a − b) < 0`, the twistor
lines of `a` and `b` (as points of complexified Minkowski space) do not meet. -/
theorem twistorLine_inf_eq_bot_of_timelike (a b : Fin 4 → ℝ) (h : mSq (a - b) < 0) :
    twistorLine (fun i => (a i : ℂ)) ⊓ twistorLine (fun i => (b i : ℂ)) = ⊥ := by
  by_contra hne
  have h0 := (twistorLine_inf_ne_bot_iff _ _).1 hne
  rw [ofReal_sub_fun, qC_ofReal] at h0
  have h1 : -mSq (a - b) = 0 := by exact_mod_cast h0
  linarith

/-- **Wrong-input control**: for real points with a null separation, `η(a − b, a − b) = 0`, the twistor lines meet. -/
theorem twistorLine_inf_ne_bot_of_null (a b : Fin 4 → ℝ) (h : mSq (a - b) = 0) :
    twistorLine (fun i => (a i : ℂ)) ⊓ twistorLine (fun i => (b i : ℂ)) ≠ ⊥ := by
  rw [twistorLine_inf_ne_bot_iff, ofReal_sub_fun, qC_ofReal, h]
  simp

/-- The lines of `0` and of the null point `(1, 1, 0, 0)` meet. -/
theorem twistorLine_meet_null_example :
    twistorLine (fun i => ((![1, 1, 0, 0] : Fin 4 → ℝ) i : ℂ)) ⊓ twistorLine (fun i => ((0 : Fin 4 → ℝ) i : ℂ)) ≠ ⊥ :=
  twistorLine_inf_ne_bot_of_null _ _ (by simp [mSq, Fin.sum_univ_four, etaDiag])

/-- The lines of `0` and of the timelike point `(1, 0, 0, 0)` are skew. -/
theorem twistorLine_skew_timelike_example :
    twistorLine (fun i => ((![1, 0, 0, 0] : Fin 4 → ℝ) i : ℂ)) ⊓ twistorLine (fun i => ((0 : Fin 4 → ℝ) i : ℂ)) = ⊥ :=
  twistorLine_inf_eq_bot_of_timelike _ _ (by simp [mSq, Fin.sum_univ_four, etaDiag])

end Lightlike
