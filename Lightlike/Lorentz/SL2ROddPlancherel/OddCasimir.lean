import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddBlockDefs
import Lightlike.Lorentz.SL2ROddPlancherel.OddFForm
import Lightlike.Lorentz.SL2ROddPlancherel.AbelMulV
import Lightlike.Lorentz.SL2RPlancherel.AbelCasimirTransform
import Lightlike.Lorentz.SL2RPlancherel.Linearity

/-!
# The Casimir operator on generators of the odd base block

For a generator `G` (smooth with compact support) the odd base profile `prof0 G ξ = 2 cosh(ξ/2) G(cosh ξ)` has ladder
type `(1/2, -1/2)`.  Its radial Casimir operator acts on the generator by
`Qodd G v = (v² - 1) G'' + (3v - 1) G' + (3/4) G` (up to sign), and `Qodd G` is again a generator (`isGen_Qodd`).
-/

open MeasureTheory Set Complex
open scoped ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The odd Casimir operator on generators: `(v² - 1) G'' + (3v - 1) G' + (3/4) G`. -/
def Qodd (G : ℝ → ℂ) (v : ℝ) : ℂ :=
  ((v ^ 2 - 1 : ℝ) : ℂ) * deriv (deriv G) v + ((3 * v - 1 : ℝ) : ℂ) * deriv G v + (3 / 4 : ℂ) * G v

lemma isGen_Qodd {G : ℝ → ℂ} (h : IsGen G) : IsGen (Qodd G) := by
  obtain ⟨hG, hc⟩ := h
  have h1 : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.mp hG).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv G)) := (contDiff_infty_iff_deriv.mp h1).2
  refine ⟨?_, ?_⟩
  · unfold Qodd
    have e1 : ContDiff ℝ ∞ fun v : ℝ => ((v ^ 2 - 1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const)
    have e2 : ContDiff ℝ ∞ fun v : ℝ => ((3 * v - 1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact ((e1.mul h2).add (e2.mul h1)).add (contDiff_const.mul hG)
  · unfold Qodd
    exact ((hc.deriv.deriv.mul_left).add (hc.deriv.mul_left)).add (hc.mul_left)

end Lightlike.Lorentz.SL2ROddPlancherel
