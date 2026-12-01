import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddOppIdent
import Lightlike.Lorentz.SL2ROddPlancherel.OddSameTrans
import Lightlike.Lorentz.SL2ROddPlancherel.OddCoeffConj

/-!
# The pairings of the odd blocks are even in the parameter, in modulus

For a test function `K` of `(0, ∞)` the pairing `⟪K, Φ^t_{m,n}⟫` with the coefficient of an odd block has the same modulus at
`t` and `-t`: for the same-sign blocks `K` is the profile of a generator and the pairing is an explicit constant times the radial
transform, of constant modulus and even in `t`; for the opposite-sign blocks this is `norm_pairO_neg_opp`.  Through the
cut-offs near `ξ = 0` this holds for every smooth compactly supported `g`, the `K × K` components of a smooth compactly
supported function on `SL(2,ℝ)` included.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz.SL2RPlancherel

theorem norm_sameConstO_neg (j k : ℕ) (t : ℝ) : ‖sameConstO j k (-t)‖ = ‖sameConstO j k t‖ := by
  have h1 := norm_sq_sameConstO j k (t / 2)
  have h2 := norm_sq_sameConstO j k (-(t / 2))
  rw [show 2 * (t / 2) = t by ring] at h1
  rw [show 2 * (-(t / 2)) = -t by ring] at h2
  have hW : (-(t / 2)) ^ 2 * Wn j (-(t / 2)) * Wn k (-(t / 2)) = (t / 2) ^ 2 * Wn j (t / 2) * Wn k (t / 2) := by
    simp only [Wn, neg_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h2.trans (hW.trans h1.symm))

/-- **The same-sign pairing of a test function is even in the parameter, in modulus.** -/
theorem norm_pairO_neg_same (j k : ℕ) (K : testPos) (t : ℝ) :
    ‖pairO 1 (-t) (-1 - (k : ℤ)) (j : ℤ) K.1‖ = ‖pairO 1 t (-1 - (k : ℤ)) (j : ℤ) K.1‖ := by
  obtain ⟨G, hG, hGeq⟩ := exists_sameProf_eq j k (H := (K.1 : ℝ → ℂ)) K.1.2.1 K.1.2.2 K.2
  have e : ∀ ν : ℝ, pairO 1 ν (-1 - (k : ℤ)) (j : ℤ) K.1 =
      sameConstO j k ν * ((1 / 2 : ℂ) * oddHat (abelTransform G) (ν / 2)) := by
    intro ν
    rw [← pairO_sameProf_explicit hG j k ν]
    unfold pairO
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    rw [hGeq ξ hξ]
  rw [e (-t), e t, show -t / 2 = -(t / 2) by ring, oddHat_neg (fun x => abelTransform_neg G x)]
  simp only [norm_mul, norm_sameConstO_neg]

/-- **The odd same-sign pairing of a smooth compactly supported function is even in the parameter, in modulus.** -/
theorem norm_pairO_neg_same_smooth (j k : ℕ) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (t : ℝ) :
    ‖pairO 1 (-t) (-1 - (k : ℤ)) (j : ℤ) g‖ = ‖pairO 1 t (-1 - (k : ℤ)) (j : ℤ) g‖ := by
  have h1 := (tendsto_pairO_cutNearZero (-t) (-1 - (k : ℤ)) (j : ℤ) hg.continuous hc).norm
  have h2 := (tendsto_pairO_cutNearZero t (-1 - (k : ℤ)) (j : ℤ) hg.continuous hc).norm
  refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
  exact (norm_pairO_neg_same j k (cutNearZeroT hg N) t).symm

/-- **The odd opposite-sign pairing of a smooth compactly supported function is even in the parameter, in modulus.** -/
theorem norm_pairO_neg_opp_smooth (s l : ℕ) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (t : ℝ) :
    ‖pairO 1 (-t) (l : ℤ) (s : ℤ) g‖ = ‖pairO 1 t (l : ℤ) (s : ℤ) g‖ := by
  have h1 := (tendsto_pairO_cutNearZero (-t) (l : ℤ) (s : ℤ) hg.continuous hc).norm
  have h2 := (tendsto_pairO_cutNearZero t (l : ℤ) (s : ℤ) hg.continuous hc).norm
  refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
  exact (norm_pairO_neg_opp s l (cutNearZeroT hg N) t).symm

end Lightlike.Lorentz.SL2ROddPlancherel
