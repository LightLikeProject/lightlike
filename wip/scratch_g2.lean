import Lightlike.Asymptotics.EPRL.EprlHighEdgeForms

open Matrix Finset MeasureTheory

namespace Lightlike.Asymptotics.EPRL

open Lightlike.Spin4 Lightlike.SU2 Lightlike.SpinFoam Lightlike.Recoupling

lemma continuous_cohState4_apply (n m : ℕ) (p : Idx n m) :
    Continuous fun G : Spin4 => cohState4 n m G p := by
  have h : (fun G : Spin4 => cohState4 n m G p) = fun G => (spin4Mat n m G *ᵥ fun p =>
      (Pi.single 0 1 : Fin (n + 1) → ℂ) p.1 * (Pi.single 0 1 : Fin (m + 1) → ℂ) p.2) p := by
    funext G; rw [cohState4_eq]
  rw [h]
  exact continuous_mulVec_spin4 n m _ p

/-- **A dot product through the coherent states of Spin(4)**: inserting the resolution of the identity
`(n+1)(m+1) ∫ |G⟩⟨G| dG = 1` between the two vectors. -/
theorem dotProduct_eq_integral_cohState4 (n m : ℕ) (x y : Idx n m → ℂ) :
    x ⬝ᵥ y = ((n : ℂ) + 1) * ((m : ℂ) + 1) *
      ∫ G, (x ⬝ᵥ cohState4 n m G) * (star (cohState4 n m G) ⬝ᵥ y) ∂haarSpin4 := by
  have hint : ∀ p q : Idx n m, Integrable (fun G : Spin4 =>
      x p * (cohState4 n m G p * star (cohState4 n m G q)) * y q) haarSpin4 := fun p q =>
    integrable_of_continuous4 ((continuous_const.mul ((continuous_cohState4_apply n m p).mul
      ((continuous_cohState4_apply n m q).star))).mul continuous_const)
  have hR := congrArg (fun M => x ⬝ᵥ (M *ᵥ y)) (resolution_cohState4 n m)
  simp only [one_mulVec] at hR
  rw [← hR]
  have e : ∀ G : Spin4, (x ⬝ᵥ cohState4 n m G) * (star (cohState4 n m G) ⬝ᵥ y) =
      ∑ p, ∑ q, x p * (cohState4 n m G p * star (cohState4 n m G q)) * y q := by
    intro G
    rw [dotProduct, dotProduct, Finset.sum_mul_sum]
    simp only [Pi.star_apply]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q]
  simp_rw [integral_finsetSum _ fun q _ => hint _ q]
  simp only [dotProduct, mulVec, Matrix.smul_apply, of_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [integral_mul_const, integral_const_mul]
  ring

end Lightlike.Asymptotics.EPRL
