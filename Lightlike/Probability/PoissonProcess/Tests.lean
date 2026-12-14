import Lightlike.Probability.PoissonProcess.Conditioning
import Lightlike.Probability.PoissonProcess.Moments

/-!
# Trust checks: a Poisson process on the line

Lebesgue measure on `ℝ` is σ-finite but not finite, so the existence theorem builds a process from infinitely many
pieces. Its count of `[0, 1]` has mean and variance `1` (`lebesgue_count_unit`), and given `N([0, 1]) = n` the points
in `[0, 1]` are `n` independent uniform points (`lebesgue_cond_unit`): the theorems apply to it, so their hypotheses are
not vacuous.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Lightlike.Probability

/-- **Non-vacuity: a Poisson process with Lebesgue intensity on `ℝ`**, whose count of `[0, 1]` has mean and variance
`1`. -/
theorem lebesgue_count_unit :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (N : Ω → Measure ℝ),
      IsPoissonProcess P N volume ∧ ∫ ω, (N ω (Icc 0 1)).toReal ∂P = 1 ∧
        variance (fun ω => (N ω (Icc 0 1)).toReal) P = 1 := by
  obtain ⟨Ω, mΩ, P, hP, N, hN⟩ := exists_isPoissonProcess (volume : Measure ℝ)
  have hfin : volume (Icc (0 : ℝ) 1) < ∞ := by simp
  refine ⟨Ω, mΩ, P, hP, N, hN, ?_, ?_⟩
  · rw [hN.integral_count measurableSet_Icc hfin]; simp
  · rw [hN.variance_count measurableSet_Icc hfin]; simp

/-- **Non-vacuity of the infinite-intensity clause**: a Poisson process with Lebesgue intensity on `ℝ` has infinitely
many points almost surely, since `λ(ℝ) = ∞`. -/
theorem lebesgue_count_univ :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (N : Ω → Measure ℝ),
      IsPoissonProcess P N volume ∧ ∀ᵐ ω ∂P, N ω Set.univ = ∞ := by
  obtain ⟨Ω, mΩ, P, hP, N, hN⟩ := exists_isPoissonProcess (volume : Measure ℝ)
  exact ⟨Ω, mΩ, P, hP, N, hN, hN.eq_top_ae MeasurableSet.univ Real.volume_univ⟩

/-- **Non-vacuity of the conditioning theorem**: for that process, given `N([0, 1]) = n`, the points in `[0, 1]` are
`n` independent uniform points of `[0, 1]`. -/
theorem lebesgue_cond_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Measure ℝ} (hN : IsPoissonProcess P N volume) (n : ℕ) :
    haveI := cond_isProbabilityMeasure_of_finite (μ := (volume : Measure ℝ)) (s := Icc 0 1)
      (by simp) (by simp)
    (P[|(fun ω => N ω (Icc 0 1)) ⁻¹' {(n : ℝ≥0∞)}]).map (fun ω => (N ω).restrict (Icc 0 1)) =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)[|Icc 0 1]).map (fun x => ∑ i, Measure.dirac (x i)) :=
  hN.cond_restrict measurableSet_Icc (by simp) (by simp) n

end Lightlike.Probability
