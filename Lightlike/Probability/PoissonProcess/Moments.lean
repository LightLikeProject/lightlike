import Lightlike.Probability.PoissonProcess.Basic
import Lightlike.CausalSets.PoissonProcessCounts.PoissonMoments

/-!
# Mean and variance of the counts of a Poisson process

For a Poisson process `N` with intensity `λ` and a measurable `B` with `λ(B) < ∞`, `E N(B) = Var N(B) = λ(B)`
(`IsPoissonProcess.integral_count`, `IsPoissonProcess.variance_count`), from the Poisson law of `N(B)` and the
moments of `Po(r)` (`variance_poissonMeasure`: `Var = r`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open Lightlike.CausalSets.PoissonProcessCounts

namespace Lightlike.Probability

/-- The variance of `Po(r)` is `r`. -/
lemma variance_poissonMeasure (r : ℝ≥0) : variance (fun n : ℕ => (n : ℝ)) (poissonMeasure r) = r := by
  have hsq : ∀ n : ℕ, (n : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) + n := fun n => by ring
  have hint : Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure r) := by
    simp_rw [hsq]
    exact (integrable_poissonMeasure_pair r).add (integrable_poissonMeasure_id r)
  have hmem : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure r) :=
    (memLp_two_iff_integrable_sq (measurable_from_top.aestronglyMeasurable)).2 hint
  rw [variance_eq_sub hmem]
  have h2 : ∫ n : ℕ, ((fun n : ℕ => (n : ℝ)) ^ 2) n ∂poissonMeasure r = (r : ℝ) ^ 2 + r := by
    simp only [Pi.pow_apply]
    simp_rw [hsq]
    rw [integral_add (integrable_poissonMeasure_pair r) (integrable_poissonMeasure_id r),
      integral_poissonMeasure_descFactorial, integral_poissonMeasure_id]
  rw [h2, integral_poissonMeasure_id]
  ring

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure α}
  {lam : Measure α}

/-- The real-valued count `N(B)` has the law `Po(λ(B))` on `ℝ`. -/
lemma IsPoissonProcess.map_count_real (h : IsPoissonProcess P N lam) {B : Set α} (hB : MeasurableSet B)
    (hfin : lam B < ∞) :
    P.map (fun ω => (N ω B).toReal) = (poissonMeasure (lam B).toNNReal).map (Nat.cast : ℕ → ℝ) := by
  have hm : Measurable fun ω => N ω B := (Measure.measurable_coe hB).comp h.1
  rw [show (fun ω => (N ω B).toReal) = ENNReal.toReal ∘ fun ω => N ω B from rfl,
    ← Measure.map_map ENNReal.measurable_toReal hm, h.2.2.1 B hB hfin,
    Measure.map_map ENNReal.measurable_toReal measurable_from_top]
  rfl

/-- **Mean of a count**: `E N(B) = λ(B)` for `λ(B) < ∞`. -/
theorem IsPoissonProcess.integral_count (h : IsPoissonProcess P N lam) {B : Set α} (hB : MeasurableSet B)
    (hfin : lam B < ∞) : ∫ ω, (N ω B).toReal ∂P = (lam B).toReal := by
  have hm : Measurable fun ω => (N ω B).toReal :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe hB).comp h.1)
  have e : ∫ ω, (N ω B).toReal ∂P = ∫ x, x ∂(P.map fun ω => (N ω B).toReal) :=
    (integral_map hm.aemeasurable aestronglyMeasurable_id).symm
  rw [e, h.map_count_real hB hfin]
  exact (integral_map measurable_from_top.aemeasurable aestronglyMeasurable_id).trans
    (integral_poissonMeasure_id _)

/-- **Variance of a count**: `Var N(B) = λ(B)` for `λ(B) < ∞`. -/
theorem IsPoissonProcess.variance_count (h : IsPoissonProcess P N lam) {B : Set α} (hB : MeasurableSet B)
    (hfin : lam B < ∞) : variance (fun ω => (N ω B).toReal) P = (lam B).toReal := by
  have hm : Measurable fun ω => (N ω B).toReal :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe hB).comp h.1)
  have e1 : variance (fun ω => (N ω B).toReal) P = variance id (P.map fun ω => (N ω B).toReal) :=
    (variance_map aemeasurable_id hm.aemeasurable).symm
  rw [e1, h.map_count_real hB hfin, variance_map aemeasurable_id measurable_from_top.aemeasurable]
  exact variance_poissonMeasure _

end Lightlike.Probability
