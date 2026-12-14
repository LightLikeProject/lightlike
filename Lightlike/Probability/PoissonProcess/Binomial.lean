import Lightlike.Probability.PoissonProcess.Conditioning
import Lightlike.CausalSets.PoissonProcessCounts.Binomial

/-!
# A binomial process is not a Poisson process

The binomial process of `n ≥ 1` independent points with law `ν`, as a random measure `x ↦ ∑_{i<n} δ_{x i}` on the
i.i.d. sample space (`binomialMeasure`), has dependent counts on disjoint sets `A`, `B` of positive measure
(`not_indepFun_binomialMeasure`): their covariance is `−n ν(A) ν(B) ≠ 0` (`not_indepCount_sample`, in
`Lightlike/CausalSets/PoissonProcessCounts/Binomial.lean`). So it is not a Poisson process for any intensity
(`not_isPoissonProcess_binomialMeasure`), which is the point of Poissonization: a fixed number of points does not have
independent counts, a Poisson number does.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Lightlike.CausalSets.PoissonProcessCounts

namespace Lightlike.Probability

variable {α : Type*} [MeasurableSpace α]

/-- The binomial process of `n` points: the counting measure `∑_{i<n} δ_{x i}` of the first `n` points of a sample. -/
noncomputable def binomialMeasure (n : ℕ) (x : ℕ → α) : Measure α := configMeasure (n, x)

lemma measurable_binomialMeasure (n : ℕ) : Measurable (binomialMeasure (α := α) n) :=
  measurable_configMeasure.comp measurable_prodMk_left

/-- **Trust check: a binomial process has dependent counts** on disjoint sets of positive measure. -/
theorem not_indepFun_binomialMeasure (ν : Measure α) [IsProbabilityMeasure ν] {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) {n : ℕ} (hn : 1 ≤ n)
    (hA0 : 0 < ν A) (hB0 : 0 < ν B) :
    ¬ IndepFun (fun x => binomialMeasure n x A) (fun x => binomialMeasure n x B) (sample ν) := by
  intro h
  have hcA : ∀ x, (binomialMeasure n x A).toReal = (ptCount A n x : ℝ) := fun x => by
    simp [binomialMeasure, configMeasure_apply _ hA]
  have hcB : ∀ x, (binomialMeasure n x B).toReal = (ptCount B n x : ℝ) := fun x => by
    simp [binomialMeasure, configMeasure_apply _ hB]
  have hR := h.comp ENNReal.measurable_toReal ENNReal.measurable_toReal
  simp only [Function.comp_def, hcA, hcB] at hR
  have hm : ∀ C, MeasurableSet C → Measurable fun x : ℕ → α => (ptCount C n x : ℝ) :=
    fun C hC => measurable_ptCount_real C hC n
  refine not_indepCount_sample ν hA hB hAB hn ?_ ?_ (hR.integral_fun_mul_eq_mul_integral
    (hm A hA).aestronglyMeasurable (hm B hB).aestronglyMeasurable)
  · rw [measureReal_def]; exact ENNReal.toReal_pos hA0.ne' (measure_ne_top _ _)
  · rw [measureReal_def]; exact ENNReal.toReal_pos hB0.ne' (measure_ne_top _ _)

/-- **A binomial process is not a Poisson process**, for any intensity, as soon as two disjoint sets have positive
measure. -/
theorem not_isPoissonProcess_binomialMeasure (ν : Measure α) [IsProbabilityMeasure ν] {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) {n : ℕ} (hn : 1 ≤ n)
    (hA0 : 0 < ν A) (hB0 : 0 < ν B) (lam : Measure α) :
    ¬ IsPoissonProcess (sample ν) (binomialMeasure n) lam := by
  intro h
  have hind := h.2.2.2.1 2 ![A, B] (fun i => by fin_cases i <;> assumption) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, disjoint_comm])
  exact not_indepFun_binomialMeasure ν hA hB hAB hn hA0 hB0 (hind.indepFun (show (0 : Fin 2) ≠ 1 by decide))

end Lightlike.Probability
