import Mathlib

/-!
# Poisson point processes

A **Poisson process** with intensity measure `λ` on a measurable space `α` (Last–Penrose, *Lectures on the Poisson
Process*, Definition 3.1) is a random measure `N : Ω → Measure α` on a probability space such that

* every `N ω` is integer-valued: `N ω B ∈ ℕ ∪ {∞}` for measurable `B` (a random counting measure);
* `N(B)` has the Poisson law of mean `λ(B)` for every measurable `B` with `λ(B) < ∞`;
* for pairwise disjoint measurable `B₁, …, B_k`, the counts `N(B₁), …, N(B_k)` are independent.

As in the source, `N(B) = ∞` almost surely when `λ(B) = ∞` (`IsPoissonProcess.eq_top_ae`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Lightlike.Probability

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- A measure is a **point configuration** (Last–Penrose, Definition 2.1, the space `N`): a countable sum of finite
measures with values in `ℕ` on measurable sets. -/
def IsCountingSum (m : Measure α) : Prop :=
  ∃ μ : ℕ → Measure α, (∀ j, IsFiniteMeasure (μ j) ∧ ∀ B, MeasurableSet B → ∃ n : ℕ, μ j B = n) ∧
    m = Measure.sum μ

/-- A finite measure with values in `ℕ` on measurable sets is a point configuration. -/
lemma IsCountingSum.of_finite {m : Measure α} [IsFiniteMeasure m] (hm : ∀ B, MeasurableSet B → ∃ n : ℕ, m B = n) :
    IsCountingSum m := by
  refine ⟨fun j => if j = 0 then m else 0, fun j => ?_, ?_⟩
  · rcases eq_or_ne j 0 with rfl | hj
    · simpa using ⟨inferInstance, hm⟩
    · simp only [hj, ite_false]
      exact ⟨inferInstance, fun B _ => ⟨0, by simp⟩⟩
  · ext B hB
    rw [Measure.sum_apply _ hB, tsum_eq_single 0 fun j hj => by simp [hj]]
    simp

/-- The restriction of a point configuration to a measurable set is a point configuration. -/
lemma IsCountingSum.restrict {m : Measure α} (h : IsCountingSum m) {B : Set α} (hB : MeasurableSet B) :
    IsCountingSum (m.restrict B) := by
  obtain ⟨μ, hμ, rfl⟩ := h
  refine ⟨fun j => (μ j).restrict B, fun j => ⟨?_, fun C hC => ?_⟩, Measure.restrict_sum μ hB⟩
  · have := (hμ j).1
    infer_instance
  · rw [Measure.restrict_apply hC]
    exact (hμ j).2 _ (hC.inter hB)

/-- `N` is a **Poisson process with intensity `lam`** under `P`: a measurable random measure `N : Ω → Measure α`
whose values are point configurations (`IsCountingSum`), with values in `ℕ ∪ {∞}` on measurable sets, with `N(B)` Poisson of mean `lam B` whenever `lam B < ∞`, and with
independent counts on pairwise disjoint measurable sets, and with `N(B) = ∞` almost surely whenever `lam B = ∞`
(Last–Penrose, Definition 3.1, a point process in the sense of Definition 2.1: (i), where `Po(∞)` is the point mass at
`∞`, and (ii)). -/
def IsPoissonProcess (P : Measure Ω) (N : Ω → Measure α) (lam : Measure α) : Prop :=
  Measurable N ∧
  (∀ ω (B : Set α), MeasurableSet B → N ω B ∈ Set.range ((↑) : ℕ∞ → ℝ≥0∞)) ∧
  (∀ B : Set α, MeasurableSet B → lam B < ∞ →
    P.map (fun ω => N ω B) = (poissonMeasure (lam B).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞))) ∧
  (∀ (k : ℕ) (B : Fin k → Set α), (∀ i, MeasurableSet (B i)) → Pairwise (Function.onFun Disjoint B) →
    iIndepFun (fun i ω => N ω (B i)) P) ∧
  (∀ B : Set α, MeasurableSet B → lam B = ∞ → ∀ᵐ ω ∂P, N ω B = ∞) ∧
  (∀ ω, IsCountingSum (N ω))

/-- **A set of infinite intensity has infinitely many points** almost surely (Last–Penrose, Definition 3.1 (i) with
`Po(∞) = δ_∞`). -/
theorem IsPoissonProcess.eq_top_ae {P : Measure Ω} {N : Ω → Measure α} {lam : Measure α}
    (h : IsPoissonProcess P N lam) {B : Set α} (hB : MeasurableSet B) (hinf : lam B = ∞) :
    ∀ᵐ ω ∂P, N ω B = ∞ :=
  h.2.2.2.2.1 B hB hinf

/-- **A Poisson process is a point process**: every realisation is a countable sum of finite `ℕ`-valued measures
(Last–Penrose, Definitions 2.1 and 3.1). -/
theorem IsPoissonProcess.isCountingSum {P : Measure Ω} {N : Ω → Measure α} {lam : Measure α}
    (h : IsPoissonProcess P N lam) (ω : Ω) : IsCountingSum (N ω) :=
  h.2.2.2.2.2 ω

end Lightlike.Probability
