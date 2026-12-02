import Mathlib

/-!
# Poisson point processes

A **Poisson process** with intensity measure `λ` on a measurable space `α` (Last–Penrose, *Lectures on the Poisson
Process*, Definition 3.1) is a random measure `N : Ω → Measure α` on a probability space such that

* every `N ω` is integer-valued: `N ω B ∈ ℕ ∪ {∞}` for measurable `B` (a random counting measure);
* `N(B)` has the Poisson law of mean `λ(B)` for every measurable `B` with `λ(B) < ∞`;
* for pairwise disjoint measurable `B₁, …, B_k`, the counts `N(B₁), …, N(B_k)` are independent.

The source also asks `N(B) = ∞` almost surely when `λ(B) = ∞`; that clause is not part of `IsPoissonProcess`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Lightlike.Probability

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- `N` is a **Poisson process with intensity `lam`** under `P`: a measurable random measure `N : Ω → Measure α`
with values in `ℕ ∪ {∞}` on measurable sets, with `N(B)` Poisson of mean `lam B` whenever `lam B < ∞`, and with
independent counts on pairwise disjoint measurable sets (Last–Penrose, Definition 3.1, without the clause
`N(B) = ∞` a.s. for `lam B = ∞`). -/
def IsPoissonProcess (P : Measure Ω) (N : Ω → Measure α) (lam : Measure α) : Prop :=
  Measurable N ∧
  (∀ ω (B : Set α), MeasurableSet B → N ω B ∈ Set.range ((↑) : ℕ∞ → ℝ≥0∞)) ∧
  (∀ B : Set α, MeasurableSet B → lam B < ∞ →
    P.map (fun ω => N ω B) = (poissonMeasure (lam B).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞))) ∧
  (∀ (k : ℕ) (B : Fin k → Set α), (∀ i, MeasurableSet (B i)) → Pairwise (Function.onFun Disjoint B) →
    iIndepFun (fun i ω => N ω (B i)) P)

end Lightlike.Probability
