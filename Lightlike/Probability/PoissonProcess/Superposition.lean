import Lightlike.Probability.PoissonProcess.Basic
import Lightlike.Probability.PoissonProcess.FiniteIndependence
import Lightlike.CausalSets.PoissonProcessCounts.Conditioning

/-!
# The superposition of finite Poisson processes

An s-finite measure is a countable sum `λ = ∑ⱼ λⱼ` of finite measures (Mathlib `sfiniteSeq`). Take for every `j` an
independent copy of the finite-intensity Poisson process of `λⱼ` (a `Po(λⱼ(α))` number of i.i.d. points with law
`λⱼ / λⱼ(α)`, `Lightlike/CausalSets/PoissonProcessCounts/`), on the product space `Ω = ℕ → ℕ × (ℕ → α)` with the
product law `superposition lam a₀` (Mathlib `Measure.infinitePi`), and let `superN ω = ∑ⱼ ∑_{i < nⱼ} δ_{xⱼᵢ}` count all
their points. Then `superN ω B = ∑ⱼ Nⱼ(B)` (`superN_apply`), `superN` is a measurable random measure
(`measurable_superN`), and its values on measurable sets lie in `ℕ ∪ {∞}` (`superN_mem_range`).

This is the construction of Last–Penrose, *Lectures on the Poisson Process*, proof of Theorem 3.6, by superposition
(the Tau Ceti project builds the σ-finite case from a partition instead, in its Poisson construction module;
nothing is taken from it).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Lightlike.CausalSets.PoissonProcessCounts

namespace Lightlike.Probability

variable {α : Type*} [MeasurableSpace α]

/-! ### The pieces -/

/-- The law of the points of a finite piece `μ`: `μ / μ(α)`, or the Dirac mass at `a₀` if `μ = 0`. -/
noncomputable def pieceLaw (μ : Measure α) (a₀ : α) : Measure α :=
  if μ Set.univ = 0 then Measure.dirac a₀ else (μ Set.univ)⁻¹ • μ

instance isProbabilityMeasure_pieceLaw (μ : Measure α) [IsFiniteMeasure μ] (a₀ : α) :
    IsProbabilityMeasure (pieceLaw μ a₀) := by
  unfold pieceLaw
  split_ifs with h
  · infer_instance
  · constructor
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

/-- The rate of a piece times its point law is the piece: `μ(α) · pieceLaw μ = μ`. -/
lemma rate_mul_pieceLaw (μ : Measure α) [IsFiniteMeasure μ] (a₀ : α) (B : Set α) :
    ((μ Set.univ).toNNReal : ℝ≥0∞) * pieceLaw μ a₀ B = μ B := by
  unfold pieceLaw
  split_ifs with h
  · rw [h]; simp [Measure.measure_univ_eq_zero.1 h]
  · rw [Measure.smul_apply, smul_eq_mul, ENNReal.coe_toNNReal (measure_ne_top _ _), ← mul_assoc,
      ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_mul]

/-! ### The product space and the counting measure -/

/-- The counting measure `∑_{i < n} δ_{x i}` of a configuration `(n, x)`. -/
noncomputable def configMeasure (p : ℕ × (ℕ → α)) : Measure α :=
  ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)

lemma configMeasure_apply (p : ℕ × (ℕ → α)) {B : Set α} (hB : MeasurableSet B) :
    configMeasure p B = (ptCount B p.1 p.2 : ℝ≥0∞) := by
  classical
  rw [configMeasure, Measure.coe_finsetSum, Finset.sum_apply]
  simp_rw [Measure.dirac_apply' _ hB]
  rw [ptCount, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p.2 i ∈ B <;> simp [h]

lemma measurable_ptCount_nat {B : Set α} (hB : MeasurableSet B) :
    Measurable fun p : ℕ × (ℕ → α) => ptCount B p.1 p.2 :=
  measurable_from_prod_countable_right (f := fun p : ℕ × (ℕ → α) => ptCount B p.1 p.2) fun n => by
    have h := (measurable_ptCount_real B hB n).nat_floor
    simpa only [Nat.floor_natCast] using h

/-- The counting measure of a configuration is finite, with values in `ℕ`. -/
lemma configMeasure_finite_nat (p : ℕ × (ℕ → α)) :
    IsFiniteMeasure (configMeasure p) ∧ ∀ B, MeasurableSet B → ∃ n : ℕ, configMeasure p B = n :=
  ⟨⟨by rw [configMeasure_apply _ MeasurableSet.univ]; exact ENNReal.natCast_lt_top _⟩,
    fun B hB => ⟨_, configMeasure_apply p hB⟩⟩

/-- The superposition of the pieces: `∑ⱼ ∑_{i < nⱼ} δ_{xⱼᵢ}`. -/
noncomputable def superN (ω : ℕ → ℕ × (ℕ → α)) : Measure α :=
  Measure.sum fun j => configMeasure (ω j)

/-- `superN ω B = ∑ⱼ Nⱼ(B)`. -/
lemma superN_apply (ω : ℕ → ℕ × (ℕ → α)) {B : Set α} (hB : MeasurableSet B) :
    superN ω B = ∑' j, (ptCount B (ω j).1 (ω j).2 : ℝ≥0∞) := by
  rw [superN, Measure.sum_apply _ hB]
  simp_rw [configMeasure_apply _ hB]

/-- The superposition is a point configuration. -/
lemma isCountingSum_superN (ω : ℕ → ℕ × (ℕ → α)) : IsCountingSum (superN ω) :=
  ⟨fun j => configMeasure (ω j), fun j => configMeasure_finite_nat (ω j), rfl⟩

lemma measurable_superN : Measurable (superN (α := α)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp_rw [superN_apply _ hB]
  refine Measurable.tsum fun j => ?_
  exact (measurable_from_top.comp (measurable_ptCount_nat hB)).comp (measurable_pi_apply j)

/-- A countable sum of natural numbers in `ℝ≥0∞` is a natural number or `∞`. -/
lemma tsum_natCast_mem_range (f : ℕ → ℕ) :
    (∑' j, (f j : ℝ≥0∞)) ∈ Set.range ((↑) : ℕ∞ → ℝ≥0∞) := by
  refine ENat.isClosedEmbedding_toENNReal.isClosed_range.mem_of_tendsto ENNReal.summable.hasSum
    (Eventually.of_forall fun s => ⟨((∑ j ∈ s, f j : ℕ) : ℕ∞), ?_⟩)
  rw [ENat.toENNReal_coe, Nat.cast_sum]

lemma superN_mem_range (ω : ℕ → ℕ × (ℕ → α)) {B : Set α} (hB : MeasurableSet B) :
    superN ω B ∈ Set.range ((↑) : ℕ∞ → ℝ≥0∞) := by
  rw [superN_apply _ hB]
  exact tsum_natCast_mem_range _

variable (lam : Measure α) [SFinite lam] (a₀ : α)

/-- The point law of the `j`-th piece of `lam`. -/
noncomputable def sLaw (j : ℕ) : Measure α := pieceLaw (sfiniteSeq lam j) a₀

instance (j : ℕ) : IsProbabilityMeasure (sLaw lam a₀ j) := isProbabilityMeasure_pieceLaw _ _

/-- The rate `λⱼ(α)` of the `j`-th piece. -/
noncomputable def sRate (j : ℕ) : ℝ≥0 := (sfiniteSeq lam j Set.univ).toNNReal

/-- The law of the superposition: independent finite Poisson processes of the pieces of `lam`. -/
noncomputable def superposition : Measure (ℕ → ℕ × (ℕ → α)) :=
  Measure.infinitePi fun j => poissonProcess (sRate lam j) (sLaw lam a₀ j)

instance : IsProbabilityMeasure (superposition lam a₀) := by
  unfold superposition; infer_instance

/-- The count of the `j`-th piece in `B` has the Poisson law of mean `λⱼ(B)`. -/
lemma map_piece_ptCount (j : ℕ) {B : Set α} (hB : MeasurableSet B) :
    (poissonProcess (sRate lam j) (sLaw lam a₀ j)).map (fun p : ℕ × (ℕ → α) => ptCount B p.1 p.2) =
      poissonMeasure (sfiniteSeq lam j B).toNNReal := by
  have h := map_poissonProcess_ptCount (sRate lam j) (sLaw lam a₀ j) hB
  have hr : sRate lam j * (sLaw lam a₀ j B).toNNReal = (sfiniteSeq lam j B).toNNReal := by
    rw [← ENNReal.coe_inj, ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top _ _),
      ENNReal.coe_toNNReal (measure_ne_top _ _)]
    exact rate_mul_pieceLaw _ _ _
  rw [hr] at h
  -- pass from the real-valued count to the natural one
  have hf : Measurable fun x : ℝ => ⌊x⌋₊ := Nat.measurable_floor
  have h2 := congrArg (Measure.map fun x : ℝ => ⌊x⌋₊) h
  rw [Measure.map_map hf (measurable_poissonProcess_ptCount hB), Measure.map_map hf measurable_from_top] at h2
  simpa [Function.comp_def, Nat.floor_natCast] using h2

end Lightlike.Probability
