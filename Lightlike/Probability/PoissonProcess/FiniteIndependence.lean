import Lightlike.CausalSets.PoissonProcessCounts.Independence

/-!
# Independence of finitely many Poisson counts

For the finite-intensity Poisson process `poissonProcess lam ν` (a `Po(lam)` number of i.i.d. points with law `ν`,
`Lightlike/CausalSets/PoissonProcessCounts/`) and pairwise disjoint measurable sets `B₁, …, B_k`, the joint
characteristic function of the counts is
`E exp (i ∑ tᵢ N(Bᵢ)) = exp (∑ lam ν(Bᵢ) (e^{i tᵢ} − 1))`, the product of those of `Po(lam ν(Bᵢ))`
(`integral_poissonProcess_exp_sum`). By Mathlib's criterion `iIndepFun_iff_charFun_pi`, the counts are independent
(`iIndepFun_poissonProcess_ptCount`). This extends `indepFun_poissonProcess_ptCount` (two sets) to any finite
number, by the same computation (Last–Penrose, *Lectures on the Poisson Process*, Theorem 3.9 for this mixed
binomial process).
-/

open MeasureTheory ProbabilityTheory NNReal Complex
open Lightlike.CausalSets.PoissonProcessCounts

namespace Lightlike.Probability

variable {α : Type*} [MeasurableSpace α]

/-- The one-point exponential moment of the indicators of pairwise disjoint sets:
`∫ exp (i ∑ tᵢ 1_{Bᵢ}) dν = 1 + ∑ ν(Bᵢ) (e^{i tᵢ} − 1)`. -/
lemma integral_exp_indicator_sum (ν : Measure α) [IsProbabilityMeasure ν] {k : ℕ} {B : Fin k → Set α}
    (hB : ∀ i, MeasurableSet (B i)) (hd : Pairwise (Function.onFun Disjoint B)) (t : Fin k → ℝ) :
    ∫ a, cexp (((∑ i, t i * (B i).indicator (1 : α → ℝ) a : ℝ) : ℂ) * I) ∂ν =
      1 + ∑ i, (ν.real (B i) : ℂ) * (cexp (t i * I) - 1) := by
  classical
  have hpt : ∀ a, cexp (((∑ i, t i * (B i).indicator (1 : α → ℝ) a : ℝ) : ℂ) * I) =
      1 + ∑ i, (B i).indicator (fun _ => cexp (t i * I) - 1) a := by
    intro a
    by_cases h : ∃ j, a ∈ B j
    · obtain ⟨j, hj⟩ := h
      have hne : ∀ i, i ≠ j → a ∉ B i := fun i hij hi => Set.disjoint_left.1 (hd hij) hi hj
      rw [Finset.sum_eq_single j (fun i _ hij => by simp [hne i hij]) (by simp),
        Finset.sum_eq_single j (fun i _ hij => by simp [hne i hij]) (by simp)]
      simp [hj]
    · simp only [not_exists] at h
      simp [h]
  simp_rw [hpt]
  have hi : ∀ i, Integrable ((B i).indicator fun _ : α => cexp (t i * I) - 1) ν := fun i =>
    (integrable_const _).indicator (hB i)
  rw [integral_add (integrable_const (1 : ℂ)) (integrable_finsetSum _ fun i _ => hi i),
    integral_finsetSum _ fun i _ => hi i]
  simp only [integral_indicator_const _ (hB _)]
  simp [Complex.real_smul]

/-- **Joint exponential moment of finitely many counts** (pairwise disjoint sets):
`E exp (i ∑ tᵢ N(Bᵢ)) = exp (∑ lam ν(Bᵢ) (e^{i tᵢ} − 1))`. -/
theorem integral_poissonProcess_exp_sum (lam : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν] {k : ℕ}
    {B : Fin k → Set α} (hB : ∀ i, MeasurableSet (B i)) (hd : Pairwise (Function.onFun Disjoint B))
    (t : Fin k → ℝ) :
    ∫ p, cexp (((∑ i, t i * (ptCount (B i) p.1 p.2 : ℝ) : ℝ) : ℂ) * I) ∂poissonProcess lam ν =
      cexp (∑ i, lam * (ν.real (B i) * (cexp (t i * I) - 1))) := by
  set g : α → ℂ := fun a => cexp (((∑ i, t i * (B i).indicator (1 : α → ℝ) a : ℝ) : ℂ) * I) with hg
  have hgm : Measurable g := by
    have h1 : Measurable fun a : α => ∑ i, t i * (B i).indicator (1 : α → ℝ) a :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_one.indicator (hB i))
    fun_prop
  have hF : ∀ n (x : ℕ → α), cexp (((∑ i, t i * (ptCount (B i) n x : ℝ) : ℝ) : ℂ) * I) =
      ∏ j ∈ Finset.range n, g (x j) := by
    intro n x
    rw [hg]
    simp only
    rw [← Complex.exp_sum]
    congr 1
    simp_rw [ptCount_real_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    push_cast
    rw [Finset.sum_mul]
  have hFm : ∀ n, Measurable fun x : ℕ → α => cexp (((∑ i, t i * (ptCount (B i) n x : ℝ) : ℝ) : ℂ) * I) := by
    intro n
    have h1 : Measurable fun x : ℕ → α => ∑ i, t i * (ptCount (B i) n x : ℝ) :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_ptCount_real (B i) (hB i) n)
    fun_prop
  have hm : Measurable fun p : ℕ × (ℕ → α) => cexp (((∑ i, t i * (ptCount (B i) p.1 p.2 : ℝ) : ℝ) : ℂ) * I) :=
    measurable_from_prod_countable_right (f := fun p : ℕ × (ℕ → α) =>
      cexp (((∑ i, t i * (ptCount (B i) p.1 p.2 : ℝ) : ℝ) : ℂ) * I)) hFm
  have hint : Integrable (fun p : ℕ × (ℕ → α) => cexp (((∑ i, t i * (ptCount (B i) p.1 p.2 : ℝ) : ℝ) : ℂ) * I))
      (poissonProcess lam ν) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [poissonProcess, integral_prod _ hint]
  simp_rw [hF, integral_sample_prod_range ν hgm, hg, integral_exp_indicator_sum ν hB hd t,
    integral_poissonMeasure_pow]
  congr 1
  rw [add_sub_cancel_left, Finset.mul_sum]

/-- **Independence of finitely many Poisson counts**: for pairwise disjoint measurable `B₁, …, B_k`, the counts
`N(B₁), …, N(B_k)` of the finite-intensity Poisson process are independent. -/
theorem iIndepFun_poissonProcess_ptCount (lam : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν] {k : ℕ}
    {B : Fin k → Set α} (hB : ∀ i, MeasurableSet (B i)) (hd : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun i (p : ℕ × (ℕ → α)) => (ptCount (B i) p.1 p.2 : ℝ)) (poissonProcess lam ν) := by
  rw [iIndepFun_iff_charFun_pi fun i => (measurable_poissonProcess_ptCount (hB i)).aemeasurable]
  intro t
  have hm : Measurable fun p : ℕ × (ℕ → α) => WithLp.toLp 2 (fun i => (ptCount (B i) p.1 p.2 : ℝ)) :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.2 fun i => measurable_poissonProcess_ptCount (hB i))
  simp_rw [charFun_map_poissonProcess_ptCount lam ν (hB _)]
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), ← Complex.exp_sum,
    ← integral_poissonProcess_exp_sum lam ν hB hd (fun i => t i)]
  congr 1

end Lightlike.Probability
