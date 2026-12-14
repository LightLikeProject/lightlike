import Lightlike.Probability.PoissonProcess.Uniqueness
import Lightlike.CausalSets.PoissonProcessCounts.Conditioning

/-!
# Conditioning a Poisson process on its count

Let `N` be a Poisson process with intensity `λ` and `B` a measurable set with `0 < λ(B) < ∞`. Given `N(B) = n`, the
restriction `N|_B` has the law of `n` independent points with distribution `λ(· ∩ B)/λ(B)` (`λ[|B]`):
`IsPoissonProcess.cond_restrict` (Last–Penrose, *Lectures on the Poisson Process*, Proposition 3.8 applied to the
restriction).

The proof: `N|_B` is a Poisson process with the finite intensity `λ|_B` (`IsPoissonProcess.restrict`), and so is the
counting measure of the finite-intensity process `poissonProcess λ(B) λ[|B]` (`isPoissonProcess_configMeasure`); by
uniqueness (`IsPoissonProcess.map_eq`) they have the same law. Conditioning commutes with the map (`map_cond`), and
for the finite process the conditional law of the points given their number is the i.i.d. law
(`cond_poissonProcess_count`, `Lightlike/CausalSets/PoissonProcessCounts/Conditioning.lean`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open Lightlike.CausalSets.PoissonProcessCounts

namespace Lightlike.Probability

variable {α : Type*} [MeasurableSpace α]

/-- Conditioning commutes with a measurable map: `(μ[|f⁻¹' E]).map f = (μ.map f)[|E]`. -/
lemma map_cond {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure β) {f : β → γ}
    (hf : Measurable f) {E : Set γ} (hE : MeasurableSet E) : (μ[|f ⁻¹' E]).map f = (μ.map f)[|E] := by
  simp only [ProbabilityTheory.cond, Measure.restrict_map hf hE, Measure.map_apply hf hE]
  exact Measure.map_smul _ hf.aemeasurable

/-! ### The restriction of a Poisson process -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure α} {lam : Measure α}

lemma measurable_restrict_of {M : Ω → Measure α} (hM : Measurable M) {B : Set α} (hB : MeasurableSet B) :
    Measurable fun ω => (M ω).restrict B :=
  Measure.measurable_of_measurable_coe _ fun C hC => by
    simp_rw [Measure.restrict_apply hC]
    exact (Measure.measurable_coe (hC.inter hB)).comp hM

/-- **The restriction of a Poisson process** to a measurable set `B` is a Poisson process with intensity `λ|_B`. -/
theorem IsPoissonProcess.restrict (h : IsPoissonProcess P N lam) {B : Set α} (hB : MeasurableSet B) :
    IsPoissonProcess P (fun ω => (N ω).restrict B) (lam.restrict B) := by
  refine ⟨measurable_restrict_of h.1 hB, fun ω C hC => ?_, fun C hC hfin => ?_, fun k C hC hd => ?_,
    fun C hC hinf => ?_, fun ω => (h.isCountingSum ω).restrict hB⟩
  · rw [Measure.restrict_apply hC]; exact h.2.1 ω _ (hC.inter hB)
  · rw [Measure.restrict_apply hC] at hfin ⊢
    simp_rw [Measure.restrict_apply hC]
    exact h.2.2.1 _ (hC.inter hB) hfin
  · simp_rw [Measure.restrict_apply (hC _)]
    exact h.2.2.2.1 k (fun i => C i ∩ B) (fun i => (hC i).inter hB)
      fun i j hij => (hd hij).mono inter_subset_left inter_subset_left
  · rw [Measure.restrict_apply hC] at hinf
    simp_rw [Measure.restrict_apply hC]
    exact h.eq_top_ae (hC.inter hB) hinf

/-! ### The finite construction as a Poisson process -/

lemma measurable_configMeasure : Measurable (configMeasure (α := α)) :=
  Measure.measurable_of_measurable_coe _ fun C hC => by
    simp_rw [configMeasure_apply _ hC]
    exact measurable_from_top.comp (measurable_ptCount_nat hC)

/-- **The finite-intensity process is a Poisson process**: the counting measure of `poissonProcess r ν` is a Poisson
process with intensity `r ν`. -/
theorem isPoissonProcess_configMeasure (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν] :
    IsPoissonProcess (poissonProcess r ν) configMeasure ((r : ℝ≥0∞) • ν) := by
  refine ⟨measurable_configMeasure, fun p C hC => ?_, fun C hC hfin => ?_, fun k C hC hd => ?_,
    fun C _ hinf => absurd hinf (by
      rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top ν C)),
    fun p => haveI := (configMeasure_finite_nat p).1; IsCountingSum.of_finite (configMeasure_finite_nat p).2⟩
  · rw [configMeasure_apply _ hC]; exact ⟨(ptCount C p.1 p.2 : ℕ∞), by simp⟩
  · have e : (fun p : ℕ × (ℕ → α) => configMeasure p C) =
        (fun x : ℝ => ENNReal.ofReal x) ∘ fun p => (ptCount C p.1 p.2 : ℝ) := by
      funext p; simp [configMeasure_apply _ hC]
    rw [e, ← Measure.map_map ENNReal.measurable_ofReal (measurable_poissonProcess_ptCount hC),
      map_poissonProcess_ptCount r ν hC, Measure.map_map ENNReal.measurable_ofReal measurable_from_top]
    have hr : r * (ν C).toNNReal = (((r : ℝ≥0∞) • ν) C).toNNReal := by
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
    rw [hr]
    congr 1
    funext n
    simp
  · have hind := (iIndepFun_poissonProcess_ptCount r ν hC hd).comp (fun _ (x : ℝ) => ENNReal.ofReal x)
      fun _ => ENNReal.measurable_ofReal
    convert hind using 2 with i
    funext p
    simp [configMeasure_apply _ (hC i)]

/-! ### Conditioning on the count -/

/-- **Conditioning on the count** (Last–Penrose, Proposition 3.8, for the restriction to `B`). Let `N` be a Poisson
process with intensity `λ` and `B` measurable with `0 < λ(B) < ∞`. Given `N(B) = n`, the restriction `N|_B` has the
law of `∑_{i<n} δ_{Xᵢ}` for `X₁, …, Xₙ` independent with law `λ[|B] = λ(· ∩ B)/λ(B)`. -/
theorem IsPoissonProcess.cond_restrict [IsProbabilityMeasure P] (h : IsPoissonProcess P N lam) {B : Set α}
    (hB : MeasurableSet B) (h0 : 0 < lam B) (hfin : lam B < ∞) (n : ℕ) :
    haveI := cond_isProbabilityMeasure_of_finite h0.ne' hfin.ne
    (P[|(fun ω => N ω B) ⁻¹' {(n : ℝ≥0∞)}]).map (fun ω => (N ω).restrict B) =
      (Measure.pi fun _ : Fin n => lam[|B]).map (fun x => ∑ i, Measure.dirac (x i)) := by
  have hν : IsProbabilityMeasure (lam[|B]) := cond_isProbabilityMeasure_of_finite h0.ne' hfin.ne
  have : IsFiniteMeasure (lam.restrict B) := isFiniteMeasure_restrict.2 hfin.ne
  set c : ℝ≥0 := (lam B).toNNReal
  have hc : 0 < c := ENNReal.toNNReal_pos h0.ne' hfin.ne
  set Q := poissonProcess c (lam[|B])
  -- the two Poisson processes of intensity `λ|_B`
  have hint : (c : ℝ≥0∞) • lam[|B] = lam.restrict B := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.coe_toNNReal hfin.ne, ENNReal.mul_inv_cancel h0.ne' hfin.ne,
      one_smul]
  have hQ := isPoissonProcess_configMeasure c (lam[|B])
  rw [hint] at hQ
  have hlaw := (h.restrict hB).map_eq hQ
  -- conditioning commutes with the law
  set E : Set (Measure α) := (fun m => m B) ⁻¹' {(n : ℝ≥0∞)}
  have hE : MeasurableSet E := Measure.measurable_coe hB (measurableSet_singleton _)
  have hev : (fun ω => N ω B) ⁻¹' {(n : ℝ≥0∞)} = (fun ω => (N ω).restrict B) ⁻¹' E := by
    ext ω; simp [E, Measure.restrict_apply hB]
  rw [hev, map_cond P (measurable_restrict_of h.1 hB) hE, hlaw,
    ← map_cond Q measurable_configMeasure hE]
  -- under `Q`, all points lie in `B` almost surely, so `{N(B) = n}` is `{n points}`
  have hpts : ∀ᵐ p ∂Q, ∀ i, p.2 i ∈ B := by
    have hs : ∀ᵐ x ∂(sample (lam[|B])), ∀ i, x i ∈ B := by
      rw [ae_all_iff]
      intro i
      have e : (sample (lam[|B])).map (fun x : ℕ → α => x i) = lam[|B] :=
        Measure.infinitePi_map_eval (fun _ : ℕ => lam[|B]) i
      have hB' : ∀ᵐ a ∂(lam[|B]), a ∈ B := ae_cond_mem hB
      rw [← e] at hB'
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hB'
    set Z : Set (ℕ → α) := {x | ¬ ∀ i, x i ∈ B}
    have hZ : sample (lam[|B]) Z = 0 := ae_iff.1 hs
    rw [ae_iff]
    have e : {p : ℕ × (ℕ → α) | ¬ ∀ i, p.2 i ∈ B} = univ ×ˢ Z := by ext p; simp [Z]
    rw [e, Measure.prod_prod, hZ, mul_zero]
  have hae : configMeasure ⁻¹' E =ᵐ[Q] ({n} ×ˢ univ : Set (ℕ × (ℕ → α))) := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hpts] with p hp
    have hcount : ptCount B p.1 p.2 = p.1 := by
      classical
      rw [ptCount, Finset.filter_true_of_mem fun i _ => hp i, Finset.card_range]
    simp [E, configMeasure_apply _ hB, hcount]
  have hcond : Q[|configMeasure ⁻¹' E] = Q[|({n} ×ˢ univ : Set (ℕ × (ℕ → α)))] := by
    simp only [ProbabilityTheory.cond, Measure.restrict_congr_set hae, measure_congr hae]
  rw [hcond]
  set S0 : Set (ℕ × (ℕ → α)) := {n} ×ˢ univ
  have hS0 : MeasurableSet S0 := (measurableSet_singleton n).prod MeasurableSet.univ
  -- given `n` points, the points are i.i.d.
  have hsnd : (Q[|S0]).map Prod.snd = sample (lam[|B]) := by
    ext S hS
    rw [Measure.map_apply measurable_snd hS, ← Set.univ_prod]
    exact cond_poissonProcess_count hc (lam[|B]) n S
  have hfst : ∀ᵐ p ∂(Q[|S0]), configMeasure p = configMeasure (n, p.2) := by
    filter_upwards [ae_cond_mem hS0] with p hp
    obtain ⟨h1, -⟩ := hp
    rw [show p = (p.1, p.2) from rfl, show p.1 = n from h1]
  have hm2 : Measurable fun x : ℕ → α => configMeasure (n, x) := measurable_configMeasure.comp measurable_prodMk_left
  rw [Measure.map_congr hfst, show (fun p : ℕ × (ℕ → α) => configMeasure (n, p.2)) =
      (fun x => configMeasure (n, x)) ∘ Prod.snd from rfl, ← Measure.map_map hm2 measurable_snd, hsnd]
  -- the first `n` coordinates of the i.i.d. sequence
  have hsum : Measurable fun y : Fin n → α => ∑ i, Measure.dirac (y i) :=
    Measure.measurable_of_measurable_coe _ fun C hC => by
      simp_rw [Measure.coe_finsetSum, Finset.sum_apply, Measure.dirac_apply' _ hC]
      exact Finset.measurable_sum _ fun i _ => (measurable_one.indicator hC).comp (measurable_pi_apply i)
  have hconf : (fun x : ℕ → α => configMeasure (n, x)) =
      (fun y : Fin n → α => ∑ i, Measure.dirac (y i)) ∘ fun x i => x (i : ℕ) := by
    funext x
    simp only [configMeasure, Function.comp_apply]
    exact (Finset.sum_range fun i => Measure.dirac (x i))
  rw [hconf, ← Measure.map_map hsum (measurable_pi_iff.2 fun i => measurable_pi_apply _),
    sample, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

end Lightlike.Probability
