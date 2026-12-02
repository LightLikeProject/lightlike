import Mathlib

/-!
# Subcritical Galton–Watson trees are finite

A Galton–Watson tree with offspring law `p` (a probability measure on `ℕ`) is built from an array `ξ k i` of
independent offspring numbers with law `p` (Harris' construction): the `i`-th individual of generation `k` has
`ξ k i` children, so the generation sizes are `Z₀ = 1`, `Z_{k+1} = ∑_{i < Z_k} ξ k i` (`gen`), on the product space
`offspringLaw p` of the array. The tree is finite exactly when some generation is empty; its number of nodes is the
total progeny `∑ₖ Z_k`.

If the mean offspring `m = ∑ n p{n}` is `< 1`, then `E Z_k = m^k` (`lintegral_gen`, since `Z_k` depends only on the
rows `< k` and these are independent of row `k`), so `P(Z_k ≥ 1) ≤ m^k → 0`: the tree is finite almost surely
(`ae_extinct`, `ae_totalProgeny_lt_top`). The Tau Ceti project proves the extinction criterion for its own
`IsGaltonWatson` (`extinctionProb_eq_one_iff`); nothing is taken from it.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace Lightlike.RandomGeometry

variable (p : Measure ℕ) [IsProbabilityMeasure p]

/-- The law of the offspring array `(ξ k i)`: independent, each with law `p`. -/
noncomputable def offspringLaw : Measure (ℕ → ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => p

instance : IsProbabilityMeasure (offspringLaw p) := by unfold offspringLaw; infer_instance

/-- The generation sizes of the Galton–Watson tree: `Z₀ = 1`, `Z_{k+1} = ∑_{i < Z_k} ξ k i`. -/
def gen : ℕ → (ℕ → ℕ → ℕ) → ℕ
  | 0, _ => 1
  | k + 1, ω => ∑ i ∈ range (gen k ω), ω k i

/-- The mean offspring `∑ n p{n}`. -/
noncomputable def meanOffspring : ℝ≥0∞ := ∫⁻ n, (n : ℝ≥0∞) ∂p

/-- The σ-algebra of the first `k` generations' offspring numbers. -/
abbrev past (k : ℕ) : MeasurableSpace (ℕ → ℕ → ℕ) :=
  ⨆ j ∈ Set.Iio k, MeasurableSpace.comap (fun ω : ℕ → ℕ → ℕ => ω j) inferInstance

lemma measurable_sumRange : Measurable fun q : ℕ × (ℕ → ℕ) => ∑ i ∈ range q.1, q.2 i :=
  measurable_from_prod_countable_right (f := fun q : ℕ × (ℕ → ℕ) => ∑ i ∈ range q.1, q.2 i) fun n =>
    show Measurable fun y : ℕ → ℕ => ∑ i ∈ range n, y i from
      Finset.measurable_sum _ fun i _ => measurable_pi_apply i

lemma comap_row_le_past {j k : ℕ} (h : j < k) :
    MeasurableSpace.comap (fun ω : ℕ → ℕ → ℕ => ω j) inferInstance ≤ past k :=
  le_iSup₂ (f := fun j (_ : j ∈ Set.Iio k) => MeasurableSpace.comap (fun ω : ℕ → ℕ → ℕ => ω j) inferInstance) j h

lemma past_mono {k l : ℕ} (h : k ≤ l) : past k ≤ past l :=
  iSup₂_le fun _ hj => comap_row_le_past (lt_of_lt_of_le hj h)

lemma past_le (k : ℕ) : past k ≤ (inferInstance : MeasurableSpace (ℕ → ℕ → ℕ)) :=
  iSup₂_le fun j _ => (measurable_pi_apply j).comap_le

/-- `Z_k` depends only on the first `k` rows of the array. -/
lemma measurable_gen_past (k : ℕ) : Measurable[past k] (gen k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h1 : Measurable[past (k + 1)] (gen k) := ih.mono (past_mono (Nat.le_succ k)) le_rfl
    have h2 : Measurable[past (k + 1)] fun ω : ℕ → ℕ → ℕ => ω k :=
      (Measurable.of_comap_le le_rfl).mono (comap_row_le_past (Nat.lt_succ_self k)) le_rfl
    exact measurable_sumRange.comp (h1.prodMk h2)

lemma measurable_gen (k : ℕ) : Measurable (gen k) := (measurable_gen_past k).mono (past_le k) le_rfl

/-- The rows of the array are independent. -/
lemma iIndep_rows :
    iIndep (fun j => MeasurableSpace.comap (fun ω : ℕ → ℕ → ℕ => ω j) inferInstance) (offspringLaw p) :=
  (iIndepFun_iff_iIndep _ _ _).1 (iIndepFun_infinitePi (P := fun _ : ℕ => Measure.infinitePi fun _ : ℕ => p)
    (X := fun _ x => x) fun _ => measurable_id)

/-- `Z_k` is independent of the offspring numbers of generation `k`. -/
lemma indepFun_gen_row (k i : ℕ) :
    IndepFun (gen k) (fun ω : ℕ → ℕ → ℕ => ω k i) (offspringLaw p) := by
  rw [IndepFun_iff_Indep]
  have hI := indep_iSup_of_disjoint (fun j => (measurable_pi_apply j).comap_le) (iIndep_rows p)
    (S := Set.Iio k) (T := {k}) (by simp)
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI ?_) ?_
  · exact measurable_iff_comap_le.1 (measurable_gen_past k)
  · refine measurable_iff_comap_le.1 ?_
    refine ((measurable_pi_apply i).comp (Measurable.of_comap_le le_rfl)).mono ?_ le_rfl
    exact le_iSup₂ (f := fun j (_ : j ∈ ({k} : Set ℕ)) =>
      MeasurableSpace.comap (fun ω : ℕ → ℕ → ℕ => ω j) inferInstance) k rfl

/-- Each offspring number has the law `p`. -/
lemma map_entry (k i : ℕ) : (offspringLaw p).map (fun ω : ℕ → ℕ → ℕ => ω k i) = p := by
  rw [show (fun ω : ℕ → ℕ → ℕ => ω k i) = (fun r : ℕ → ℕ => r i) ∘ (fun ω => ω k) from rfl,
    ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply k), offspringLaw,
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

lemma natCast_eq_tsum (n : ℕ) : (n : ℝ≥0∞) = ∑' i : ℕ, if i < n then 1 else 0 := by
  rw [tsum_eq_sum (s := range n) fun i hi => by simp only [mem_range] at hi; simp [hi]]
  rw [sum_congr rfl (fun i hi => by simp [mem_range.1 hi] :
    ∀ i ∈ range n, (if i < n then (1 : ℝ≥0∞) else 0) = 1)]
  simp

/-- **The mean generation size**: `E Z_{k+1} = m E Z_k`. -/
lemma lintegral_gen_succ (k : ℕ) :
    ∫⁻ ω, (gen (k + 1) ω : ℝ≥0∞) ∂offspringLaw p = meanOffspring p * ∫⁻ ω, (gen k ω : ℝ≥0∞) ∂offspringLaw p := by
  set P := offspringLaw p
  have hpt : ∀ ω : ℕ → ℕ → ℕ, (gen (k + 1) ω : ℝ≥0∞) =
      ∑' i, (if i < gen k ω then (1 : ℝ≥0∞) else 0) * (ω k i : ℝ≥0∞) := fun ω => by
    simp only [gen, Nat.cast_sum]
    rw [tsum_eq_sum (s := range (gen k ω)) fun i hi => by simp only [mem_range] at hi; simp [hi]]
    exact sum_congr rfl fun i hi => by simp only [mem_range] at hi; simp [hi]
  have hf : ∀ i, Measurable fun ω : ℕ → ℕ → ℕ => (if i < gen k ω then (1 : ℝ≥0∞) else 0) := fun i =>
    Measurable.ite (measurableSet_lt measurable_const (measurable_gen k)) measurable_const measurable_const
  have hg : ∀ i, Measurable fun ω : ℕ → ℕ → ℕ => (ω k i : ℝ≥0∞) := fun i =>
    measurable_from_top.comp ((measurable_pi_apply i).comp (measurable_pi_apply k))
  have hterm : ∀ i, ∫⁻ ω, (if i < gen k ω then (1 : ℝ≥0∞) else 0) * (ω k i : ℝ≥0∞) ∂P =
      (∫⁻ ω, (if i < gen k ω then (1 : ℝ≥0∞) else 0) ∂P) * meanOffspring p := fun i => by
    have hind : IndepFun (fun ω : ℕ → ℕ → ℕ => (if i < gen k ω then (1 : ℝ≥0∞) else 0))
        (fun ω : ℕ → ℕ → ℕ => (ω k i : ℝ≥0∞)) P :=
      (indepFun_gen_row p k i).comp (φ := fun n : ℕ => if i < n then (1 : ℝ≥0∞) else 0)
        (ψ := fun n : ℕ => (n : ℝ≥0∞)) measurable_from_top measurable_from_top
    rw [show (fun ω : ℕ → ℕ → ℕ => (if i < gen k ω then (1 : ℝ≥0∞) else 0) * (ω k i : ℝ≥0∞)) =
        (fun ω : ℕ → ℕ → ℕ => (if i < gen k ω then (1 : ℝ≥0∞) else 0)) *
          (fun ω : ℕ → ℕ → ℕ => (ω k i : ℝ≥0∞)) from rfl,
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hf i) (hg i) hind]
    congr 1
    rw [meanOffspring, ← map_entry p k i, lintegral_map measurable_from_top ((measurable_pi_apply i).comp (measurable_pi_apply k))]
  rw [lintegral_congr hpt, lintegral_tsum (f := fun i ω => (if i < gen k ω then (1 : ℝ≥0∞) else 0) * (ω k i : ℝ≥0∞))
    fun i => ((hf i).mul (hg i)).aemeasurable]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← lintegral_tsum (f := fun i ω => (if i < gen k ω then (1 : ℝ≥0∞) else 0))
    fun i => (hf i).aemeasurable, mul_comm]
  congr 1
  exact lintegral_congr fun ω => (natCast_eq_tsum (gen k ω)).symm

/-- **The mean generation sizes**: `E Z_k = m^k`. -/
theorem lintegral_gen (k : ℕ) : ∫⁻ ω, (gen k ω : ℝ≥0∞) ∂offspringLaw p = meanOffspring p ^ k := by
  induction k with
  | zero => simp [gen]
  | succ k ih => rw [lintegral_gen_succ, ih, pow_succ, mul_comm]

lemma gen_eq_zero_of_le {ω : ℕ → ℕ → ℕ} {k l : ℕ} (h : gen k ω = 0) (hkl : k ≤ l) : gen l ω = 0 := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l _ ih => simp [gen, ih]

/-- **A subcritical Galton–Watson tree dies out almost surely**: if `m < 1`, almost surely some generation is
empty. -/
theorem ae_extinct (hm : meanOffspring p < 1) : ∀ᵐ ω ∂offspringLaw p, ∃ k, gen k ω = 0 := by
  set P := offspringLaw p
  have hP : ∀ k, P {ω | 1 ≤ gen k ω} ≤ meanOffspring p ^ k := fun k => by
    have h := mul_meas_ge_le_lintegral (μ := P) (f := fun ω => (gen k ω : ℝ≥0∞))
      (measurable_from_top.comp (measurable_gen k)) 1
    rw [one_mul, lintegral_gen] at h
    simpa only [Nat.one_le_cast] using h
  rw [ae_iff]
  have hset : {ω | ¬ ∃ k, gen k ω = 0} ⊆ ⋂ k, {ω | 1 ≤ gen k ω} := fun ω hω =>
    Set.mem_iInter.2 fun k => Nat.one_le_iff_ne_zero.2 fun h => hω ⟨k, h⟩
  refine le_antisymm ?_ bot_le
  refine ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hm) fun k => ?_
  exact (measure_mono (hset.trans (Set.iInter_subset _ k))).trans (hP k)

/-- **A subcritical Galton–Watson tree is finite almost surely**: its total progeny `∑ₖ Z_k`, the number of its
nodes, is finite. -/
theorem ae_totalProgeny_lt_top (hm : meanOffspring p < 1) :
    ∀ᵐ ω ∂offspringLaw p, ∑' k, (gen k ω : ℝ≥0∞) < ∞ := by
  filter_upwards [ae_extinct p hm] with ω ⟨k, hk⟩
  rw [tsum_eq_sum (s := range k) fun j hj => by
    simp only [mem_range, not_lt] at hj; simp [gen_eq_zero_of_le hk hj]]
  exact ENNReal.sum_lt_top.2 fun j _ => ENNReal.natCast_lt_top _

end Lightlike.RandomGeometry
