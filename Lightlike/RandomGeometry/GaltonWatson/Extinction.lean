import Mathlib

/-!
# Subcritical and critical Galton–Watson trees are finite

A Galton–Watson tree with offspring law `p` (a probability measure on `ℕ`) is built from an array `ξ k i` of
independent offspring numbers with law `p` (Harris' construction): the `i`-th individual of generation `k` has
`ξ k i` children, so the generation sizes are `Z₀ = 1`, `Z_{k+1} = ∑_{i < Z_k} ξ k i` (`gen`), on the product space
`offspringLaw p` of the array. The tree is finite exactly when some generation is empty; its number of nodes is the
total progeny `∑ₖ Z_k`.

If the mean offspring `m = ∑ n p{n}` is `< 1`, then `E Z_k = m^k` (`lintegral_gen`, since `Z_k` depends only on the
rows `< k` and these are independent of row `k`), so `P(Z_k ≥ 1) ≤ m^k → 0`: the tree is finite almost surely
(`ae_extinct`, `ae_totalProgeny_lt_top`). The same holds in the critical case `m = 1`, for every `p` other than the point
mass at `1` (`ae_extinct_of_le_one`, `ae_totalProgeny_lt_top_of_le_one`, below), by the generating function. The Tau Ceti project proves the extinction criterion for its own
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

/-!
## Critical Galton–Watson trees are finite

A Galton–Watson tree whose offspring law `p` has mean `m ≤ 1` and is not the point mass at `1` dies out almost
surely, and its total progeny is finite (`ae_extinct_of_le_one`, `ae_totalProgeny_lt_top_of_le_one`). This is the
statement "T is finite a.s. if E ξ ⩽ 1" of Janson (2011), §2, including the critical case `m = 1`; the subcritical
case `m < 1` is `ae_extinct`.

The proof is the generating-function argument. With `f(s) = ∑ₙ p{n} sⁿ`, the conditional law of `Z_{k+1}` given
the first `k` generations gives `E s^{Z_{k+1}} = E f(s)^{Z_k}` (`lintegral_pow_gen_succ`), so the extinction
probabilities `q_k = P(Z_k = 0)` satisfy `q_{k+1} = f(q_k)` with `q_0 = 0` (`measure_gen_eq_zero`). They increase
to a fixed point of `f` in `[0, 1]`. Since `1 - sⁿ ≤ n (1 - s)` with equality only for `n ≤ 1`, we have
`1 - f(s) < 1 - s` for `s < 1` unless `p` is the point mass at `1` (`lt_pgf`), so the fixed point is `1`.

Control: for the point mass at `1` every generation has exactly one individual (`gen_dirac_one`), so the
hypothesis `p ≠ δ₁` cannot be dropped.
-/
/-- The probability generating function `f(s) = ∑ₙ p{n} sⁿ` of the offspring law, for `s ∈ [0, 1]`. -/
noncomputable def pgf (s : ℝ≥0∞) : ℝ≥0∞ := ∫⁻ n, s ^ n ∂p

/-- `Z_k` is independent of the whole row `k` of the array. -/
lemma indepFun_gen_row_pi (k : ℕ) :
    IndepFun (gen k) (fun ω : ℕ → ℕ → ℕ => ω k) (offspringLaw p) := by
  rw [IndepFun_iff_Indep]
  have hI := indep_iSup_of_disjoint (fun j => (measurable_pi_apply j).comap_le) (iIndep_rows p)
    (S := Set.Iio k) (T := {k}) (by simp)
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI ?_) ?_
  · exact measurable_iff_comap_le.1 (measurable_gen_past k)
  · exact le_iSup₂ (f := fun j (_ : j ∈ ({k} : Set ℕ)) =>
      MeasurableSpace.comap (fun ω : ℕ → ℕ → ℕ => ω j) inferInstance) k rfl

/-- The sum of the first `n` independent offspring numbers has generating function `f(s)ⁿ`. -/
lemma lintegral_pow_sum_row (s : ℝ≥0∞) (n : ℕ) :
    ∫⁻ r : ℕ → ℕ, s ^ ∑ i ∈ range n, r i ∂(Measure.infinitePi fun _ : ℕ => p) = pgf p s ^ n := by
  have hX : iIndepFun (fun (i : ℕ) (r : ℕ → ℕ) => s ^ r i) (Measure.infinitePi fun _ : ℕ => p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => p) (X := fun _ (m : ℕ) => s ^ m) fun _ => measurable_from_top
  have hmeas : ∀ i : ℕ, Measurable fun r : ℕ → ℕ => s ^ r i := fun i =>
    (measurable_from_top (f := fun m : ℕ => s ^ m)).comp (measurable_pi_apply i)
  have hcoord : ∀ i : ℕ, ∫⁻ r : ℕ → ℕ, s ^ r i ∂(Measure.infinitePi fun _ : ℕ => p) = pgf p s := fun i => by
    have h := lintegral_map (μ := Measure.infinitePi fun _ : ℕ => p) (f := fun m : ℕ => s ^ m)
      measurable_from_top (measurable_pi_apply i)
    rw [Measure.infinitePi_map_eval] at h
    exact h.symm
  calc ∫⁻ r : ℕ → ℕ, s ^ ∑ i ∈ range n, r i ∂(Measure.infinitePi fun _ : ℕ => p)
      = ∫⁻ r : ℕ → ℕ, ∏ i ∈ range n, s ^ r i ∂(Measure.infinitePi fun _ : ℕ => p) :=
        lintegral_congr fun r => (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ = ∏ i ∈ range n, ∫⁻ r : ℕ → ℕ, s ^ r i ∂(Measure.infinitePi fun _ : ℕ => p) :=
        lintegral_prod_eq_prod_lintegral_of_indepFun (range n) (fun (i : ℕ) (r : ℕ → ℕ) => s ^ r i) hX hmeas
    _ = pgf p s ^ n := by rw [prod_congr rfl fun i _ => hcoord i, prod_const, card_range]

/-- **The generating function of the next generation**: `E s^{Z_{k+1}} = E f(s)^{Z_k}`. -/
theorem lintegral_pow_gen_succ (s : ℝ≥0∞) (k : ℕ) :
    ∫⁻ ω, s ^ gen (k + 1) ω ∂offspringLaw p = ∫⁻ ω, pgf p s ^ gen k ω ∂offspringLaw p := by
  have hpair : Measurable fun ω : ℕ → ℕ → ℕ => (gen k ω, ω k) :=
    (measurable_gen k).prodMk (measurable_pi_apply k)
  have hF : Measurable fun q : ℕ × (ℕ → ℕ) => s ^ ∑ i ∈ range q.1, q.2 i :=
    (measurable_from_top (f := fun m : ℕ => s ^ m)).comp measurable_sumRange
  have hrow : (offspringLaw p).map (fun ω : ℕ → ℕ → ℕ => ω k) = Measure.infinitePi fun _ : ℕ => p := by
    rw [offspringLaw, Measure.infinitePi_map_eval]
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map (measurable_gen k).aemeasurable
    (measurable_pi_apply k).aemeasurable).1 (indepFun_gen_row_pi p k)
  have hgen : ∀ ω : ℕ → ℕ → ℕ, gen (k + 1) ω = ∑ i ∈ range (gen k ω), ω k i := fun ω => rfl
  have h1 : ∫⁻ ω, s ^ gen (k + 1) ω ∂offspringLaw p =
      ∫⁻ q, s ^ ∑ i ∈ range q.1, q.2 i ∂((offspringLaw p).map fun ω => (gen k ω, ω k)) := by
    rw [lintegral_map hF hpair]
    exact lintegral_congr fun ω => by rw [hgen ω]
  have h2 : ∫⁻ q, s ^ ∑ i ∈ range q.1, q.2 i
      ∂(((offspringLaw p).map (gen k)).prod ((offspringLaw p).map fun ω : ℕ → ℕ → ℕ => ω k)) =
      ∫⁻ n, ∫⁻ r : ℕ → ℕ, s ^ ∑ i ∈ range n, r i ∂((offspringLaw p).map fun ω : ℕ → ℕ → ℕ => ω k)
        ∂((offspringLaw p).map (gen k)) :=
    lintegral_prod _ hF.aemeasurable
  rw [h1, hjoint, h2, hrow]
  have h3 : ∀ n : ℕ, ∫⁻ r : ℕ → ℕ, s ^ ∑ i ∈ range n, r i ∂(Measure.infinitePi fun _ : ℕ => p) = pgf p s ^ n :=
    lintegral_pow_sum_row p s
  rw [lintegral_congr h3, lintegral_map (measurable_from_top (f := fun n : ℕ => pgf p s ^ n)) (measurable_gen k)]

/-- **The generating function of `Z_k`**: `E t^{Z_k} = f^[k](t)`. -/
lemma lintegral_pow_gen (k : ℕ) (t : ℝ≥0∞) :
    ∫⁻ ω, t ^ gen k ω ∂offspringLaw p = (pgf p)^[k] t := by
  induction k generalizing t with
  | zero => simp [gen]
  | succ k ih => rw [lintegral_pow_gen_succ, ih, Function.iterate_succ_apply]

/-- **The extinction probabilities iterate the generating function**: `P(Z_k = 0) = f^[k](0)`. -/
theorem measure_gen_eq_zero (k : ℕ) :
    offspringLaw p {ω | gen k ω = 0} = (pgf p)^[k] 0 := by
  rw [← lintegral_pow_gen p k 0]
  have h : ∀ ω : ℕ → ℕ → ℕ, (0 : ℝ≥0∞) ^ gen k ω = Set.indicator {ω | gen k ω = 0} 1 ω := fun ω => by
    by_cases h : gen k ω = 0
    · simp [h]
    · simp [h, zero_pow h]
  rw [lintegral_congr h]
  exact (lintegral_indicator_one (measurable_gen k (measurableSet_singleton 0))).symm

/-- Bernoulli's inequality on the nonnegative reals: `1 ≤ xⁿ + n (1 - x)`. -/
lemma one_le_pow_add_mul (x : ℝ) (hx0 : 0 ≤ x) (n : ℕ) : 1 ≤ x ^ n + n * (1 - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : x * 1 ≤ x * (x ^ n + n * (1 - x)) := mul_le_mul_of_nonneg_left ih hx0
    have h2 : 0 ≤ (n : ℝ) * (1 - x) ^ 2 := by positivity
    rw [pow_succ']
    push_cast
    nlinarith [h1, h2]

/-- The strict form of Bernoulli's inequality: `1 < xⁿ + n (1 - x)` for `0 ≤ x < 1` and `n ≥ 2`. -/
lemma one_lt_pow_add_mul (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) (hn : 2 ≤ n) :
    1 < x ^ n + n * (1 - x) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have ih := one_le_pow_add_mul x hx0 m
  have h1 : x * 1 ≤ x * (x ^ m + m * (1 - x)) := mul_le_mul_of_nonneg_left ih hx0
  have h2 : 0 < (m : ℝ) * (1 - x) ^ 2 :=
    mul_pos (by exact_mod_cast (by omega : 0 < m)) (pow_pos (by linarith) 2)
  rw [pow_succ']
  push_cast
  nlinarith [h1, h2]

/-- The extended-real form of the identity `xⁿ + n (1 - x) = ofReal (xⁿ + n (1 - x))` on `[0, 1]`. -/
lemma pow_add_mul_ofReal {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    ENNReal.ofReal x ^ n + n * (1 - ENNReal.ofReal x) = ENNReal.ofReal (x ^ n + n * (1 - x)) := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.2 hx1
  rw [ENNReal.ofReal_add (pow_nonneg hx0 n) (mul_nonneg n.cast_nonneg h1x), ENNReal.ofReal_pow hx0,
    ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_sub 1 hx0, ENNReal.ofReal_one]

/-- Bernoulli's inequality in `ℝ≥0∞`: `1 ≤ sⁿ + n (1 - s)` for `s ≤ 1`. -/
lemma one_le_pow_add_mul_ennreal {s : ℝ≥0∞} (hs : s ≤ 1) (n : ℕ) : 1 ≤ s ^ n + n * (1 - s) := by
  obtain ⟨x, hx0, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ s = ENNReal.ofReal x :=
    ⟨s.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hs)).symm⟩
  rw [pow_add_mul_ofReal hx0 (ENNReal.ofReal_le_one.1 hs), ENNReal.one_le_ofReal]
  exact one_le_pow_add_mul x hx0 n

/-- Strict Bernoulli inequality in `ℝ≥0∞`: `1 < sⁿ + n (1 - s)` for `s < 1` and `n ≥ 2`. -/
lemma one_lt_pow_add_mul_ennreal {s : ℝ≥0∞} (hs : s < 1) {n : ℕ} (hn : 2 ≤ n) :
    1 < s ^ n + n * (1 - s) := by
  obtain ⟨x, hx0, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ s = ENNReal.ofReal x :=
    ⟨s.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hs.ne_top).symm⟩
  have hx1 : x < 1 := ENNReal.ofReal_lt_one.1 hs
  rw [pow_add_mul_ofReal hx0 hx1.le, ENNReal.one_lt_ofReal]
  exact one_lt_pow_add_mul x hx0 hx1 n hn

/-- **`1 - f(s) < 1 - s` below `1`**: if the mean offspring is at most `1` and `p` is not the point mass at `1`,
then `f(s) > s` for every `s < 1`. -/
theorem lt_pgf (hm : meanOffspring p ≤ 1) (h1 : p {1} ≠ 1) {s : ℝ≥0∞} (hs : s < 1) : s < pgf p s := by
  have hst : s + (1 - s) = 1 := add_tsub_cancel_of_le hs.le
  have ht0 : (1 - s) ≠ 0 := (tsub_pos_of_lt hs).ne'
  have htt : (1 - s) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hint : ∫⁻ n, (s ^ n + n * (1 - s)) ∂p = pgf p s + meanOffspring p * (1 - s) := by
    rw [lintegral_add_left (f := fun n : ℕ => s ^ n) measurable_from_top,
      lintegral_mul_const _ (measurable_from_top (f := fun n : ℕ => (n : ℝ≥0∞)))]
    rfl
  have hle : 1 ≤ pgf p s + meanOffspring p * (1 - s) := by
    calc (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂p := by simp
      _ ≤ ∫⁻ n, (s ^ n + n * (1 - s)) ∂p := lintegral_mono fun n => one_le_pow_add_mul_ennreal hs.le n
      _ = _ := hint
  by_cases hm1 : meanOffspring p < 1
  · by_contra hcon
    have hcon' : pgf p s ≤ s := not_lt.1 hcon
    have hlt : pgf p s + meanOffspring p * (1 - s) < s + (1 - s) := by
      calc pgf p s + meanOffspring p * (1 - s) ≤ s + meanOffspring p * (1 - s) := by gcongr
        _ < s + (1 - s) := by
          refine ENNReal.add_lt_add_left hs.ne_top ?_
          calc meanOffspring p * (1 - s) = (1 - s) * meanOffspring p := mul_comm _ _
            _ < (1 - s) * 1 := ENNReal.mul_lt_mul_right ht0 htt hm1
            _ = 1 - s := mul_one _
    rw [hst] at hlt
    exact absurd hle (not_le.2 hlt)
  · have hm' : meanOffspring p = 1 := le_antisymm hm (not_lt.1 hm1)
    have hge2 : p {n | 2 ≤ n} ≠ 0 := by
      intro h0
      have hae : ∀ᵐ n ∂p, n < 2 := by
        rw [ae_iff]
        show p {a | ¬ a < 2} = 0
        simp only [not_lt]
        exact h0
      have hmean : meanOffspring p = p {1} := by
        rw [meanOffspring]
        calc ∫⁻ n, (n : ℝ≥0∞) ∂p = ∫⁻ n, Set.indicator {1} (1 : ℕ → ℝ≥0∞) n ∂p := by
              refine lintegral_congr_ae (hae.mono fun n hn => ?_)
              interval_cases n <;> simp
          _ = p {1} := lintegral_indicator_one (measurableSet_singleton 1)
      exact h1 (hmean.symm.trans hm')
    have hlt : ∫⁻ _, (1 : ℝ≥0∞) ∂p < ∫⁻ n, (s ^ n + n * (1 - s)) ∂p :=
      lintegral_strict_mono_of_ae_le_of_ae_lt_on measurable_from_top.aemeasurable (by simp)
        (ae_of_all _ fun n => one_le_pow_add_mul_ennreal hs.le n) hge2
        (ae_of_all _ fun n hn => one_lt_pow_add_mul_ennreal hs hn)
    rw [hint, hm', one_mul, lintegral_const, measure_univ, mul_one] at hlt
    have hlt' : s + (1 - s) < pgf p s + (1 - s) := by rwa [hst]
    exact (ENNReal.add_lt_add_iff_right htt).1 hlt'

/-- **A Galton–Watson tree with mean offspring at most `1` dies out almost surely**, unless every individual has
exactly one child (Janson 2011, §2: "T is finite a.s. if E ξ ⩽ 1"). -/
theorem ae_extinct_of_le_one (hm : meanOffspring p ≤ 1) (h1 : p {1} ≠ 1) :
    ∀ᵐ ω ∂offspringLaw p, ∃ k, gen k ω = 0 := by
  have hmono : Monotone (pgf p) := fun a b hab => lintegral_mono fun n => by gcongr
  have hqmono : Monotone fun k : ℕ => (pgf p)^[k] 0 := hmono.monotone_iterate_of_le_map zero_le
  have hqP : ∀ k, (pgf p)^[k] 0 = offspringLaw p {ω | gen k ω = 0} := fun k =>
    (measure_gen_eq_zero p k).symm
  have hs : Monotone fun k : ℕ => {ω : ℕ → ℕ → ℕ | gen k ω = 0} := fun a b hab ω hω =>
    gen_eq_zero_of_le hω hab
  have hA : offspringLaw p (⋃ k, {ω | gen k ω = 0}) = ⨆ k, (pgf p)^[k] 0 := by
    rw [hs.measure_iUnion]
    exact iSup_congr fun k => (hqP k).symm
  have hfix : pgf p (⨆ k, (pgf p)^[k] 0) = ⨆ k, (pgf p)^[k] 0 := by
    calc pgf p (⨆ k, (pgf p)^[k] 0) = ∫⁻ n, ⨆ k, ((pgf p)^[k] 0) ^ n ∂p :=
          lintegral_congr fun n => ENNReal.iSup_pow (fun k => (pgf p)^[k] 0) n
      _ = ⨆ k, ∫⁻ n, ((pgf p)^[k] 0) ^ n ∂p := by
          refine lintegral_iSup (fun k => measurable_from_top) fun a b hab n => ?_
          show ((pgf p)^[a] 0) ^ n ≤ ((pgf p)^[b] 0) ^ n
          have := hqmono hab
          gcongr
      _ = ⨆ k, (pgf p)^[k + 1] 0 :=
          iSup_congr fun k => (Function.iterate_succ_apply' (pgf p) k 0).symm
      _ = ⨆ k, (pgf p)^[k] 0 := hqmono.iSup_nat_add 1
  have hQle : (⨆ k, (pgf p)^[k] 0) ≤ 1 := iSup_le fun k => by rw [hqP]; exact prob_le_one
  have hQ1 : (⨆ k, (pgf p)^[k] 0) = 1 := by
    by_contra hne
    exact (lt_pgf p hm h1 (lt_of_le_of_ne hQle hne)).ne' hfix
  have hmeas : MeasurableSet (⋃ k, {ω : ℕ → ℕ → ℕ | gen k ω = 0}) :=
    MeasurableSet.iUnion fun k => measurable_gen k (measurableSet_singleton 0)
  have hset : {ω : ℕ → ℕ → ℕ | ¬ ∃ k, gen k ω = 0} = (⋃ k, {ω : ℕ → ℕ → ℕ | gen k ω = 0})ᶜ := by
    ext ω
    simp
  rw [ae_iff, hset]
  exact (prob_compl_eq_zero_iff hmeas).2 (hA.trans hQ1)

/-- **A Galton–Watson tree with mean offspring at most `1` is finite almost surely**, unless `p = δ₁`. -/
theorem ae_totalProgeny_lt_top_of_le_one (hm : meanOffspring p ≤ 1) (h1 : p {1} ≠ 1) :
    ∀ᵐ ω ∂offspringLaw p, ∑' k, (gen k ω : ℝ≥0∞) < ∞ := by
  filter_upwards [ae_extinct_of_le_one p hm h1] with ω ⟨k, hk⟩
  rw [tsum_eq_sum (s := range k) fun j hj => by
    simp only [mem_range, not_lt] at hj; simp [gen_eq_zero_of_le hk hj]]
  exact ENNReal.sum_lt_top.2 fun j _ => ENNReal.natCast_lt_top _

/-- **Control: the point mass at `1` never dies out**: every generation has exactly one individual, almost surely. -/
theorem gen_dirac_one (k : ℕ) : ∀ᵐ ω ∂offspringLaw (Measure.dirac 1), gen k ω = 1 := by
  have hentry : ∀ᵐ ω ∂offspringLaw (Measure.dirac 1), ∀ k i, ω k i = 1 := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro i
    have h2 : ∀ᵐ n ∂(offspringLaw (Measure.dirac 1)).map (fun ω : ℕ → ℕ → ℕ => ω k i), n = 1 := by
      rw [map_entry]
      exact (ae_dirac_iff (a := 1) (p := fun n : ℕ => n = 1) (measurableSet_singleton 1)).2 rfl
    exact ae_of_ae_map ((measurable_pi_apply i).comp (measurable_pi_apply k)).aemeasurable h2
  filter_upwards [hentry] with ω hω
  induction k with
  | zero => simp [gen]
  | succ k ih => rw [show gen (k + 1) ω = ∑ i ∈ range (gen k ω), ω k i from rfl, ih, sum_range_one, hω]

end Lightlike.RandomGeometry
