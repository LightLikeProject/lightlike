import Lightlike.RandomGeometry.GaltonWatson.Lagrange
import Mathlib.Probability.CentralLimitTheorem

/-!
# A local limit theorem for powers of a probability generating function

For a probability law `q` on `ℕ`, `[xᵏ] P(x)ⁿ`, `P(x) = ∑ⱼ qⱼ xʲ`, is the probability that a sum of `n` independent
`q`-distributed numbers equals `k`. It is the `k`-th Fourier coefficient of `P(e^{it})ⁿ`
(`coeff_pow_eq_integral`). If `q₀ > 0`, the support of `q` has greatest common divisor `1`, and `q` has mean `μ` and
finite variance `s² > 0`, then `√n [x^{kₙ}] P(x)ⁿ → 1/√(2π s²)` whenever `(kₙ − nμ)/√n → 0` (`localLimit`): the
local limit theorem, proved by dominated convergence from the Taylor expansion of the characteristic function.
-/

open PowerSeries Finset Filter Asymptotics MeasureTheory Complex ProbabilityTheory
open scoped Topology Real

namespace Lightlike.RandomGeometry

/-! ### Fourier coefficients of absolutely convergent series -/

/-- The trigonometric series `∑ₘ cₘ e^{imt}`. -/
noncomputable def trig (c : ℕ → ℂ) (t : ℝ) : ℂ := ∑' m : ℕ, c m * exp (m * t * I)

lemma norm_exp_nat_mul (m : ℕ) (t : ℝ) : ‖exp (m * t * I)‖ = 1 := by
  rw [show (m : ℂ) * t * I = ((m * t : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

lemma norm_exp_neg_nat_mul (m : ℕ) (t : ℝ) : ‖exp (-(m * t * I))‖ = 1 := by
  rw [show -((m : ℂ) * t * I) = ((-(m * t) : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

lemma integral_exp_int (j : ℤ) :
    ∫ t in (-π)..π, exp (j * t * I) = if j = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hj
  · subst hj; simp; ring
  · have hc : (j : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hj) I_ne_zero
    have h := integral_exp_mul_complex (a := -π) (b := π) hc
    simp only [show ∀ t : ℝ, (j : ℂ) * t * I = j * I * t from fun t => by ring]
    rw [h]
    have h2 : exp (j * I * π) = exp (j * I * ((-π : ℝ) : ℂ)) := by
      have := exp_int_mul_two_pi_mul_I j
      rw [show (j : ℂ) * I * π = j * I * ((-π : ℝ) : ℂ) + j * (2 * π * I) by push_cast; ring, exp_add, this,
        mul_one]
    rw [h2, sub_self, zero_div]

lemma integral_exp_nat_sub (m k : ℕ) :
    ∫ t in (-π)..π, exp (m * t * I) * exp (-(k * t * I)) = if m = k then (2 * π : ℂ) else 0 := by
  have h : ∀ t : ℝ, exp (m * t * I) * exp (-(k * t * I)) = exp (((m - k : ℤ) : ℂ) * t * I) := fun t => by
    rw [← exp_add]; push_cast; ring_nf
  simp only [h, integral_exp_int]
  congr 1
  simp only [sub_eq_zero, Nat.cast_inj]

/-- **The Fourier coefficients of an absolutely convergent trigonometric series**:
`∫_{−π}^{π} (∑ₘ cₘ e^{imt}) e^{−ikt} dt = 2π cₖ`. -/
theorem integral_trig_mul (c : ℕ → ℂ) (hc : Summable fun m => ‖c m‖) (k : ℕ) :
    ∫ t in (-π)..π, trig c t * exp (-(k * t * I)) = 2 * π * c k := by
  have hsum : HasSum (fun m => ∫ t in (-π)..π, c m * exp (m * t * I) * exp (-(k * t * I)))
      (∫ t in (-π)..π, trig c t * exp (-(k * t * I))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun m _ => ‖c m‖) (fun m => ?_)
      (fun m => ae_of_all _ fun t _ => ?_) (ae_of_all _ fun t _ => hc) intervalIntegrable_const
      (ae_of_all _ fun t _ => ?_)
    · exact (by fun_prop : Continuous fun t : ℝ => c m * exp (m * t * I) * exp (-(k * t * I))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_exp_nat_mul, norm_exp_neg_nat_mul, mul_one, mul_one]
    · rw [trig, ← tsum_mul_right]
      refine (Summable.of_norm_bounded hc fun m => ?_).hasSum
      rw [norm_mul, norm_mul, norm_exp_nat_mul, norm_exp_neg_nat_mul, mul_one, mul_one]
  have hterm : ∀ m, ∫ t in (-π)..π, c m * exp (m * t * I) * exp (-(k * t * I)) =
      if m = k then 2 * π * c k else 0 := fun m => by
    simp only [mul_assoc (c m), intervalIntegral.integral_const_mul, integral_exp_nat_sub]
    split_ifs with h
    · subst h; ring
    · simp
  rw [← hsum.tsum_eq]
  simp only [hterm, tsum_ite_eq]

/-- Two absolutely convergent trigonometric series with the same sum everywhere have the same coefficients. -/
theorem trig_injective {c c' : ℕ → ℂ} (hc : Summable fun m => ‖c m‖) (hc' : Summable fun m => ‖c' m‖)
    (h : ∀ t, trig c t = trig c' t) : c = c' := by
  funext k
  have e := (integral_trig_mul c hc k).symm.trans ((by simp only [h] : _ = _).trans (integral_trig_mul c' hc' k))
  have hπ : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  exact mul_left_cancel₀ hπ e

/-! ### Powers of a power series with summable coefficients -/

/-- The coefficients of `Φ(x)ⁿ`, `Φ(x) = ∑ qⱼ xʲ`, as complex numbers. -/
noncomputable def powCoeff (q : ℕ → ℝ) (n m : ℕ) : ℂ := ((coeff m (phi q ^ n) : ℝ) : ℂ)

lemma powCoeff_zero (q : ℕ → ℝ) (m : ℕ) : powCoeff q 0 m = if m = 0 then 1 else 0 := by
  simp [powCoeff, coeff_one]; split_ifs <;> simp

lemma powCoeff_succ (q : ℕ → ℝ) (n m : ℕ) :
    powCoeff q (n + 1) m = ∑ kl ∈ antidiagonal m, powCoeff q n kl.1 * (q kl.2 : ℂ) := by
  simp [powCoeff, pow_succ, coeff_mul, phi]

lemma powCoeff_nonneg {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (n m : ℕ) : 0 ≤ coeff m (phi q ^ n) := by
  induction n generalizing m with
  | zero => simp [coeff_one]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, coeff_mul]
    exact sum_nonneg fun kl _ => mul_nonneg (ih _) (by simpa [phi] using hq kl.2)

/-- **`Φ(e^{it})ⁿ = ∑ₘ [xᵐ] Φⁿ e^{imt}`**, with absolutely summable coefficients. -/
theorem trig_powCoeff (q : ℕ → ℝ) (hq : Summable fun j => ‖(q j : ℂ)‖) (n : ℕ) :
    Summable (fun m => ‖powCoeff q n m‖) ∧ ∀ t, trig (powCoeff q n) t = trig (fun j => (q j : ℂ)) t ^ n := by
  induction n with
  | zero =>
    refine ⟨?_, fun t => ?_⟩
    · refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
      simp only [mem_singleton] at hm
      simp [powCoeff_zero, hm]
    · rw [pow_zero, trig, tsum_eq_single 0 fun m hm => by simp [powCoeff_zero, hm]]
      simp [powCoeff_zero]
  | succ n ih =>
    obtain ⟨hs, ht⟩ := ih
    have hf : ∀ t : ℝ, Summable fun m => ‖powCoeff q n m * exp (m * t * I)‖ := fun t => by
      simpa only [norm_mul, norm_exp_nat_mul, mul_one] using hs
    have hg : ∀ t : ℝ, Summable fun j => ‖(q j : ℂ) * exp (j * t * I)‖ := fun t => by
      simpa only [norm_mul, norm_exp_nat_mul, mul_one] using hq
    have hprod : ∀ t : ℝ, ∀ m, ∑ kl ∈ antidiagonal m, powCoeff q n kl.1 * exp (kl.1 * t * I) *
        ((q kl.2 : ℂ) * exp (kl.2 * t * I)) = powCoeff q (n + 1) m * exp (m * t * I) := fun t m => by
      rw [powCoeff_succ, sum_mul]
      refine sum_congr rfl fun kl hkl => ?_
      rw [mem_antidiagonal] at hkl
      rw [← hkl]; push_cast
      rw [show ((kl.1 : ℂ) + kl.2) * t * I = kl.1 * t * I + kl.2 * t * I by ring, exp_add]; ring
    refine ⟨?_, fun t => ?_⟩
    · have := summable_norm_sum_mul_antidiagonal_of_summable_norm hs hq
      simp only [powCoeff_succ]
      exact this
    · rw [pow_succ, ← ht t]
      unfold trig
      rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hf t) (hg t)]
      simp only [hprod t]

/-- **The Fourier formula for coefficients of powers**: `[xᵏ] Φⁿ = (1/2π) ∫_{−π}^{π} Φ(e^{it})ⁿ e^{−ikt} dt`. -/
theorem coeff_pow_eq_integral (q : ℕ → ℝ) (hq : Summable fun j => ‖(q j : ℂ)‖) (n k : ℕ) :
    ((coeff k (phi q ^ n) : ℝ) : ℂ) =
      1 / (2 * π) * ∫ t in (-π)..π, trig (fun j => (q j : ℂ)) t ^ n * exp (-(k * t * I)) := by
  obtain ⟨hs, ht⟩ := trig_powCoeff q hq n
  have := integral_trig_mul _ hs k
  simp only [ht] at this
  rw [this, powCoeff]
  have hπ : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  field_simp

/-! ### The span and aperiodicity -/

/-- `d` is the **span** of the weights `w`: the greatest common divisor of `{k : w_k ≠ 0}`. -/
def IsSpan (w : ℕ → ℝ) (d : ℕ) : Prop :=
  (∀ k, w k ≠ 0 → d ∣ k) ∧ ∀ e : ℕ, (∀ k, w k ≠ 0 → e ∣ k) → e ∣ d

lemma summable_norm_ofReal {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (hs : Summable q) :
    Summable fun j => ‖(q j : ℂ)‖ := by
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq _)] using hs

lemma hasSum_trig {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (hs : Summable q) (t : ℝ) :
    HasSum (fun j => (q j : ℂ) * exp (j * t * I)) (trig (fun j => (q j : ℂ)) t) := by
  refine (Summable.of_norm ?_).hasSum
  simpa only [norm_mul, norm_exp_nat_mul, mul_one] using summable_norm_ofReal hq hs

lemma norm_trig_le {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (hs : Summable q) (t : ℝ) :
    ‖trig (fun j => (q j : ℂ)) t‖ ≤ ∑' j, q j := by
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · simpa only [norm_mul, norm_exp_nat_mul, mul_one] using summable_norm_ofReal hq hs
  · simp only [norm_mul, norm_exp_nat_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq _)]

lemma eq_one_of_norm_of_re {z : ℂ} (hn : ‖z‖ = 1) (hr : z.re = 1) : z = 1 := by
  have h := Complex.sq_norm z
  rw [hn, Complex.normSq_apply, hr] at h
  have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
  exact Complex.ext hr him

/-- If `|∑ⱼ qⱼ e^{ijt}| = 1` for a probability law `q` with `q₀ > 0`, then `e^{ijt} = 1` on the support of `q`. -/
lemma exp_eq_one_of_norm_trig {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (hs : Summable q) (h1 : ∑' j, q j = 1)
    (hq0 : 0 < q 0) {t : ℝ} (h : 1 ≤ ‖trig (fun j => (q j : ℂ)) t‖) (j : ℕ) (hj : q j ≠ 0) :
    exp (j * t * I) = 1 := by
  set F := trig (fun j => (q j : ℂ)) t
  have hF : ‖F‖ = 1 := le_antisymm ((norm_trig_le hq hs t).trans h1.le) h
  have hre : HasSum (fun j => q j * ((starRingEnd ℂ) F * exp (j * t * I)).re) ((starRingEnd ℂ) F * F).re := by
    have := Complex.hasSum_re ((hasSum_trig hq hs t).mul_left ((starRingEnd ℂ) F))
    convert this using 2 with j
    rw [show (starRingEnd ℂ) F * ((q j : ℂ) * exp (j * t * I)) = (q j : ℂ) * ((starRingEnd ℂ) F * exp (j * t * I))
      by ring, Complex.re_ofReal_mul]
  rw [Complex.conj_mul', hF] at hre
  have hsum : HasSum (fun j => q j * (1 - ((starRingEnd ℂ) F * exp (j * t * I)).re)) 0 := by
    have := hs.hasSum.sub hre
    simp only [h1, one_pow, Complex.ofReal_one, Complex.one_re, sub_self] at this
    convert this using 2 with j; ring
  have hle : ∀ j : ℕ, ((starRingEnd ℂ) F * exp (j * t * I)).re ≤ 1 := fun j =>
    (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj, hF, norm_exp_nat_mul, one_mul])
  have hnn : ∀ j : ℕ, 0 ≤ q j * (1 - ((starRingEnd ℂ) F * exp (j * t * I)).re) := fun j =>
    mul_nonneg (hq j) (sub_nonneg.2 (hle j))
  have hzero : ∀ j : ℕ, q j * (1 - ((starRingEnd ℂ) F * exp (j * t * I)).re) = 0 := fun j =>
    le_antisymm (le_hasSum hsum j fun i _ => hnn i) (hnn j)
  have hone : ∀ j : ℕ, q j ≠ 0 → (starRingEnd ℂ) F * exp (j * t * I) = 1 := fun j hj => by
    have := hzero j
    rw [mul_eq_zero, sub_eq_zero] at this
    refine eq_one_of_norm_of_re ?_ (this.resolve_left hj).symm
    rw [norm_mul, Complex.norm_conj, hF, norm_exp_nat_mul, one_mul]
  have h0 := hone 0 hq0.ne'
  simp only [Nat.cast_zero, zero_mul, Complex.exp_zero, mul_one] at h0
  have := hone j hj
  rwa [h0, one_mul] at this

/-- **Aperiodicity**: for a probability law `q` with `q₀ > 0` and span `1`, `|∑ⱼ qⱼ e^{ijt}| < 1` for `0 < |t| ≤ π`. -/
theorem norm_trig_lt_one {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (hs : Summable q) (h1 : ∑' j, q j = 1)
    (hq0 : 0 < q 0) (hspan : IsSpan q 1) {t : ℝ} (ht0 : t ≠ 0) (htπ : |t| ≤ π) :
    ‖trig (fun j => (q j : ℂ)) t‖ < 1 := by
  by_contra hlt
  have he := exp_eq_one_of_norm_trig hq hs h1 hq0 (not_lt.1 hlt)
  let H : AddSubgroup ℤ :=
    { carrier := {x | exp (x * t * I) = 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *
        rw [Int.cast_add, add_mul, add_mul, Complex.exp_add, ha, hb, one_mul]
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        rw [Int.cast_neg, neg_mul, neg_mul, Complex.exp_neg, ha, inv_one] }
  obtain ⟨g, hg⟩ := H.isAddCyclic.exists_generator
  have hdvd : ∀ x ∈ H, (g : ℤ) ∣ x := fun x hx => by
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ⟨x, hx⟩)
    refine ⟨m, ?_⟩
    have := congrArg Subtype.val hm
    simp only [AddSubgroup.coe_zsmul, smul_eq_mul] at this
    rw [← this, mul_comm]
  have hg1 : (g : ℤ).natAbs ∣ 1 := hspan.2 _ fun k hk => by
    have hk' : ((k : ℤ) : ℤ) ∈ H := by
      show exp (((k : ℤ) : ℂ) * t * I) = 1
      rw [Int.cast_natCast]; exact he k hk
    have := hdvd k hk'
    exact Int.natAbs_dvd_natAbs.2 this
  have h1H : (1 : ℤ) ∈ H := by
    rcases Int.natAbs_eq (g : ℤ) with h | h <;> rw [Nat.dvd_one.1 hg1] at h
    · rw [← show ((g : ℤ)) = 1 by simpa using h]; exact g.2
    · have := H.neg_mem g.2
      rwa [show -((g : ℤ)) = 1 by simp [h]] at this
  have hexp : exp (t * I) = 1 := by
    have := h1H
    change exp (((1 : ℤ) : ℂ) * t * I) = 1 at this
    simpa using this
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
  have ht : t = n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  rcases eq_or_ne n 0 with rfl | hn0
  · simp at ht; exact ht0 ht
  · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    rw [ht, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at htπ
    nlinarith [Real.pi_pos]

/-! ### The law as a measure on `ℝ` and its characteristic function -/

/-- The law of `ξ − μ` for `ξ` distributed as `q`, as a measure on `ℝ`. -/
noncomputable def lawShift (q : ℕ → ℝ) (μ : ℝ) : Measure ℝ :=
  Measure.sum fun j => ENNReal.ofReal (q j) • Measure.dirac ((j : ℝ) - μ)

lemma integral_lawShift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {q : ℕ → ℝ}
    (hq : ∀ j, 0 ≤ q j) (μ : ℝ) {f : ℝ → E} (hf : Summable fun j => q j * ‖f ((j : ℝ) - μ)‖) :
    ∫ x, f x ∂lawShift q μ = ∑' j, q j • f ((j : ℝ) - μ) := by
  rw [lawShift, integral_sum_dirac_eq_tsum (fun j => ENNReal.ofReal_ne_top)]
  · simp only [ENNReal.toReal_ofReal (hq _)]
  · simpa only [ENNReal.toReal_ofReal (hq _)] using hf

lemma isProbabilityMeasure_lawShift {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (hs : Summable q) (h1 : ∑' j, q j = 1)
    (μ : ℝ) : IsProbabilityMeasure (lawShift q μ) := by
  constructor
  rw [lawShift, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hq hs, h1, ENNReal.ofReal_one]

/-- The characteristic function of `ξ − μ`: `g(t) = (∑ⱼ qⱼ e^{ijt}) e^{−iμt}`. -/
noncomputable def charShift (q : ℕ → ℝ) (μ t : ℝ) : ℂ := trig (fun j => (q j : ℂ)) t * exp (-(μ * t * I))

lemma charFun_lawShift {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (hs : Summable q) (μ t : ℝ) :
    charFun (lawShift q μ) t = charShift q μ t := by
  rw [charFun_apply_real, integral_lawShift hq μ, charShift, trig, ← tsum_mul_right]
  · congr 1; funext j
    rw [Complex.real_smul, mul_assoc ((q j : ℝ) : ℂ), ← Complex.exp_add]
    congr 2; push_cast; ring
  · simpa only [norm_exp_ofReal_mul_I, mul_one,
      show ∀ j : ℕ, (t : ℂ) * (((j : ℝ) - μ : ℝ) : ℂ) * I = ((t * ((j : ℝ) - μ) : ℝ) : ℂ) * I from fun j => by
        push_cast; ring] using hs

lemma norm_charShift {q : ℕ → ℝ} (μ t : ℝ) : ‖charShift q μ t‖ = ‖trig (fun j => (q j : ℂ)) t‖ := by
  rw [charShift, norm_mul, show -((μ : ℂ) * t * I) = ((-(μ * t) : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, mul_one]

lemma continuous_trig {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (hs : Summable q) :
    Continuous (trig fun j => (q j : ℂ)) := by
  refine continuous_tsum (fun j => by fun_prop) (summable_norm_ofReal hq hs) fun j t => ?_
  rw [norm_mul, norm_exp_nat_mul, mul_one]

lemma continuous_charShift {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (hs : Summable q) (μ : ℝ) :
    Continuous (charShift q μ) :=
  (continuous_trig hq hs).mul (by fun_prop)

/-! ### Moments and the Taylor expansion -/

section Moments

variable {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (hs : Summable q) (h1 : ∑' j, q j = 1)
  (h2 : Summable fun j : ℕ => (j : ℝ) ^ 2 * q j) {μ s : ℝ} (hμ : ∑' j : ℕ, (j : ℝ) * q j = μ)
  (hvar : ∑' j : ℕ, ((j : ℝ) - μ) ^ 2 * q j = s ^ 2) (hs0 : 0 < s)
include hq hs h2

omit hs in
lemma summable_mul_q : Summable fun j : ℕ => (j : ℝ) * q j := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg j.cast_nonneg (hq j)) (fun j => ?_) h2
  refine mul_le_mul_of_nonneg_right ?_ (hq j)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith

lemma summable_sq_sub_mul_q (μ : ℝ) : Summable fun j : ℕ => ((j : ℝ) - μ) ^ 2 * q j := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg _) (hq j)) (fun j => ?_)
    ((h2.mul_left 2).add (hs.mul_left (2 * μ ^ 2)))
  have : ((j : ℝ) - μ) ^ 2 ≤ 2 * (j : ℝ) ^ 2 + 2 * μ ^ 2 := by nlinarith [sq_nonneg ((j : ℝ) + μ)]
  nlinarith [hq j]

lemma summable_abs_sub_mul_q (μ : ℝ) : Summable fun j : ℕ => |(j : ℝ) - μ| * q j := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (hq j)) (fun j => ?_)
    ((summable_mul_q hq h2).add (hs.mul_left |μ|))
  have : |(j : ℝ) - μ| ≤ j + |μ| := (abs_sub _ _).trans (by rw [Nat.abs_cast])
  nlinarith [hq j]

include h1 hμ hvar hs0

lemma moments_lawShift :
    ∫ x, s⁻¹ * x ∂lawShift q μ = 0 ∧ ∫ x, (fun x => s⁻¹ * x) x ^ 2 ∂lawShift q μ = 1 := by
  constructor
  · rw [integral_lawShift hq μ]
    · simp only [smul_eq_mul]
      have := ((summable_mul_q hq h2).sub (hs.mul_left μ)).mul_left s⁻¹
      rw [show (fun j : ℕ => q j * (s⁻¹ * ((j : ℝ) - μ))) = fun j : ℕ => s⁻¹ * ((j : ℝ) * q j - μ * q j) by
        funext j; ring, tsum_mul_left, (summable_mul_q hq h2).tsum_sub (hs.mul_left μ), tsum_mul_left,
        hμ, h1]
      ring
    · refine ((summable_abs_sub_mul_q hq hs h2 μ).mul_left s⁻¹).congr fun j => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hs0]; ring
  · rw [integral_lawShift hq μ]
    · simp only [smul_eq_mul]
      rw [show (fun j : ℕ => q j * (s⁻¹ * ((j : ℝ) - μ)) ^ 2) = fun j : ℕ => (s ^ 2)⁻¹ * (((j : ℝ) - μ) ^ 2 * q j) by
        funext j; field_simp, tsum_mul_left, hvar]
      field_simp
    · refine ((summable_sq_sub_mul_q hq hs h2 μ).mul_left (s ^ 2)⁻¹).congr fun j => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      field_simp

omit h1 h2 hμ hvar hs0 in
lemma charFun_map_lawShift (r : ℝ) :
    charFun ((lawShift q μ).map fun x => s⁻¹ * x) r = charShift q μ (s⁻¹ * r) := by
  rw [charFun_map_mul, charFun_lawShift hq hs]

/-- **The Taylor expansion**: `g(r/s) = 1 − r²/2 + o(r²)`. -/
lemma charShift_taylor :
    (fun r : ℝ => charShift q μ (s⁻¹ * r) - (1 - r ^ 2 / 2)) =o[𝓝 0] fun r => r ^ 2 := by
  have := isProbabilityMeasure_lawShift hq hs h1 μ
  have h := taylor_charFun_two (P := lawShift q μ) (X := fun x => s⁻¹ * x) (by fun_prop)
    (moments_lawShift hq hs h1 h2 hμ hvar hs0).1 (moments_lawShift hq hs h1 h2 hμ hvar hs0).2
  simpa only [charFun_map_lawShift hq hs] using h

/-- **The pointwise limit**: `g(u/√n)ⁿ → e^{−s²u²/2}`. -/
lemma tendsto_charShift_pow (u : ℝ) :
    Tendsto (fun n : ℕ => charShift q μ ((√n)⁻¹ * u) ^ n) atTop (𝓝 (exp (-(s * u) ^ 2 / 2))) := by
  have := isProbabilityMeasure_lawShift hq hs h1 μ
  have h := tendsto_charFun_inv_sqrt_mul_pow (P := lawShift q μ) (X := fun x => s⁻¹ * x) (by fun_prop)
    (moments_lawShift hq hs h1 h2 hμ hvar hs0).1 (moments_lawShift hq hs h1 h2 hμ hvar hs0).2 (s * u)
  simp only [charFun_map_lawShift hq hs] at h
  convert h using 3 with n
  · congr 1; field_simp
  · push_cast; ring

/-- Near `0`, `|g(t)| ≤ e^{−s²t²/4}`. -/
lemma exists_norm_charShift_le_near :
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → ‖charShift q μ t‖ ≤ Real.exp (-(s ^ 2 / 4) * t ^ 2) := by
  have h := (charShift_taylor hq hs h1 h2 hμ hvar hs0).def (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min (ε / 2) 1 / s, by positivity, fun t ht => ?_⟩
  have hr : |s * t| ≤ min (ε / 2) 1 := by
    rw [abs_mul, abs_of_pos hs0]
    calc s * |t| ≤ s * (min (ε / 2) 1 / s) := mul_le_mul_of_nonneg_left ht hs0.le
      _ = min (ε / 2) 1 := by field_simp
  have hr1 : (s * t) ^ 2 ≤ 1 := by
    have := (abs_le.1 (hr.trans (min_le_right _ _)))
    nlinarith
  have hb := hball (y := s * t) (by
    rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (hr.trans (min_le_left _ _)) (by linarith))
  rw [show s⁻¹ * (s * t) = t by field_simp] at hb
  have hnorm : ‖(1 - ((s * t : ℝ) : ℂ) ^ 2 / 2 : ℂ)‖ = 1 - (s * t) ^ 2 / 2 := by
    rw [show (1 - ((s * t : ℝ) : ℂ) ^ 2 / 2 : ℂ) = ((1 - (s * t) ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hle : ‖charShift q μ t‖ ≤ 1 - (s * t) ^ 2 / 4 := by
    have := norm_le_insert' (charShift q μ t) (1 - ((s * t : ℝ) : ℂ) ^ 2 / 2)
    rw [norm_pow, Real.norm_eq_abs, sq_abs] at hb
    linarith
  refine hle.trans ?_
  have := Real.add_one_le_exp (-(s ^ 2 / 4) * t ^ 2)
  nlinarith

end Moments

/-- **Gaussian domination**: for `q` aperiodic with `q₀ > 0`, `|g(t)| ≤ e^{−ct²}` on `[−π, π]` for some `c > 0`. -/
lemma exists_norm_charShift_le {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (hs : Summable q) (h1 : ∑' j, q j = 1)
    (h2 : Summable fun j : ℕ => (j : ℝ) ^ 2 * q j) {μ s : ℝ} (hμ : ∑' j : ℕ, (j : ℝ) * q j = μ)
    (hvar : ∑' j : ℕ, ((j : ℝ) - μ) ^ 2 * q j = s ^ 2) (hs0 : 0 < s) (hq0 : 0 < q 0) (hspan : IsSpan q 1) :
    ∃ c > 0, ∀ t : ℝ, |t| ≤ π → ‖charShift q μ t‖ ≤ Real.exp (-c * t ^ 2) := by
  obtain ⟨δ, hδ, hnear⟩ := exists_norm_charShift_le_near hq hs h1 h2 hμ hvar hs0
  set K := {t : ℝ | δ ≤ |t| ∧ |t| ≤ π}
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)
    · refine (Metric.isBounded_Icc (-π) π).subset fun t ht => ?_
      exact ⟨by linarith [neg_abs_le t, ht.2], by linarith [le_abs_self t, ht.2]⟩
  have hcont := (continuous_charShift hq hs μ).norm
  obtain ⟨M, hM1, hMK⟩ : ∃ M < 1, ∀ t ∈ K, ‖charShift q μ t‖ ≤ M := by
    rcases K.eq_empty_or_nonempty with hK | hK
    · exact ⟨0, by norm_num, fun t ht => by simp [hK] at ht⟩
    · obtain ⟨t0, ht0, hmax⟩ := hKc.exists_isMaxOn hK hcont.continuousOn
      refine ⟨‖charShift q μ t0‖, ?_, fun t ht => hmax ht⟩
      rw [norm_charShift]
      exact norm_trig_lt_one hq hs h1 hq0 hspan (fun h => by
        have := ht0.1; rw [h, abs_zero] at this; linarith) ht0.2
  refine ⟨min (s ^ 2 / 4) ((1 - M) / π ^ 2), lt_min (by positivity) (div_pos (by linarith) (by positivity)),
    fun t ht => ?_⟩
  rcases le_or_gt |t| δ with htd | htd
  · refine (hnear t htd).trans (Real.exp_le_exp.2 ?_)
    nlinarith [min_le_left (s ^ 2 / 4) ((1 - M) / π ^ 2), sq_nonneg t]
  · have h1M : ‖charShift q μ t‖ ≤ M := hMK t ⟨htd.le, ht⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans h1M
    have ht2 : t ^ 2 ≤ π ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
    calc ‖charShift q μ t‖ ≤ M := h1M
      _ ≤ Real.exp (-(1 - M)) := by linarith [Real.add_one_le_exp (-(1 - M))]
      _ ≤ Real.exp (-((1 - M) / π ^ 2) * t ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      _ ≤ Real.exp (-min (s ^ 2 / 4) ((1 - M) / π ^ 2) * t ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith [min_le_right (s ^ 2 / 4) ((1 - M) / π ^ 2), sq_nonneg t]

/-! ### The local limit theorem -/

/-- The integrand after the substitution `t = u/√n`. -/
noncomputable def lltIntegrand (q : ℕ → ℝ) (μ : ℝ) (n k : ℕ) (u : ℝ) : ℂ :=
  Set.indicator (Set.Ioc (-(π * √(n : ℝ))) (π * √(n : ℝ)))
    (fun u => charShift q μ ((√(n : ℝ))⁻¹ * u) ^ n *
      exp (-((((k : ℝ) - n * μ) / √(n : ℝ) : ℝ) * u * I))) u

/-- **The substituted Fourier formula**: `√n [xᵏ] Pⁿ = (1/2π) ∫ (integrand)`. -/
lemma sqrt_mul_coeff_eq {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (hs : Summable q) (μ : ℝ) {n : ℕ} (hn : 0 < n)
    (k : ℕ) :
    (((√(n : ℝ) * coeff k (phi q ^ n) : ℝ)) : ℂ) = 1 / (2 * π) * ∫ u, lltIntegrand q μ n k u := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [Complex.ofReal_mul, coeff_pow_eq_integral q (summable_norm_ofReal hq hs) n k]
  have hpt : ∀ t : ℝ, trig (fun j => (q j : ℂ)) t ^ n * exp (-(k * t * I)) =
      charShift q μ t ^ n * exp (-((((k : ℝ) - n * μ : ℝ)) * t * I)) := fun t => by
    rw [charShift, mul_pow, ← Complex.exp_nat_mul, mul_assoc (trig (fun j => (q j : ℂ)) t ^ n),
      ← Complex.exp_add]
    congr 2; push_cast; ring
  simp only [hpt]
  have hsub := intervalIntegral.integral_comp_mul_left (a := -(π * √(n : ℝ))) (b := π * √(n : ℝ))
    (fun t => charShift q μ t ^ n * exp (-((((k : ℝ) - n * μ : ℝ)) * t * I))) (inv_ne_zero hsn.ne')
  rw [inv_inv, show (√(n : ℝ))⁻¹ * -(π * √(n : ℝ)) = -π by field_simp,
    show (√(n : ℝ))⁻¹ * (π * √(n : ℝ)) = π by field_simp] at hsub
  unfold lltIntegrand
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
    (by nlinarith [Real.pi_pos] : -(π * √(n : ℝ)) ≤ π * √(n : ℝ))]
  have : (fun u : ℝ => charShift q μ ((√(n : ℝ))⁻¹ * u) ^ n *
      exp (-((((k : ℝ) - n * μ) / √(n : ℝ) : ℝ) * u * I))) =
      fun u => charShift q μ ((√(n : ℝ))⁻¹ * u) ^ n *
        exp (-((((k : ℝ) - n * μ : ℝ)) * ((√(n : ℝ))⁻¹ * u : ℝ) * I)) := by
    funext u; congr 3; push_cast; field_simp
  rw [this, hsub, Complex.real_smul]
  ring

/-- **The local limit theorem**: for a probability law `q` on `ℕ` with `q₀ > 0`, span `1`, mean `μ` and variance
`s² > 0`, and for `nᵢ → ∞` and `kᵢ` with `(kᵢ − nᵢ μ)/√nᵢ → 0`, `√nᵢ [x^{kᵢ}] P(x)^{nᵢ} → 1/√(2π s²)`. -/
theorem localLimit {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (hs : Summable q) (h1 : ∑' j, q j = 1)
    (h2 : Summable fun j : ℕ => (j : ℝ) ^ 2 * q j) {μ s : ℝ} (hμ : ∑' j : ℕ, (j : ℝ) * q j = μ)
    (hvar : ∑' j : ℕ, ((j : ℝ) - μ) ^ 2 * q j = s ^ 2) (hs0 : 0 < s) (hq0 : 0 < q 0) (hspan : IsSpan q 1)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hk : Tendsto (fun i => ((k i : ℝ) - n i * μ) / √(n i : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => √(n i : ℝ) * coeff (k i) (phi q ^ n i)) atTop (𝓝 (1 / √(2 * π * s ^ 2))) := by
  obtain ⟨c, hc, hbound⟩ := exists_norm_charShift_le hq hs h1 h2 hμ hvar hs0 hq0 hspan
  -- dominated convergence for the substituted integrals
  have hdct : Tendsto (fun i => ∫ u, lltIntegrand q μ (n i) (k i) u) atTop
      (𝓝 (∫ u, ((Real.exp (-(s ^ 2 / 2) * u ^ 2) : ℝ) : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence (fun u => Real.exp (-c * u ^ 2)) (fun i => ?_)
      (integrable_exp_neg_mul_sq hc) (fun i => ae_of_all _ fun u => ?_) (ae_of_all _ fun u => ?_)
    · refine (Continuous.aestronglyMeasurable ?_).indicator measurableSet_Ioc
      exact ((continuous_charShift hq hs μ).comp (by fun_prop)).pow _ |>.mul (by fun_prop)
    · simp only [lltIntegrand]
      by_cases hu : u ∈ Set.Ioc (-(π * √(n i : ℝ))) (π * √(n i : ℝ))
      · rw [Set.indicator_of_mem hu, norm_mul, norm_pow,
          show -((((k i : ℝ) - n i * μ) / √(n i : ℝ) : ℝ) * u * I : ℂ) =
            ((-((((k i : ℝ) - n i * μ) / √(n i : ℝ)) * u) : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I, mul_one]
        have hpos : 0 < n i := by
          rcases Nat.eq_zero_or_pos (n i) with h | h
          · simp [h] at hu
          · exact h
        have hsn : 0 < √(n i : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hpos)
        have habs : |(√(n i : ℝ))⁻¹ * u| ≤ π := by
          rw [abs_mul, abs_inv, abs_of_pos hsn, inv_mul_le_iff₀ hsn, abs_le]
          constructor <;> nlinarith [hu.1, hu.2]
        calc ‖charShift q μ ((√(n i : ℝ))⁻¹ * u)‖ ^ n i
            ≤ Real.exp (-c * ((√(n i : ℝ))⁻¹ * u) ^ 2) ^ n i :=
              pow_le_pow_left₀ (norm_nonneg _) (hbound _ habs) _
          _ = Real.exp (-c * u ^ 2) := by
              rw [← Real.exp_nat_mul]
              congr 1
              rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
              field_simp
      · rw [Set.indicator_of_notMem hu, norm_zero]; positivity
    · -- pointwise limit
      have hin : ∀ᶠ i in atTop, u ∈ Set.Ioc (-(π * √(n i : ℝ))) (π * √(n i : ℝ)) := by
        have hsq : Tendsto (fun i => π * √(n i : ℝ)) atTop atTop :=
          (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)).const_mul_atTop Real.pi_pos
        filter_upwards [hsq.eventually_gt_atTop |u|] with i hi
        exact ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
      have hlim1 := (tendsto_charShift_pow hq hs h1 h2 hμ hvar hs0 u).comp hn
      have hlim2 : Tendsto (fun i => exp (-((((k i : ℝ) - n i * μ) / √(n i : ℝ) : ℝ) * u * I))) atTop (𝓝 1) := by
        have : Tendsto (fun i => -((((k i : ℝ) - n i * μ) / √(n i : ℝ) : ℝ) * u * I : ℂ)) atTop (𝓝 0) := by
          have := ((Complex.continuous_ofReal.tendsto 0).comp hk).mul_const ((u : ℂ) * I)
          simpa [mul_assoc] using this.neg
        have h := (Complex.continuous_exp.tendsto 0).comp this
        rw [Complex.exp_zero] at h
        exact h
      have := hlim1.mul hlim2
      rw [mul_one] at this
      refine (this.congr' ?_).trans_eq ?_
      · filter_upwards [hin] with i hi
        simp only [lltIntegrand, Set.indicator_of_mem hi, Function.comp]
      · rw [Complex.ofReal_exp]; push_cast; ring_nf
  have hgauss : ∫ u, ((Real.exp (-(s ^ 2 / 2) * u ^ 2) : ℝ) : ℂ) = ((√(π / (s ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_gaussian]
  rw [hgauss] at hdct
  have hC : Tendsto (fun i => (((√(n i : ℝ) * coeff (k i) (phi q ^ n i) : ℝ)) : ℂ)) atTop
      (𝓝 (1 / (2 * π) * ((√(π / (s ^ 2 / 2)) : ℝ) : ℂ))) := by
    refine (hdct.const_mul _).congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    rw [sqrt_mul_coeff_eq hq hs μ hi]
  have hR := (Complex.continuous_re.tendsto _).comp hC
  have hval : (1 / (2 * π) * ((√(π / (s ^ 2 / 2)) : ℝ) : ℂ)).re = 1 / √(2 * π * s ^ 2) := by
    rw [show (1 / (2 * π) * ((√(π / (s ^ 2 / 2)) : ℝ) : ℂ)) = ((1 / (2 * π) * √(π / (s ^ 2 / 2)) : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
    have e1 : π / (s ^ 2 / 2) = 2 * π / s ^ 2 := by field_simp
    rw [e1, Real.sqrt_div' _ (sq_nonneg s), Real.sqrt_mul (show (0 : ℝ) ≤ 2 * π by positivity) (s ^ 2),
      Real.sqrt_sq hs0.le]
    have h2π : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    have hsq : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
    field_simp
    nlinarith [hsq]
  rw [hval] at hR
  exact hR

end Lightlike.RandomGeometry
