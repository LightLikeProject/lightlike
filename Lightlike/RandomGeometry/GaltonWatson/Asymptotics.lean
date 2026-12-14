import Lightlike.RandomGeometry.GaltonWatson.LocalLimit

/-!
# The `n^{−3/2}` law for the partition function of simply generated trees (γ = 1/2)

Let `w = (w_k)` be nonnegative weights with `w₀ > 0` and `w_k > 0` for some `k ≥ 2`, let `Φ(x) = ∑ₖ w_k xᵏ`, and let
`τ > 0` solve `τ Φ'(τ) = Φ(τ)` with `σ² = τ Φ''(τ) / Φ'(τ)` finite. Let `d` be the span of `w`, the greatest common
divisor of `{k : w_k > 0}`. Then for `n ≡ 1 (mod d)` the rooted partition function `Z_n` of plane trees with `n` nodes,
weighted by `∏_v w(outdeg v)`, satisfies

  `Z_n ∼ d / √(2π σ²) · Φ(τ)ⁿ τ^{1−n} n^{−3/2}`  (`partitionFunction_isEquivalent`).

This is Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and condensation*,
Theorem 17.11. For a critical offspring law `p` (mean `1`) of finite positive variance `σ²`, `τ = 1` and
`Z_n = P(|T| = n)` for the Galton–Watson tree `T`, so `P(|T| = n) ∼ d / √(2π σ²) · n^{−3/2}`
(`partitionFunction_isEquivalent_critical`): the string susceptibility exponent of branched polymers is `γ = 1/2`
in the rooted convention `Z_n ∼ C μⁿ n^{γ−2}`.

The proof: `Z_n = (1/n) [x^{n−1}] Φ(x)ⁿ` (`partitionFunction_eq`, Lagrange inversion); tilting by `τ` reduces to a
critical offspring law; the substitution `x ↦ x^d` reduces to span `1`; and for span `1` the local limit theorem
`√n [x^{k_n}] P(x)ⁿ → 1/√(2π σ²)` for `k_n = n μ + o(√n)` (`localLimit`) is proved from the Fourier formula
`[xᵏ] P(x)ⁿ = (1/2π) ∫_{−π}^{π} P(e^{it})ⁿ e^{−ikt} dt` (`coeff_pow_eq_integral`) by dominated convergence, with the
Taylor expansion of the characteristic function from Mathlib's central limit theorem.
-/

open PowerSeries Finset Filter Asymptotics MeasureTheory
open scoped Topology Real

namespace Lightlike.RandomGeometry

/-! ### Tilting and the span -/

/-- **Tilting**: `[xᵐ] Φ_w(x)ⁿ τᵐ = Φⁿ [xᵐ] Φ_p(x)ⁿ` for `p_k = w_k τᵏ / Φ`. -/
lemma coeff_pow_tilt (w : ℕ → ℝ) {τ Φ : ℝ} (hΦ : Φ ≠ 0) (n m : ℕ) :
    coeff m (phi w ^ n) * τ ^ m = Φ ^ n * coeff m (phi (fun k => w k * τ ^ k / Φ) ^ n) := by
  have h : phi (fun k => w k * τ ^ k / Φ) = C Φ⁻¹ * rescale τ (phi w) := by
    ext k; simp only [phi, coeff_mk, coeff_C_mul, coeff_rescale]; field_simp
  rw [h, mul_pow, ← map_pow, ← map_pow, coeff_C_mul, coeff_rescale, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n hΦ), one_mul, mul_comm]

lemma trig_comp_mul (p : ℕ → ℂ) {d : ℕ} (hd : 0 < d) (hp : ∀ k, ¬ d ∣ k → p k = 0) (t : ℝ) :
    trig p t = trig (fun j => p (d * j)) (d * t) := by
  rw [trig, trig, ← (mul_right_injective₀ hd.ne').tsum_eq (f := fun k => p k * Complex.exp (k * t * Complex.I))]
  · congr 1; funext j; push_cast; ring_nf
  · intro k hk
    by_contra hr
    refine hk ?_
    simp only
    rw [hp k fun ⟨j, hj⟩ => hr ⟨j, hj.symm⟩, zero_mul]

/-- **The span reduction**: if `p` vanishes off `dℕ`, `[x^{dj}] Φ_p(x)ⁿ = [xʲ] Φ_q(x)ⁿ` with `q_j = p_{dj}`. -/
lemma coeff_pow_span {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : Summable p) {d : ℕ} (hd : 0 < d)
    (hpd : ∀ k, ¬ d ∣ k → p k = 0) (n j : ℕ) :
    coeff (d * j) (phi p ^ n) = coeff j (phi (fun i => p (d * i)) ^ n) := by
  have hinj : Function.Injective (fun i : ℕ => d * i) := mul_right_injective₀ hd.ne'
  have hqs : Summable fun i => p (d * i) :=
    (hinj.summable_iff fun k hk => hpd k fun ⟨i, hi⟩ => hk ⟨i, hi.symm⟩).2 hs
  have hq0 : ∀ i, 0 ≤ p (d * i) := fun i => hp _
  set c' : ℕ → ℂ := fun m => if d ∣ m then powCoeff (fun i => p (d * i)) n (m / d) else 0
  obtain ⟨hcs, hct⟩ := trig_powCoeff p (summable_norm_ofReal hp hs) n
  obtain ⟨hqcs, hqct⟩ := trig_powCoeff (fun i => p (d * i)) (summable_norm_ofReal hq0 hqs) n
  have hc'd : ∀ i, c' (d * i) = powCoeff (fun i => p (d * i)) n i := fun i => by
    simp [c', Nat.mul_div_cancel_left _ hd]
  have hc'0 : ∀ k, ¬ d ∣ k → c' k = 0 := fun k hk => by simp [c', hk]
  have hc's : Summable fun m => ‖c' m‖ := by
    refine (hinj.summable_iff (f := fun m => ‖c' m‖) fun k hk => ?_).1 ?_
    · simp only [hc'0 k fun ⟨i, hi⟩ => hk ⟨i, hi.symm⟩, norm_zero]
    · simpa [Function.comp_def, hc'd] using hqcs
  have heq := trig_injective hcs hc's fun t => by
    rw [hct, trig_comp_mul (fun k => (p k : ℂ)) hd (fun k hk => by simp [hpd k hk]),
      trig_comp_mul c' hd hc'0, ← hqct]
    simp only [hc'd]
  have := congrFun heq (d * j)
  rw [hc'd, powCoeff, powCoeff] at this
  exact_mod_cast this

/-! ### The theorem -/

/-- **The `n^{−3/2}` law for simply generated trees** (Janson, Theorem 17.11): for nonnegative weights `w` with
`w₀ > 0` and `w_k > 0` for some `k ≥ 2`, `τ > 0` with `τ Φ'(τ) = Φ(τ)` and `σ² = τ Φ''(τ)/Φ'(τ) < ∞`, and span `d`,
`Z_n ∼ d / √(2πσ²) · Φ(τ)ⁿ τ^{1−n} n^{−3/2}` along `n = dj + 1`. Here `Φ(τ) = ∑ₖ w_k τᵏ`, the criticality condition
is `∑ₖ k w_k τᵏ = ∑ₖ w_k τᵏ`, and `σ² = ∑ₖ k² w_k τᵏ / Φ(τ) − 1`. -/
theorem partitionFunction_isEquivalent (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw0 : 0 < w 0)
    (hw2 : ∃ k, 2 ≤ k ∧ 0 < w k) {τ : ℝ} (hτ : 0 < τ) (hsum : Summable fun k : ℕ => (k : ℝ) ^ 2 * w k * τ ^ k)
    (hcrit : ∑' k : ℕ, (k : ℝ) * w k * τ ^ k = ∑' k : ℕ, w k * τ ^ k) {d : ℕ} (hd : IsSpan w d) :
    (fun j : ℕ => partitionFunction w (d * j + 1)) ~[atTop] fun j : ℕ =>
      d / √(2 * π * ((∑' k : ℕ, (k : ℝ) ^ 2 * w k * τ ^ k) / (∑' k : ℕ, w k * τ ^ k) - 1)) *
        (∑' k : ℕ, w k * τ ^ k) ^ (d * j + 1) * τ ^ (1 - ((d * j + 1 : ℕ) : ℤ)) *
          ((d * j + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨k0, hk0, hwk0⟩ := hw2
  set Φ := ∑' k : ℕ, w k * τ ^ k with hΦdef
  set S2 := ∑' k : ℕ, (k : ℝ) ^ 2 * w k * τ ^ k with hS2def
  have hT : ∀ k, 0 ≤ w k * τ ^ k := fun k => mul_nonneg (hw k) (pow_nonneg hτ.le k)
  have hkk : ∀ k : ℕ, (k : ℝ) ≤ (k : ℝ) ^ 2 := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith
  have hs1 : Summable fun k : ℕ => (k : ℝ) * w k * τ ^ k := by
    refine hsum.of_nonneg_of_le (fun k => by rw [mul_assoc]; exact mul_nonneg k.cast_nonneg (hT k)) fun k => ?_
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (hkk k) (hT k)
  have hs0 : Summable fun k : ℕ => w k * τ ^ k := by
    refine (hsum.add (summable_of_ne_finset_zero (s := {0}) (f := fun k : ℕ => if k = 0 then w 0 else 0)
      fun k hk => by simp only [mem_singleton] at hk; simp [hk])).of_nonneg_of_le hT fun k => ?_
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      simp only [h.ne', ite_false, add_zero]
      have h1k : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h1k (hT k)
      rw [one_mul] at this
      linarith
  have hΦ : 0 < Φ := lt_of_lt_of_le (by simpa using hw0) (hs0.le_tsum 0 fun k _ => hT k)
  -- the tilted law
  set p : ℕ → ℝ := fun k => w k * τ ^ k / Φ with hpdef
  have hp : ∀ k, 0 ≤ p k := fun k => div_nonneg (hT k) hΦ.le
  have hps : Summable p := hs0.div_const Φ
  have hp1 : ∑' k, p k = 1 := by rw [tsum_div_const, div_self hΦ.ne']
  have hpm1 : Summable fun k : ℕ => (k : ℝ) * p k :=
    (hs1.div_const Φ).congr fun k => by simp only [hpdef]; ring
  have hpm : ∑' k : ℕ, (k : ℝ) * p k = 1 := by
    rw [show (fun k : ℕ => (k : ℝ) * p k) = fun k : ℕ => (k : ℝ) * w k * τ ^ k / Φ by funext k; simp only [hpdef]; ring,
      tsum_div_const, hcrit, div_self hΦ.ne']
  have hp2 : Summable fun k : ℕ => (k : ℝ) ^ 2 * p k :=
    (hsum.div_const Φ).congr fun k => by simp only [hpdef]; ring
  have hp2v : ∑' k : ℕ, (k : ℝ) ^ 2 * p k = S2 / Φ := by
    rw [show (fun k : ℕ => (k : ℝ) ^ 2 * p k) = fun k : ℕ => (k : ℝ) ^ 2 * w k * τ ^ k / Φ by
      funext k; simp only [hpdef]; ring, tsum_div_const]
  set σ2 := S2 / Φ - 1 with hσ2def
  have hσ2 : 0 < σ2 := by
    have e : σ2 = ∑' k : ℕ, ((k : ℝ) ^ 2 - k) * p k := by
      rw [hσ2def, ← hp2v, ← hpm, ← hp2.tsum_sub hpm1]
      congr 1; funext k; ring
    rw [e]
    have hnn : ∀ k : ℕ, 0 ≤ ((k : ℝ) ^ 2 - k) * p k := fun k => mul_nonneg (by linarith [hkk k]) (hp k)
    refine lt_of_lt_of_le ?_ ((hp2.sub hpm1).congr (fun k => by ring) |>.le_tsum k0 fun k _ => hnn k)
    have : (2 : ℝ) ≤ k0 := by exact_mod_cast hk0
    have hpk0 : 0 < p k0 := div_pos (mul_pos hwk0 (pow_pos hτ _)) hΦ
    show 0 < ((k0 : ℝ) ^ 2 - k0) * p k0
    exact mul_pos (by nlinarith) hpk0
  -- the span
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · have := hd.1 k0 hwk0.ne'; rw [h, zero_dvd_iff] at this; omega
    · exact h
  have hpd : ∀ k, ¬ d ∣ k → p k = 0 := fun k hk => by
    have : w k = 0 := by by_contra h; exact hk (hd.1 k h)
    simp [hpdef, this]
  have hinj : Function.Injective (fun i : ℕ => d * i) := mul_right_injective₀ hd0.ne'
  have hrange : ∀ f : ℕ → ℝ, (∀ k, ¬ d ∣ k → f k = 0) → Function.support f ⊆ Set.range (fun i : ℕ => d * i) :=
    fun f hf k hk => by
      by_contra hr; exact hk (hf k fun ⟨i, hi⟩ => hr ⟨i, hi.symm⟩)
  set q : ℕ → ℝ := fun i => p (d * i) with hqdef
  have hq : ∀ i, 0 ≤ q i := fun i => hp _
  have hqs : Summable q := (hinj.summable_iff fun k hk => hpd k fun ⟨i, hi⟩ => hk ⟨i, hi.symm⟩).2 hps
  have hq1 : ∑' i, q i = 1 := by rw [← hp1]; exact hinj.tsum_eq (hrange p hpd)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hqm : ∑' i : ℕ, (i : ℝ) * q i = 1 / d := by
    have := hinj.tsum_eq (f := fun k : ℕ => (k : ℝ) * p k) (hrange _ fun k hk => by simp [hpd k hk])
    rw [hpm] at this
    rw [← this, ← tsum_div_const]
    congr 1; funext i; simp only [hqdef]; push_cast; field_simp
  have hpv : ∑' k : ℕ, ((k : ℝ) - 1) ^ 2 * p k = σ2 := by
    have e : (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * p k) = fun k : ℕ => ((k : ℝ) ^ 2 * p k - 2 * ((k : ℝ) * p k)) + p k := by
      funext k; ring
    rw [e, (hp2.sub (hpm1.mul_left 2)).tsum_add hps, hp2.tsum_sub (hpm1.mul_left 2), tsum_mul_left, hpm, hp1,
      hp2v, hσ2def]
    ring
  have hqv : ∑' i : ℕ, ((i : ℝ) - 1 / d) ^ 2 * q i = (√σ2 / d) ^ 2 := by
    have := hinj.tsum_eq (f := fun k : ℕ => ((k : ℝ) - 1) ^ 2 * p k) (hrange _ fun k hk => by simp [hpd k hk])
    rw [hpv] at this
    rw [div_pow, Real.sq_sqrt hσ2.le, ← this, ← tsum_div_const]
    congr 1; funext i; simp only [hqdef]; push_cast; field_simp
  have hq2 : Summable fun i : ℕ => (i : ℝ) ^ 2 * q i := by
    have := ((hinj.summable_iff (f := fun k : ℕ => (k : ℝ) ^ 2 * p k)
      fun k hk => by simp [hpd k fun ⟨i, hi⟩ => hk ⟨i, hi.symm⟩]).2 hp2).div_const ((d : ℝ) ^ 2)
    refine this.congr fun i => ?_
    simp only [Function.comp, hqdef]; push_cast; field_simp
  have hq0 : 0 < q 0 := by simp only [hqdef, mul_zero, hpdef, pow_zero, mul_one]; exact div_pos hw0 hΦ
  have hqspan : IsSpan q 1 := by
    refine ⟨fun _ _ => one_dvd _, fun e he => ?_⟩
    have : d * e ∣ d := hd.2 _ fun k hk => by
      obtain ⟨i, rfl⟩ := hd.1 k hk
      have hqi : q i ≠ 0 := by
        simp only [hqdef, hpdef]
        exact div_ne_zero (mul_ne_zero hk (pow_ne_zero _ hτ.ne')) hΦ.ne'
      exact Nat.mul_dvd_mul_left d (he i hqi)
    exact Nat.dvd_of_mul_dvd_mul_left hd0 (by simpa using this)
  have hsq : 0 < √σ2 / d := div_pos (Real.sqrt_pos.2 hσ2) hdR
  -- the local limit theorem along n = dj + 1
  have hn : Tendsto (fun i : ℕ => d * i + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by nlinarith⟩
  have hk : Tendsto (fun i : ℕ => ((i : ℝ) - ((d * i + 1 : ℕ) : ℝ) * (1 / d)) / √((d * i + 1 : ℕ) : ℝ)) atTop
      (𝓝 0) := by
    have := (tendsto_const_nhds (x := -(1 / (d : ℝ)))).div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
    refine this.congr fun i => ?_
    simp only [Function.comp]
    congr 1; push_cast; field_simp; ring
  have hllt := localLimit hq hqs hq1 hq2 hqm hqv hsq hq0 hqspan hn hk
  have hC : 1 / √(2 * π * (√σ2 / d) ^ 2) = d / √(2 * π * σ2) := by
    rw [div_pow, Real.sq_sqrt hσ2.le, show 2 * π * (σ2 / (d : ℝ) ^ 2) = 2 * π * σ2 / (d : ℝ) ^ 2 by ring,
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hdR.le]
    field_simp
  rw [hC] at hllt
  have hCpos : 0 < (d : ℝ) / √(2 * π * σ2) := div_pos hdR (Real.sqrt_pos.2 (by positivity))
  refine isEquivalent_of_tendsto_one ?_
  have hlim := hllt.div_const ((d : ℝ) / √(2 * π * σ2))
  rw [div_self hCpos.ne'] at hlim
  refine hlim.congr fun i => ?_
  -- the ratio
  have hnpos : (0 : ℝ) < ((d * i + 1 : ℕ) : ℝ) := by positivity
  have hZ := partitionFunction_eq w (n := d * i + 1) (by omega)
  rw [show d * i + 1 - 1 = d * i by omega] at hZ
  have htilt := coeff_pow_tilt w (τ := τ) hΦ.ne' (d * i + 1) (d * i)
  rw [coeff_pow_span hp hps hd0 hpd] at htilt
  have hτi : τ ^ (1 - ((d * i + 1 : ℕ) : ℤ)) = (τ ^ (d * i))⁻¹ := by
    rw [show (1 : ℤ) - ((d * i + 1 : ℕ) : ℤ) = -((d * i : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  have hrp : ((d * i + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) = (((d * i + 1 : ℕ) : ℝ) * √((d * i + 1 : ℕ) : ℝ))⁻¹ := by
    rw [Real.rpow_neg hnpos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hnpos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsqrt : 0 < √((d * i + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hnpos
  have hτpow : 0 < τ ^ (d * i) := pow_pos hτ _
  simp only [Pi.div_apply, hτi, hrp, hZ]
  rw [show coeff (d * i) (phi w ^ (d * i + 1)) = Φ ^ (d * i + 1) * coeff i (phi q ^ (d * i + 1)) / τ ^ (d * i) by
    rw [← htilt]; field_simp]
  field_simp

/-- **γ = 1/2 for critical Galton–Watson trees**: for an offspring law `p` (`p_k ≥ 0`, `∑ p_k = 1`) with mean `1` and
finite positive variance `σ² = ∑ k² p_k − 1`, and span `d`, the probability `Z_n = P(|T| = n)` that the Galton–Watson
tree has `n` nodes satisfies `Z_n ∼ d / √(2πσ²) · n^{−3/2}` along `n = dj + 1`. -/
theorem partitionFunction_isEquivalent_critical (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hp1 : ∑' k, p k = 1)
    (hmean : ∑' k : ℕ, (k : ℝ) * p k = 1) (hsum : Summable fun k : ℕ => (k : ℝ) ^ 2 * p k)
    (hvar : 0 < ∑' k : ℕ, (k : ℝ) ^ 2 * p k - 1) {d : ℕ} (hd : IsSpan p d) :
    (fun j : ℕ => partitionFunction p (d * j + 1)) ~[atTop] fun j : ℕ =>
      d / √(2 * π * (∑' k : ℕ, (k : ℝ) ^ 2 * p k - 1)) * ((d * j + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hm1 : Summable fun k : ℕ => (k : ℝ) * p k := by
    refine hsum.of_nonneg_of_le (fun k => mul_nonneg k.cast_nonneg (hp k)) fun k => ?_
    refine mul_le_mul_of_nonneg_right ?_ (hp k)
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith
  have hps : Summable p := by
    refine (hm1.add (summable_of_ne_finset_zero (s := {0}) (f := fun k : ℕ => if k = 0 then p 0 else 0)
      fun k hk => by simp only [mem_singleton] at hk; simp [hk])).of_nonneg_of_le hp fun k => ?_
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      simp only [h.ne', ite_false, add_zero]; nlinarith [hp k]
  -- some `p_k > 0` with `k ≥ 2`
  have hw2 : ∃ k, 2 ≤ k ∧ 0 < p k := by
    by_contra h
    push Not at h
    have hk : ∀ k : ℕ, (k : ℝ) ^ 2 * p k = (k : ℝ) * p k := fun k => by
      rcases lt_or_ge k 2 with hk | hk
      · interval_cases k <;> simp
      · rw [le_antisymm (h k hk) (hp k), mul_zero, mul_zero]
    simp only [hk, hmean, sub_self, lt_irrefl] at hvar
  obtain ⟨k0, hk0, hpk0⟩ := hw2
  -- `p₀ > 0`
  have hp0 : 0 < p 0 := by
    have hf : Summable fun k : ℕ => ((k : ℝ) - 1) * p k + (if k = 0 then p 0 else 0) :=
      ((hm1.sub hps).congr fun k => by ring).add
        (summable_of_ne_finset_zero (s := {0}) fun k hk => by simp only [mem_singleton] at hk; simp [hk])
    have hsum0 : ∑' k : ℕ, (((k : ℝ) - 1) * p k + (if k = 0 then p 0 else 0)) = p 0 := by
      rw [((hm1.sub hps).congr fun k => by ring).tsum_add
        (summable_of_ne_finset_zero (s := {0}) fun k hk => by simp only [mem_singleton] at hk; simp [hk]),
        show (fun k : ℕ => ((k : ℝ) - 1) * p k) = fun k : ℕ => (k : ℝ) * p k - p k by funext k; ring,
        hm1.tsum_sub hps, hmean, hp1, tsum_ite_eq]
      ring
    have hnn : ∀ k : ℕ, 0 ≤ ((k : ℝ) - 1) * p k + (if k = 0 then p 0 else 0) := fun k => by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h
        simp only [h.ne', ite_false, add_zero]; exact mul_nonneg (by linarith) (hp k)
    have := hf.le_tsum k0 fun k _ => hnn k
    rw [hsum0] at this
    have : (2 : ℝ) ≤ k0 := by exact_mod_cast hk0
    simp only [show k0 ≠ 0 by omega, ite_false, add_zero] at *
    nlinarith
  have h := partitionFunction_isEquivalent p hp hp0 ⟨k0, hk0, hpk0⟩ one_pos
    (by simpa only [one_pow, mul_one] using hsum) (by simp only [one_pow, mul_one, hmean, hp1]) hd
  simp only [one_pow, mul_one, hp1, div_one, one_zpow] at h
  exact h

end Lightlike.RandomGeometry
