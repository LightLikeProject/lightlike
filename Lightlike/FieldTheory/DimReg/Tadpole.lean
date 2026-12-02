import Lightlike.FieldTheory.DimReg.Continuation

/-!
# The massive tadpole: dimensional regularisation and a hard cutoff

**The tadpole** `T(D) = π^{D/2} Γ(1 - D/2) m^{D-2}` (`tadpole`) is the master formula at `ν = 1`, `q = 0`, `M = m²`
(`tadpole_eq_dimRegMaster`). It equals the integral `∫ dᵈk (k² + m²)^{-1}` where that converges, `d = 1`
(`integral_tadpole_eq`, with `∫ dk/(k² + m²) = π/m`, `integral_tadpole_one`), and has simple poles at
`D = 2, 4, 6, …` (`meromorphicOrderAt_tadpole`) and no others (`analyticAt_tadpole`).

**A hard cutoff at `d = 4`** gives `∫_{|k| < Λ} d⁴k (k² + m²)^{-1} = π² (Λ² - m² log(1 + Λ²/m²))`
(`cutoffTadpole_eq`, by the radial formula and `vol B⁴ = π²/2`). With the divergences removed at the same scale
`μ = 1` (the quadratic divergence `π²Λ²`, and the pole `1/ε` matched with `log Λ²`), the finite parts are
`π² m² log m²` for the cutoff (`tendsto_cutoffTadpole_finitePart`) and `π² m² (γ - 1 + log π + log m²)` for
dimensional regularisation at `d = 4 - 2ε` (`tendsto_tadpole_finitePart`, from `Γ(-1 + ε) = -1/ε + (γ - 1) + o(1)`,
`γ = -Γ'(1)`). They differ by `π² m² (γ - 1 + log π) > 0` (`tadpole_cutoff_finitePart_ne`): the finite part depends
on the scheme.
-/

open Real MeasureTheory Set Filter Topology

namespace Lightlike.FieldTheory.DimReg

/-- **The massive tadpole** `T(D) = π^{D/2} Γ(1 - D/2) m^{D-2}` as a function of the dimension `D ∈ ℂ`. -/
noncomputable def tadpole (m : ℝ) (D : ℂ) : ℂ := (π : ℂ) ^ (D / 2) * Complex.Gamma (1 - D / 2) * (m : ℂ) ^ (D - 2)

variable {m : ℝ}

/-- The tadpole is the master formula at `ν = 1`, `a = m²`. -/
lemma tadpole_eq_dimRegMaster (hm : 0 < m) : tadpole m = dimRegMaster 1 (m ^ 2) := by
  funext D
  unfold tadpole dimRegMaster
  have hc : ((m ^ 2 : ℝ) : ℂ) ^ (D / 2 - ((1 : ℝ) : ℂ)) = (m : ℂ) ^ (D - 2) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos hm 2).ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hm.ne'), ← Complex.ofReal_log (sq_nonneg m),
      ← Complex.ofReal_log hm.le, Real.log_pow]
    push_cast; ring_nf
  rw [hc, Complex.ofReal_one, Complex.Gamma_one, div_one]

/-- **Trust check (t1): the tadpole is the special case `ν = 1`, `q = 0`, `M = m²` of the master integral**: in the
integer dimensions where the integral converges (`0 < d < 2`), `∫ dᵈk (k² + m²)^{-1} = T(d)`. -/
theorem integral_tadpole_eq (hm : 0 < m) {d : ℕ} (hd0 : 0 < d) (hd : (d : ℝ) < 2) :
    ((∫ k : EuclideanSpace ℝ (Fin d), (‖k‖ ^ 2 + m ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) = tadpole m d := by
  have h := integral_oneLoop_eq_dimRegMaster (ν := 1) (M := m ^ 2) hd0 (by linarith) 0 (by simpa using pow_pos hm 2)
  simp only [inner_zero_right, mul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at h
  rw [h, tadpole_eq_dimRegMaster hm]

/-- At `d = 1`: `∫ dk/(k² + m²) = π/m`. -/
theorem integral_tadpole_one (hm : 0 < m) :
    ∫ k : EuclideanSpace ℝ (Fin 1), (‖k‖ ^ 2 + m ^ 2) ^ (-1 : ℝ) = π / m := by
  have h := (integral_oneLoop (ν := 1) (M := m ^ 2) (d := 1) one_pos (by norm_num) 0
    (by simpa using pow_pos hm 2)).2
  simp only [inner_zero_right, mul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, Nat.cast_one, Gamma_one, div_one] at h
  rw [h, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Gamma_one_half_eq, show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num,
    rpow_neg (sq_nonneg m), ← sqrt_eq_rpow, ← sqrt_eq_rpow, sqrt_sq hm.le, mul_self_sqrt pi_pos.le]
  ring

/-- **The tadpole has simple poles at `D = 2, 4, 6, …`** (t1). -/
theorem meromorphicOrderAt_tadpole (hm : 0 < m) (j : ℕ) : meromorphicOrderAt (tadpole m) (2 * (j + 1)) = -1 := by
  have h := meromorphicOrderAt_dimRegMaster (ν := 1) (a := m ^ 2) one_pos (pow_pos hm 2) j
  rw [show (2 * ((1 : ℝ) : ℂ) + 2 * j) = 2 * (j + 1) by push_cast; ring] at h
  rw [tadpole_eq_dimRegMaster hm, h]

/-- **And nowhere else** (t1): away from `D = 2, 4, 6, …` the tadpole is analytic. -/
theorem analyticAt_tadpole (hm : 0 < m) {D : ℂ} (hD : ∀ j : ℕ, D ≠ 2 * (j + 1)) : AnalyticAt ℂ (tadpole m) D := by
  rw [tadpole_eq_dimRegMaster hm]
  exact analyticAt_dimRegMaster (pow_pos hm 2) fun j h => hD j (by rw [h]; push_cast; ring)

/-! ### A hard cutoff at `d = 4` -/

/-- **The tadpole with a hard cutoff** in four dimensions: `∫_{|k| < Λ} d⁴k (k² + m²)^{-1}`. -/
noncomputable def cutoffTadpole (m Λ : ℝ) : ℝ :=
  ∫ k in Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) Λ, (‖k‖ ^ 2 + m ^ 2)⁻¹

lemma volume_real_ball_four : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1) = π ^ 2 / 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
  rw [ENNReal.toReal_ofReal (by positivity), show (4 : ℕ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
    Gamma_nat_eq_factorial, show √π ^ 4 = (√π ^ 2) ^ 2 by ring, sq_sqrt pi_pos.le]
  norm_num

/-- **The cutoff tadpole in closed form**: `∫_{|k| < Λ} d⁴k (k² + m²)^{-1} = π² (Λ² - m² log(1 + Λ²/m²))`. -/
theorem cutoffTadpole_eq (hm : 0 < m) {Λ : ℝ} (hΛ : 0 < Λ) :
    cutoffTadpole m Λ = π ^ 2 * (Λ ^ 2 - m ^ 2 * log (1 + Λ ^ 2 / m ^ 2)) := by
  unfold cutoffTadpole
  rw [← integral_indicator measurableSet_ball]
  have e : (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) Λ).indicator (fun k => (‖k‖ ^ 2 + m ^ 2)⁻¹) =
      fun k => (Iio Λ).indicator (fun r : ℝ => (r ^ 2 + m ^ 2)⁻¹) ‖k‖ := by
    ext k; simp [indicator]
  rw [e, integral_fun_norm_addHaar, finrank_euclideanSpace_fin, volume_real_ball_four]
  have hI : ∫ y in Ioi (0 : ℝ), y ^ (4 - 1) • (Iio Λ).indicator (fun r : ℝ => (r ^ 2 + m ^ 2)⁻¹) y =
      ∫ y in (0 : ℝ)..Λ, y ^ 3 / (y ^ 2 + m ^ 2) := by
    rw [intervalIntegral.integral_of_le hΛ.le, integral_Ioc_eq_integral_Ioo, ← Ioi_inter_Iio,
      ← setIntegral_indicator measurableSet_Iio]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [smul_eq_mul, indicator]
    split_ifs <;> simp [div_eq_mul_inv]
  have hF : ∫ y in (0 : ℝ)..Λ, y ^ 3 / (y ^ 2 + m ^ 2) =
      (Λ ^ 2 - m ^ 2 * log (Λ ^ 2 + m ^ 2)) / 2 - (0 ^ 2 - m ^ 2 * log (0 ^ 2 + m ^ 2)) / 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      have h0 : 0 < x ^ 2 + m ^ 2 := by positivity
      have := ((hasDerivAt_pow 2 x).sub ((((hasDerivAt_pow 2 x).add_const (m ^ 2)).log h0.ne').const_mul
        (m ^ 2))).div_const 2
      convert this using 1
      field_simp
      ring
    · exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun x _ => by positivity).intervalIntegrable
  rw [hI, hF]
  have hm2 : 0 < m ^ 2 := by positivity
  rw [show 1 + Λ ^ 2 / m ^ 2 = (Λ ^ 2 + m ^ 2) / m ^ 2 by field_simp; ring, log_div (by positivity) hm2.ne']
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring_nf

/-- **The finite part of the cutoff tadpole**: `cutoff(Λ) - π²Λ² + π² m² log Λ² → π² m² log m²` as `Λ → ∞` (the
quadratic and logarithmic divergences removed, with the scale `μ = 1` in the logarithm). -/
theorem tendsto_cutoffTadpole_finitePart (hm : 0 < m) :
    Tendsto (fun Λ => cutoffTadpole m Λ - π ^ 2 * Λ ^ 2 + π ^ 2 * m ^ 2 * log (Λ ^ 2)) atTop
      (𝓝 (π ^ 2 * m ^ 2 * log (m ^ 2))) := by
  have hm2 : 0 < m ^ 2 := by positivity
  have hlim : Tendsto (fun Λ : ℝ => π ^ 2 * m ^ 2 * (log (m ^ 2) - log (1 + m ^ 2 / Λ ^ 2))) atTop
      (𝓝 (π ^ 2 * m ^ 2 * (log (m ^ 2) - log (1 + 0)))) := by
    refine Tendsto.const_mul _ (Tendsto.const_sub _ ((continuousAt_log (by norm_num)).tendsto.comp ?_))
    refine Tendsto.const_add _ ?_
    exact (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))
  rw [add_zero, log_one, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Λ hΛ
  rw [cutoffTadpole_eq hm hΛ]
  have hΛ2 : 0 < Λ ^ 2 := by positivity
  rw [show 1 + Λ ^ 2 / m ^ 2 = Λ ^ 2 / m ^ 2 * (1 + m ^ 2 / Λ ^ 2) by field_simp; ring,
    log_mul (by positivity) (by positivity), log_div hΛ2.ne' hm2.ne']
  ring

/-! ### The dimensionally regularised tadpole at `d = 4 - 2ε` -/

lemma tadpole_ofReal (hm : 0 < m) (x : ℝ) :
    tadpole m x = ((π ^ (x / 2) * Gamma (1 - x / 2) * m ^ (x - 2) : ℝ) : ℂ) := by
  unfold tadpole
  have h1 : (π : ℂ) ^ ((x : ℂ) / 2) = ((π ^ (x / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow pi_pos.le]; push_cast; rfl
  have h2 : (m : ℂ) ^ ((x : ℂ) - 2) = ((m ^ (x - 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hm.le]; push_cast; rfl
  have h3 : Complex.Gamma (1 - (x : ℂ) / 2) = ((Gamma (1 - x / 2) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [h1, h2, h3]; push_cast; ring

/-- The analytic function `h(ε) = π^{2-ε} m^{2-2ε} Γ(1 + ε)/(ε - 1)`, with `T(4 - 2ε) = (h(ε) - h(0))/ε - π²m²/ε`. -/
noncomputable def tadpoleNum (m ε : ℝ) : ℝ := π ^ (2 - ε) * m ^ (2 - 2 * ε) * Gamma (1 + ε) / (ε - 1)

lemma hasDerivAt_tadpoleNum (hm : 0 < m) :
    HasDerivAt (tadpoleNum m) (π ^ 2 * m ^ 2 * (eulerMascheroniConstant - 1 + log π + log (m ^ 2))) 0 := by
  have hA := ((hasDerivAt_id (0 : ℝ)).const_sub 2).const_rpow pi_pos
  have hB := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub 2).const_rpow hm
  have hG1 : HasDerivAt Gamma (deriv Gamma 1) 1 :=
    (Real.differentiableAt_Gamma fun n h => by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]).hasDerivAt
  have hG : HasDerivAt (fun ε : ℝ => Gamma (1 + ε)) (deriv Gamma 1) 0 := by
    exact HasDerivAt.comp_const_add 1 0 (by simpa using hG1)
  have hC := (hasDerivAt_id (0 : ℝ)).sub_const 1
  have h := ((hA.mul hB).mul hG).div hC (by norm_num)
  unfold tadpoleNum
  convert h using 1
  · ext ε; simp
  · have hγ : deriv Gamma 1 = -eulerMascheroniConstant := by
      rw [Real.eulerMascheroniConstant_eq_neg_deriv]; ring
    rw [hγ]
    simp only [Pi.mul_apply, id, sub_zero, mul_zero, add_zero, Gamma_one, rpow_two]
    rw [Real.log_pow]
    push_cast
    ring

lemma tadpole_four_sub (hm : 0 < m) {ε : ℝ} (h0 : ε ≠ 0) (h1 : ε ≠ 1) :
    tadpole m ((4 - 2 * ε : ℝ) : ℂ) + ((π ^ 2 * m ^ 2 / ε : ℝ) : ℂ) =
      ((ε⁻¹ • (tadpoleNum m (0 + ε) - tadpoleNum m 0) : ℝ) : ℂ) := by
  rw [tadpole_ofReal hm, ← Complex.ofReal_add]
  congr 1
  have hΓ : Gamma (1 + ε) = ε * (ε - 1) * Gamma (1 - (4 - 2 * ε) / 2) := by
    rw [show 1 + ε = ε + 1 by ring, Gamma_add_one h0, show ε = (ε - 1) + 1 by ring, Gamma_add_one (sub_ne_zero.mpr h1)]
    rw [show (ε - 1 + 1) - 1 = 1 - (4 - 2 * (ε - 1 + 1)) / 2 by ring]
    ring_nf
  have hε1 : ε - 1 ≠ 0 := sub_ne_zero.mpr h1
  unfold tadpoleNum
  rw [zero_add, hΓ, show (4 - 2 * ε) / 2 = 2 - ε by ring, show (4 - 2 * ε) - 2 = 2 - 2 * ε by ring]
  simp only [sub_zero, mul_zero, add_zero, Gamma_one, rpow_two, smul_eq_mul]
  field_simp
  ring

/-- **The finite part of the dimensionally regularised tadpole** at `d = 4 - 2ε`:
`T(4 - 2ε) + π² m²/ε → π² m² (γ - 1 + log π + log m²)` as `ε → 0`, from `Γ(-1 + ε) = -1/ε + (γ - 1) + o(1)`. -/
theorem tendsto_tadpole_finitePart (hm : 0 < m) :
    Tendsto (fun ε : ℝ => tadpole m ((4 - 2 * ε : ℝ) : ℂ) + ((π ^ 2 * m ^ 2 / ε : ℝ) : ℂ)) (𝓝[≠] 0)
      (𝓝 ((π ^ 2 * m ^ 2 * (eulerMascheroniConstant - 1 + log π + log (m ^ 2)) : ℝ) : ℂ)) := by
  have hs := ((Complex.continuous_ofReal.tendsto _).comp (hasDerivAt_tadpoleNum hm).tendsto_slope_zero)
  refine hs.congr' ?_
  have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ε ≠ 1 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℝ) ≠ 1))
  filter_upwards [self_mem_nhdsWithin, h1] with ε h0 h1
  exact (tadpole_four_sub hm h0 h1).symm

/-- `γ - 1 + log π > 0` (`γ > 1/2` and `π > e`). -/
lemma eulerMascheroni_sub_one_add_log_pi_pos : 0 < eulerMascheroniConstant - 1 + log π := by
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  have hlog : 1 < log π := by
    rw [Real.lt_log_iff_exp_lt pi_pos]
    linarith [Real.exp_one_lt_d9, Real.pi_gt_three]
  linarith

/-- **Trust check (t2): a hard cutoff gives a different finite part of the tadpole at `d = 4`.** With the divergences
matched at the same scale `μ = 1` (the pole `1/ε` against `log Λ²`, the quadratic divergence `π²Λ²` removed):
the cutoff finite part is `π² m² log m²`, the dimensionally regularised one `π² m² (γ - 1 + log π + log m²)`, and
they differ by `π² m² (γ - 1 + log π) > 0`. -/
theorem tadpole_cutoff_finitePart_ne (hm : 0 < m) :
    Tendsto (fun Λ => cutoffTadpole m Λ - π ^ 2 * Λ ^ 2 + π ^ 2 * m ^ 2 * log (Λ ^ 2)) atTop
        (𝓝 (π ^ 2 * m ^ 2 * log (m ^ 2))) ∧
      Tendsto (fun ε : ℝ => tadpole m ((4 - 2 * ε : ℝ) : ℂ) + ((π ^ 2 * m ^ 2 / ε : ℝ) : ℂ)) (𝓝[≠] 0)
        (𝓝 ((π ^ 2 * m ^ 2 * (eulerMascheroniConstant - 1 + log π + log (m ^ 2)) : ℝ) : ℂ)) ∧
      π ^ 2 * m ^ 2 * (eulerMascheroniConstant - 1 + log π + log (m ^ 2)) ≠ π ^ 2 * m ^ 2 * log (m ^ 2) := by
  refine ⟨tendsto_cutoffTadpole_finitePart hm, tendsto_tadpole_finitePart hm, fun h => ?_⟩
  have hpos := eulerMascheroni_sub_one_add_log_pi_pos
  have : 0 < π ^ 2 * m ^ 2 * (eulerMascheroniConstant - 1 + log π) := by positivity
  linarith

end Lightlike.FieldTheory.DimReg
