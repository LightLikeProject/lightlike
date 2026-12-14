import Lightlike.Asymptotics.Tauberian.Remainder

/-!
# Vacuum dominance from modular invariance and a gap

Let `σ` be a positive measure on `ℝ` (the spectrum in the shifted variable `x = Δ - c/12`, with `v = c/12`) whose
partition function `Z(β) = ∫ e^{-β x} dσ` is finite for `β > 0` and modular invariant, `Z(β) = Z(4π²/β)`. If the
spectrum has the vacuum, an atom of mass `1` at `-v` with nothing below it, and a gap `Δ₁ > 0` above it, then the
vacuum dominates at high temperature:

`Z(β) = e^{π² c/(3β)} (1 + O(e^{-4π² Δ₁/β}))` as `β → 0` (`vacuum_dominance`, with `c = 12 v`).

So the high-temperature hypothesis of `SpectralHyp` follows from modular invariance with a gap
(`spectralHyp_of_gap`); `vacuum_gap_of_modular` is the converse.

Proof: by modular invariance `Z(β) = Z(β')` with `β' = 4π²/β`. The vacuum contributes `e^{β' v}`, and every other
state has `x ≥ Δ₁ - v`, so for `β' ≥ 1` its weight is `e^{-β' x} ≤ e^{-(β' - 1)(Δ₁ - v)} e^{-x}`: the rest of
`Z(β')` is at most `e^{-(β' - 1)(Δ₁ - v)} Z(1)`.
-/

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace Lightlike.Tauberian

/-- The shifted exponential `x ↦ e^{-β (x + v)}` is integrable when `x ↦ e^{-β x}` is. -/
lemma integrable_exp_shift (σ : Measure ℝ) (v : ℝ) {β : ℝ}
    (hint : Integrable (fun x : ℝ => Real.exp (-β * x)) σ) :
    Integrable (fun x : ℝ => Real.exp (-β * (x + v))) σ := by
  have h1 : ∀ x : ℝ, Real.exp (-(v * β)) * Real.exp (-β * x) = Real.exp (-β * (x + v)) := fun x => by
    rw [← Real.exp_add]; congr 1; ring
  exact (hint.const_mul (Real.exp (-(v * β)))).congr (Filter.Eventually.of_forall fun x => h1 x)

/-- **The part above the vacuum is controlled by its value at `β = 1`.** If `σ` has no mass in `(-v, -v + Δ₁)`,
then for `β ≥ 1` the integral of `e^{-β (x + v)}` over `x > -v` is at most `e^{-(β - 1) Δ₁}` times its value at
`β = 1`: for `x + v ≥ Δ₁` one has `e^{-β (x + v)} = e^{-(β - 1)(x + v)} e^{-(x + v)}`, which is at most
`e^{-(β - 1) Δ₁} e^{-(x + v)}`. -/
lemma tail_integral_bound (σ : Measure ℝ) {v Δ₁ : ℝ}
    (hint : ∀ β : ℝ, 0 < β → Integrable (fun x : ℝ => Real.exp (-β * x)) σ)
    (hgap : σ (Ioo (-v) (-v + Δ₁)) = 0) {β : ℝ} (hβ : 1 ≤ β) :
    ∫ x in Ioi (-v), Real.exp (-β * (x + v)) ∂σ ≤
      Real.exp (-((β - 1) * Δ₁)) * ∫ x in Ioi (-v), Real.exp (-1 * (x + v)) ∂σ := by
  have hβ0 : 0 < β := by linarith
  have hae : ∀ᵐ x ∂σ, x ∉ Ioo (-v) (-v + Δ₁) := measure_eq_zero_iff_ae_notMem.1 hgap
  rw [← integral_const_mul]
  refine setIntegral_mono_ae_restrict (integrable_exp_shift σ v (hint β hβ0)).integrableOn
    ((integrable_exp_shift σ v (hint 1 one_pos)).const_mul _).integrableOn ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
  filter_upwards [hae] with x hx hxI
  simp only [mem_Ioo, not_and, not_lt] at hx
  have hx' : Δ₁ ≤ x + v := by have := hx hxI; linarith
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) (sub_nonneg.2 hx')]

/-- **The remainder above the vacuum.** Under the vacuum and gap hypotheses, for `β ≥ 1`
`0 ≤ e^{-v β} Z(β) - 1 ≤ Z(1) e^{Δ₁ - v} e^{-Δ₁ β}`. -/
lemma remainder_bound (σ : Measure ℝ) {v Δ₁ : ℝ}
    (hint : ∀ β : ℝ, 0 < β → Integrable (fun x : ℝ => Real.exp (-β * x)) σ)
    (hbelow : σ (Iio (-v)) = 0) (hvac : σ.real {-v} = 1) (hgap : σ (Ioo (-v) (-v + Δ₁)) = 0)
    {β : ℝ} (hβ : 1 ≤ β) :
    0 ≤ Real.exp (-(v * β)) * (∫ x, Real.exp (-β * x) ∂σ) - 1 ∧
      Real.exp (-(v * β)) * (∫ x, Real.exp (-β * x) ∂σ) - 1 ≤
        (∫ x, Real.exp (-1 * x) ∂σ) * Real.exp (Δ₁ - v) * Real.exp (-(Δ₁ * β)) := by
  have hβ0 : 0 < β := by linarith
  have hEq := exp_mul_Z_eq σ hbelow hβ0 (hint β hβ0)
  have hEq1 := exp_mul_Z_eq σ hbelow one_pos (hint 1 one_pos)
  rw [hvac] at hEq hEq1
  have htail := tail_integral_bound σ hint hgap hβ
  have hnn : 0 ≤ ∫ x in Ioi (-v), Real.exp (-β * (x + v)) ∂σ :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => (Real.exp_pos _).le
  refine ⟨by linarith, ?_⟩
  have hexp : Real.exp (-((β - 1) * Δ₁)) * Real.exp (-(v * 1)) =
      Real.exp (Δ₁ - v) * Real.exp (-(Δ₁ * β)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hT1 : ∫ x in Ioi (-v), Real.exp (-1 * (x + v)) ∂σ ≤
      Real.exp (-(v * 1)) * ∫ x, Real.exp (-1 * x) ∂σ := by linarith
  calc Real.exp (-(v * β)) * (∫ x, Real.exp (-β * x) ∂σ) - 1
      = ∫ x in Ioi (-v), Real.exp (-β * (x + v)) ∂σ := by linarith
    _ ≤ Real.exp (-((β - 1) * Δ₁)) * ∫ x in Ioi (-v), Real.exp (-1 * (x + v)) ∂σ := htail
    _ ≤ Real.exp (-((β - 1) * Δ₁)) * (Real.exp (-(v * 1)) * ∫ x, Real.exp (-1 * x) ∂σ) :=
        mul_le_mul_of_nonneg_left hT1 (Real.exp_pos _).le
    _ = (∫ x, Real.exp (-1 * x) ∂σ) * Real.exp (Δ₁ - v) * Real.exp (-(Δ₁ * β)) := by
        rw [← mul_assoc, hexp]; ring

/-- **Vacuum dominance** (the CF5 estimate): under modular invariance with the vacuum at `-v` and a gap `Δ₁` above
it, `|Z(β) e^{-4π² v/β} - 1| ≤ C e^{-4π² Δ₁/β}` for `0 < β < 4π²`. With `v = c/12` this is
`Z(β) = e^{π² c/(3β)} (1 + O(e^{-4π² Δ₁/β}))` for real `β`; `vacuum_dominance_complex` is the complex form. -/
theorem vacuum_dominance (σ : Measure ℝ) {v Δ₁ : ℝ}
    (hint : ∀ β : ℝ, 0 < β → Integrable (fun x : ℝ => Real.exp (-β * x)) σ)
    (hmod : ∀ β : ℝ, 0 < β → ∫ x, Real.exp (-β * x) ∂σ = ∫ x, Real.exp (-(4 * Real.pi ^ 2 / β) * x) ∂σ)
    (hbelow : σ (Iio (-v)) = 0) (hvac : σ.real {-v} = 1) (hgap : σ (Ioo (-v) (-v + Δ₁)) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 < β → β < 4 * Real.pi ^ 2 →
      |(∫ x, Real.exp (-β * x) ∂σ) * Real.exp (-(4 * Real.pi ^ 2 * v / β)) - 1| ≤
        C * Real.exp (-(4 * Real.pi ^ 2 * Δ₁ / β)) := by
  -- the estimate holds without the positivity of `v` and `Δ₁`
  refine ⟨(∫ x, Real.exp (-1 * x) ∂σ) * Real.exp (Δ₁ - v), ?_, ?_⟩
  · have hZ1 : 0 ≤ ∫ x, Real.exp (-1 * x) ∂σ := integral_nonneg fun _ => (Real.exp_pos _).le
    positivity
  · intro β hβ hβ4
    have hβ1 : 1 ≤ 4 * Real.pi ^ 2 / β := by
      rw [le_div_iff₀ hβ]; linarith
    obtain ⟨h0, h1⟩ := remainder_bound σ hint hbelow hvac hgap hβ1
    have e1 : Real.exp (-(4 * Real.pi ^ 2 * v / β)) = Real.exp (-(v * (4 * Real.pi ^ 2 / β))) := by
      congr 2; ring
    have e2 : Real.exp (-(4 * Real.pi ^ 2 * Δ₁ / β)) = Real.exp (-(Δ₁ * (4 * Real.pi ^ 2 / β))) := by
      congr 2; ring
    rw [hmod β hβ, e1, e2, mul_comm (∫ x, Real.exp (-(4 * Real.pi ^ 2 / β) * x) ∂σ), abs_of_nonneg h0]
    exact h1

/-- **Vacuum dominance for complex temperature** (MZ (2.5) for `Re β > 0`): with `β' = 4π²/β`,
`|Z(β) e^{-β' v} - 1| ≤ C |e^{-β' Δ₁}| = C e^{-Δ₁ Re β'}` whenever `Re β' ≥ 1`. As `β → 0` in a sector
`|arg β| ≤ θ < π/2`, `Re β' ≥ 4π² cos θ/|β| → ∞`. -/
theorem vacuum_dominance_complex (σ : Measure ℝ) {v Δ₁ : ℝ}
    (hint : ∀ β : ℝ, 0 < β → Integrable (fun x : ℝ => Real.exp (-β * x)) σ)
    (hmodC : ∀ z : ℂ, 0 < z.re → laplaceC σ z = laplaceC σ (4 * (Real.pi : ℂ) ^ 2 / z))
    (hbelow : σ (Iio (-v)) = 0) (hvac : σ.real {-v} = 1) (hgap : σ (Ioo (-v) (-v + Δ₁)) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℂ, 1 ≤ (4 * (Real.pi : ℂ) ^ 2 / β).re →
      ‖laplaceC σ β * Complex.exp (-(4 * (Real.pi : ℂ) ^ 2 * v / β)) - 1‖ ≤
        C * ‖Complex.exp (-(4 * (Real.pi : ℂ) ^ 2 * Δ₁ / β))‖ := by
  refine ⟨remainderR σ v 1 * Real.exp Δ₁, mul_nonneg (remainderR_nonneg σ v 1) (Real.exp_pos _).le, ?_⟩
  intro β hw
  set w : ℂ := 4 * (Real.pi : ℂ) ^ 2 / β with hwdef
  have hw0 : 0 < w.re := by linarith
  have hπ : (4 * (Real.pi : ℂ) ^ 2) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 this)
  have hβw : 4 * (Real.pi : ℂ) ^ 2 / w = β := by rw [hwdef, div_div_cancel₀ hπ]
  have hZ : laplaceC σ β = laplaceC σ w := by rw [hmodC w hw0, hβw]
  have hint' := hint w.re hw0
  rw [hZ, laplaceC_eq_atom_add σ hbelow hvac hw0 hint']
  set I : ℂ := ∫ x in Ioi (-v), Complex.exp (-(w * x)) ∂σ with hIdef
  have hI := norm_Ioi_le σ v hint'
  rw [← hIdef] at hI
  have e1 : 4 * (Real.pi : ℂ) ^ 2 * v / β = w * v := by rw [hwdef]; ring
  have e2 : 4 * (Real.pi : ℂ) ^ 2 * Δ₁ / β = w * Δ₁ := by rw [hwdef]; ring
  have hre : ∀ a : ℝ, (-(w * a)).re = -(w.re * a) := fun a => by simp
  have hexp : (Complex.exp (w * v) + I) * Complex.exp (-(w * v)) - 1 = I * Complex.exp (-(w * v)) := by
    rw [add_mul, ← Complex.exp_add]; simp
  rw [e1, e2, hexp, norm_mul, Complex.norm_exp, Complex.norm_exp, hre, hre]
  have htail : remainderR σ v w.re ≤ Real.exp (-((w.re - 1) * Δ₁)) * remainderR σ v 1 :=
    tail_integral_bound σ hint hgap hw
  calc ‖I‖ * Real.exp (-(w.re * v))
      ≤ (Real.exp (v * w.re) * remainderR σ v w.re) * Real.exp (-(w.re * v)) :=
        mul_le_mul_of_nonneg_right hI (Real.exp_pos _).le
    _ = remainderR σ v w.re := by
        rw [mul_comm (Real.exp _) _, mul_assoc, ← Real.exp_add]
        rw [show v * w.re + -(w.re * v) = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ Real.exp (-((w.re - 1) * Δ₁)) * remainderR σ v 1 := htail
    _ = remainderR σ v 1 * Real.exp Δ₁ * Real.exp (-(w.re * Δ₁)) := by
        rw [mul_comm (Real.exp _) _, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **The high-temperature hypothesis of `SpectralHyp` from modular invariance with a gap**: the measure satisfies
`SpectralHyp σ v (4π² Δ₁) C (4π²)` for some `C`. -/
theorem spectralHyp_of_gap (σ : Measure ℝ) {v Δ₁ : ℝ} (hv : 0 < v) (hΔ₁ : 0 < Δ₁)
    (hint : ∀ β : ℝ, 0 < β → Integrable (fun x : ℝ => Real.exp (-β * x)) σ)
    (hmod : ∀ β : ℝ, 0 < β → ∫ x, Real.exp (-β * x) ∂σ = ∫ x, Real.exp (-(4 * Real.pi ^ 2 / β) * x) ∂σ)
    (hbelow : σ (Iio (-v)) = 0) (hvac : σ.real {-v} = 1) (hgap : σ (Ioo (-v) (-v + Δ₁)) = 0) :
    ∃ C : ℝ, SpectralHyp σ v (4 * Real.pi ^ 2 * Δ₁) C (4 * Real.pi ^ 2) := by
  obtain ⟨C, -, hC⟩ := vacuum_dominance σ hint hmod hbelow hvac hgap
  refine ⟨C, ⟨hv, by positivity, by positivity, hint, hmod, ?_⟩⟩
  intro β hβ hβ4
  have h := hC β hβ hβ4
  set Z : ℝ := ∫ x, Real.exp (-β * x) ∂σ with hZ
  have hinv : Real.exp (4 * Real.pi ^ 2 * v / β) * Real.exp (-(4 * Real.pi ^ 2 * v / β)) = 1 := by
    rw [← Real.exp_add]; simp
  have key : Z - Real.exp (4 * Real.pi ^ 2 * v / β) =
      Real.exp (4 * Real.pi ^ 2 * v / β) * (Z * Real.exp (-(4 * Real.pi ^ 2 * v / β)) - 1) := by
    linear_combination (-Z) * hinv
  rw [key, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (4 * Real.pi ^ 2 * v / β) * |Z * Real.exp (-(4 * Real.pi ^ 2 * v / β)) - 1|
      ≤ Real.exp (4 * Real.pi ^ 2 * v / β) * (C * Real.exp (-(4 * Real.pi ^ 2 * Δ₁ / β))) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = C * Real.exp ((4 * Real.pi ^ 2 * v - 4 * Real.pi ^ 2 * Δ₁) / β) := by
        rw [← mul_assoc, mul_comm (Real.exp _) C, mul_assoc, ← Real.exp_add]; congr 2; ring

/-! ### Control: a spectrum that is not modular invariant -/

/-- **Control: the vacuum alone is not modular invariant**: for `σ = δ_{-v}`, `Z(β) = e^{β v}` and
`Z(1) ≠ Z(4π²)`. -/
theorem dirac_not_modular {v : ℝ} (hv : 0 < v) :
    ∫ x, Real.exp (-1 * x) ∂(Measure.dirac (-v)) ≠
      ∫ x, Real.exp (-(4 * Real.pi ^ 2 / 1) * x) ∂(Measure.dirac (-v)) := by
  rw [integral_dirac, integral_dirac]
  intro h
  have h1 := Real.exp_injective h
  have hπ : 1 < 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  rw [div_one] at h1
  nlinarith [mul_pos hv (sub_pos.2 hπ)]

/-- **Control: the vacuum alone violates the Cardy asymptotics** of `cardy_relative`: its counting function is `1`
above `-v`, so `σ(-∞, Δ] · √(4π Y) e^{-2Y}` with `Y = √(4π² v Δ)` tends to `0`, not `1`, and no bound
`K Δ^{-1/2}` holds. -/
theorem dirac_not_cardy {v : ℝ} (hv : 0 < v) :
    ¬ ∃ K Δ₁ : ℝ, 0 ≤ K ∧ ∀ Δ : ℝ, Δ₁ ≤ Δ →
      |(Measure.dirac (-v)).real (Iic Δ) * (√(4 * π * √(4 * π ^ 2 * v * Δ)) *
          Real.exp (-(2 * √(4 * π ^ 2 * v * Δ)))) - 1| ≤ K * Δ ^ (-(1 / 2 : ℝ)) := by
  rintro ⟨K, Δ₁, hK, h⟩
  have hY : Tendsto (fun Δ : ℝ => √(4 * π ^ 2 * v * Δ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  have hg : Tendsto (fun y : ℝ => √(4 * π * y) * Real.exp (-(2 * y))) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2 : ℝ) 2 two_pos).const_mul (√(4 * π))
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with y hy
    rw [Real.sqrt_mul (by positivity) y, Real.sqrt_eq_rpow y, neg_mul]
    ring
  have hF : Tendsto (fun Δ : ℝ => √(4 * π * √(4 * π ^ 2 * v * Δ)) *
      Real.exp (-(2 * √(4 * π ^ 2 * v * Δ)))) atTop (𝓝 0) := hg.comp hY
  have hKt : Tendsto (fun Δ : ℝ => K * Δ ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).const_mul K
    simpa using this
  have hev := (hF.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    ((hKt.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    ((eventually_ge_atTop Δ₁).and (eventually_gt_atTop (0 : ℝ))))
  obtain ⟨Δ, hFΔ, hKΔ, hΔ₁, hΔ0⟩ := hev.exists
  have hmeas : (Measure.dirac (-v)).real (Iic Δ) = 1 := by
    have hmem : (-v) ∈ Iic Δ := by simp only [mem_Iic]; linarith
    rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem hmem]
    simp
  have hh := h Δ hΔ₁
  rw [hmeas, one_mul] at hh
  have := (abs_le.1 hh).1
  linarith

end Lightlike.Tauberian
