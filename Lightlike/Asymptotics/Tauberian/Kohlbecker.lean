import Mathlib
import Lightlike.Asymptotics.Tauberian.Ingham
import Lightlike.Asymptotics.FreeBosonGrowth.FreeBoson3

/-!
# Kohlbecker's Tauberian theorem

**Theorem** (`kohlbecker_iff`). Let `μ` be a measure on `ℝ`, supported by `[0, ∞)` and finite on compact
sets, and `M(λ) = ∫_{[0,∞)} e^{-x/λ} dμ(x)` for `λ > 0`. For `α > 1` and `B > 0`,
`log μ[0, x] ∼ B x^{1/α}` as `x → ∞` if and only if
`log M(λ) ∼ (α - 1) (B/α)^{α/(α-1)} λ^{1/(α-1)}` as `λ → ∞`.

No integrability of `e^{-x/λ}` is assumed: in the direction `⇒` it follows from the growth of `μ[0, x]`;
in the direction `⇐` the hypothesis forces `M(λ)` to be a convergent integral for large `λ` (the Bochner
integral of a non-integrable function is `0`, whose logarithm is `0`). The case `α = 2`, direction `⇐`,
with `λ = 1/β`, is `ingham_log` (`ingham_log_of_kohlbecker` derives it from `kohlbecker_iff`).

## Proof

Write `F x = μ[0, x]`, `L β = ∫ e^{-β x} dμ`, so that `M λ = L (1/λ)` (`kohlM_eq_laplace`). The saddle
for the Legendre transform of `B x^{1/α}` at `x = y^α` is at `λ = (α/B) y^{α-1}`, i.e. at
`β = betaOf α B y = (B/α) / y^{α-1}`; there `β x = (B/α) y` and the predicted size of `log M` is
`(α-1) B y / α`. A change of variables `x = κ y^a` (`tendsto_reparam`) turns both asymptotic statements
into statements about `y → ∞` with linear normalisations, so all later estimates are linear in `y`.

* **`⇒`** (`forward_main`). From `F(t) ≤ K e^{(1+ε) B t^{1/α}}` (`exists_const_bound`) and the Young
  type inequality `legendre_y` (`α u r - w r^α ≤ (α-1) u (u/w)^{1/(α-1)}`, from Bernoulli's inequality)
  we get `F(t) ≤ R e^{w β t}`, hence, by the layer-cake formula `∫ e^{-β x} dμ = ∫_0^∞ β e^{-β t}
  μ[0,t) dt` (`lintegral_exp_eq_layer`, Tonelli) and `abelian_bound`, that `e^{-β x}` is integrable and
  `L β ≤ R/(1-w)` (`abelian_upper`). Optimising `ε, w → 0` (`exists_small_factor`) gives the upper bound
  for `log M`; the lower bound is `F(X) e^{-β X} ≤ L β` at `X = y^α`.
* **`⇐`** (`backward_main`). Integrability of `e^{-β x}` for every `β > 0` follows from `L β ≠ 0` for
  one small `β` and domination (`hint_of_growth`). The upper bound for `F` is the saddle estimate
  `F(X) ≤ e^{β X} L β` (`backward_upper`). The lower bound is the three-window argument of `ingham_log`
  (`counting_lower_gen`: `[0, X_l]`, `(X_l, X_h]`, `(X_h, ∞)` with `X_{l,h} = (1 ∓ η) y^α`; the outer
  windows are bounded by `L` at the scales `s y`, `s' y` with `s < 1 < s'`, which exist because the
  derivative at `s = 1` of the exponent is `∓η(α-1)`: `exists_lt_of_hasDerivAt_pos/neg`,
  `hasDerivAt_family`) at the scale `(1+η)^{1/α} y` (`lower_at_scale`, `backward_lower`).

`partition_counting_growth` exhibits a measure (the density of states of the chiral free boson) satisfying
the left side with `α = 2`, `B = π √(2/3)`, so the theorem is not vacuous.

## References

* M. Cadena, *A note on Tauberian Theorems of Exponential Type*, arXiv:1503.08793 (2015), Corollary 1.
-/

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace Lightlike.Tauberian

/-- The Laplace transform of Corollary 1 of the source, in the variable `λ`: `M(λ) = ∫_{[0,∞)} e^{-x/λ} dμ`. -/
def kohlM (μ : Measure ℝ) (lam : ℝ) : ℝ := ∫ x in Ici 0, Real.exp (-x / lam) ∂μ

section Helpers

variable {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ]



/-- `∫_{(x,∞)} e^{-c t} dt = e^{-c x} / c`, as a lower integral. -/
lemma lintegral_exp_Ioi {c x : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ioi x, ENNReal.ofReal (Real.exp (-c * t)) = ENNReal.ofReal (Real.exp (-c * x) / c) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Ioi x) :=
    integrableOn_exp_mul_Ioi (by linarith) x
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)]
  rw [integral_exp_mul_Ioi (by linarith) x]
  congr 1
  rw [neg_div_neg_eq]

omit [IsFiniteMeasureOnCompacts μ] in
/-- A measure supported by `[0, ∞)` is its own restriction to `[0, ∞)`. -/
lemma restrict_Ici_eq (hsupp : μ (Iio 0) = 0) : μ.restrict (Ici 0) = μ := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hsupp] with x hx
  simpa using hx

/-- **Layer-cake formula**: `∫ e^{-β x} dμ = ∫_{(0,∞)} β e^{-β t} μ[0, t) dt`. -/
lemma lintegral_exp_eq_layer (hsupp : μ (Iio 0) = 0) {β : ℝ} (hβ : 0 < β) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-β * x)) ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal β * ENNReal.ofReal (Real.exp (-β * t)) * μ (Ico 0 t) := by
  set c : ℝ → ENNReal := fun t => ENNReal.ofReal β * ENNReal.ofReal (Real.exp (-β * t)) with hc
  have hrestr := restrict_Ici_eq hsupp
  -- pointwise: `e^{-β x} = ∫_{(x,∞)} β e^{-β t} dt`
  have h1 : ∀ x : ℝ, ENNReal.ofReal (Real.exp (-β * x)) =
      ∫⁻ t, (if x < t then c t else 0) := by
    intro x
    have : ∀ t : ℝ, (if x < t then c t else 0) = (Ioi x).indicator c t := by
      intro t; simp [Set.indicator, mem_Ioi]
    simp_rw [this]
    rw [lintegral_indicator measurableSet_Ioi]
    simp only [hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_Ioi hβ,
      ← ENNReal.ofReal_mul hβ.le]
    congr 1
    field_simp
  have hmeas : Measurable (Function.uncurry fun (x t : ℝ) => if x < t then c t else 0) := by
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
    simp only [hc]
    fun_prop
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (-β * x)) ∂μ
      = ∫⁻ x, ∫⁻ t, (if x < t then c t else 0) ∂volume ∂μ := by simp_rw [← h1]
    _ = ∫⁻ x, ∫⁻ t, (if x < t then c t else 0) ∂volume ∂(μ.restrict (Ici 0)) := by rw [hrestr]
    _ = ∫⁻ t, ∫⁻ x, (if x < t then c t else 0) ∂(μ.restrict (Ici 0)) := by
        refine lintegral_lintegral_swap ?_
        exact hmeas.aemeasurable
    _ = ∫⁻ t, c t * μ (Ico 0 t) := by
        refine lintegral_congr fun t => ?_
        have : ∀ x : ℝ, (if x < t then c t else 0) = (Iio t).indicator (fun _ => c t) x := by
          intro x; simp [Set.indicator, mem_Iio]
        simp_rw [this]
        rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
        congr 2
        ext x; simp [and_comm]
    _ = ∫⁻ t in Ioi (0 : ℝ), c t * μ (Ico 0 t) := by
        symm
        refine setLIntegral_eq_of_support_subset ?_
        intro t ht
        by_contra h0
        simp only [mem_Ioi, not_lt] at h0
        apply ht
        have : Ico (0 : ℝ) t = ∅ := Ico_eq_empty (not_lt.2 h0)
        simp [this]

omit [IsFiniteMeasureOnCompacts μ] in
/-- The Laplace transform in the variable `λ = 1 / β`. -/
lemma kohlM_eq_laplace (hsupp : μ (Iio 0) = 0) {lam : ℝ} (_hlam : 0 < lam) :
    kohlM μ lam = laplace μ (1 / lam) := by
  unfold kohlM laplace
  rw [restrict_Ici_eq hsupp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  congr 1
  ring

/-- **Abelian bound**: if `μ[0, t] ≤ R e^{(1 - θ) β t}` for `t ≥ 0`, then `e^{-β x}` is `μ`-integrable and
`∫ e^{-β x} dμ ≤ R / θ`. -/
lemma abelian_bound (hsupp : μ (Iio 0) = 0) {β θ R : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (hF : ∀ t : ℝ, 0 ≤ t → counting μ t ≤ R * Real.exp ((1 - θ) * β * t)) :
    Integrable (fun x : ℝ => Real.exp (-β * x)) μ ∧ laplace μ β ≤ R / θ := by
  have hR : 0 ≤ R := by
    have := hF 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    exact (counting_nonneg 0).trans this
  have hlint : ∫⁻ x, ENNReal.ofReal (Real.exp (-β * x)) ∂μ ≤ ENNReal.ofReal (R / θ) := by
    rw [lintegral_exp_eq_layer hsupp hβ]
    calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal β * ENNReal.ofReal (Real.exp (-β * t)) * μ (Ico 0 t)
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (R * β) * ENNReal.ofReal (Real.exp (-(θ * β) * t)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 ≤ t := le_of_lt ht
          have hfin : μ (Icc 0 t) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
          have h2 : μ (Ico 0 t) ≤ ENNReal.ofReal (R * Real.exp ((1 - θ) * β * t)) := by
            calc μ (Ico 0 t) ≤ μ (Icc 0 t) := measure_mono Ico_subset_Icc_self
              _ = ENNReal.ofReal (counting μ t) := by
                  rw [counting, ENNReal.ofReal_toReal hfin]
              _ ≤ _ := ENNReal.ofReal_le_ofReal (hF t ht0)
          calc ENNReal.ofReal β * ENNReal.ofReal (Real.exp (-β * t)) * μ (Ico 0 t)
              ≤ ENNReal.ofReal β * ENNReal.ofReal (Real.exp (-β * t)) *
                  ENNReal.ofReal (R * Real.exp ((1 - θ) * β * t)) := by gcongr
            _ = ENNReal.ofReal (R * β) * ENNReal.ofReal (Real.exp (-(θ * β) * t)) := by
                rw [← ENNReal.ofReal_mul hβ.le, ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                have : Real.exp (-β * t) * Real.exp ((1 - θ) * β * t) = Real.exp (-(θ * β) * t) := by
                  rw [← Real.exp_add]; congr 1; ring
                calc β * Real.exp (-β * t) * (R * Real.exp ((1 - θ) * β * t))
                    = R * β * (Real.exp (-β * t) * Real.exp ((1 - θ) * β * t)) := by ring
                  _ = _ := by rw [this]
      _ = ENNReal.ofReal (R / θ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_exp_Ioi (by positivity : 0 < θ * β), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_zero, Real.exp_zero]
          field_simp
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.exp (-β * x)) μ :=
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-β * x)).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[μ] fun x : ℝ => Real.exp (-β * x) := Filter.Eventually.of_forall fun x => (Real.exp_pos _).le
  have hI : Integrable (fun x : ℝ => Real.exp (-β * x)) μ :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).2 (lt_of_le_of_lt hlint ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, ?_⟩
  unfold laplace
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
  rwa [ENNReal.toReal_ofReal (by positivity)] at this




/-- **Change of variables** `x = κ y^a`: a growth statement `Φ x / (c x^{1/a}) → 1` is the same as
`Φ(κ y^a) / (c κ^{1/a} y) → 1`. -/
lemma tendsto_reparam {Φ : ℝ → ℝ} {a κ c : ℝ} (ha : 0 < a) (hκ : 0 < κ) :
    Tendsto (fun x : ℝ => Φ x / (c * x ^ (1 / a))) atTop (𝓝 1) ↔
      Tendsto (fun y : ℝ => Φ (κ * y ^ a) / (c * κ ^ (1 / a) * y)) atTop (𝓝 1) := by
  have hφ : Tendsto (fun y : ℝ => κ * y ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).const_mul_atTop hκ
  have hψ : Tendsto (fun x : ℝ => (x / κ) ^ (1 / a)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (tendsto_id.atTop_div_const hκ)
  constructor
  · intro h
    refine (h.comp hφ).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [Function.comp_apply]
    have e : c * (κ * y ^ a) ^ (1 / a) = c * κ ^ (1 / a) * y := by
      rw [Real.mul_rpow hκ.le (Real.rpow_nonneg hy.le a), ← Real.rpow_mul hy.le,
        mul_one_div_cancel ha.ne', Real.rpow_one]
      ring
    rw [e]
  · intro h
    refine (h.comp hψ).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply]
    have hxκ : 0 ≤ x / κ := by positivity
    have e1 : κ * ((x / κ) ^ (1 / a)) ^ a = x := by
      rw [← Real.rpow_mul hxκ, one_div_mul_cancel ha.ne', Real.rpow_one]; field_simp
    have e2 : c * κ ^ (1 / a) * (x / κ) ^ (1 / a) = c * x ^ (1 / a) := by
      rw [mul_assoc, ← Real.mul_rpow hκ.le hxκ]
      congr 2
      field_simp
    rw [e1, e2]

/-- Near a point where `g` has positive derivative `d`, `g` is smaller to the left. -/
lemma exists_lt_of_hasDerivAt_pos {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 1) (hd : 0 < d) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ g s < g 1 := by
  have h := hg.isLittleO.def (show 0 < d / 2 by positivity)
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨r, hr, hr'⟩ := h
  set m : ℝ := min (r / 2) (1 / 2) with hm
  have hm0 : 0 < m := lt_min (by positivity) (by norm_num)
  have hm1 : m ≤ 1 / 2 := min_le_right _ _
  have hmr : m ≤ r / 2 := min_le_left _ _
  refine ⟨1 - m, by linarith, by linarith, ?_⟩
  have hdist : dist (1 - m) 1 < r := by
    rw [Real.dist_eq, show 1 - m - 1 = -m by ring, abs_neg, abs_of_pos hm0]; linarith
  have h2 := hr' hdist
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, show 1 - m - 1 = -m by ring, abs_neg,
    abs_of_pos hm0] at h2
  have h3 := (abs_le.1 h2).2
  nlinarith

/-- Near a point where `g` has negative derivative `d`, `g` is smaller to the right. -/
lemma exists_lt_of_hasDerivAt_neg {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 1) (hd : d < 0) :
    ∃ s : ℝ, 1 < s ∧ s < 2 ∧ g s < g 1 := by
  have h := hg.isLittleO.def (show 0 < -d / 2 by linarith)
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨r, hr, hr'⟩ := h
  set m : ℝ := min (r / 2) (1 / 2) with hm
  have hm0 : 0 < m := lt_min (by positivity) (by norm_num)
  have hm1 : m ≤ 1 / 2 := min_le_right _ _
  have hmr : m ≤ r / 2 := min_le_left _ _
  refine ⟨1 + m, by linarith, by linarith, ?_⟩
  have hdist : dist (1 + m) 1 < r := by
    rw [Real.dist_eq, show 1 + m - 1 = m by ring, abs_of_pos hm0]; linarith
  have h2 := hr' hdist
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, show 1 + m - 1 = m by ring,
    abs_of_pos hm0] at h2
  have h3 := (abs_le.1 h2).2
  nlinarith

/-- The derivative at `1` of `s ↦ c (s^{1-α} - 1) + (α - 1) s`. -/
lemma hasDerivAt_family {α c : ℝ} :
    HasDerivAt (fun s : ℝ => c * (s ^ (1 - α) - 1) + (α - 1) * s) ((α - 1) * (1 - c)) 1 := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ (1 - α)) ((1 - α) * (1 : ℝ) ^ (1 - α - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have h2 := ((h1.sub_const 1).const_mul c).add ((hasDerivAt_id (1 : ℝ)).const_mul (α - 1))
  have h3 : HasDerivAt (fun s : ℝ => c * (s ^ (1 - α) - 1) + (α - 1) * s)
      (c * ((1 - α) * (1 : ℝ) ^ (1 - α - 1)) + (α - 1) * 1) 1 := h2
  refine h3.congr_deriv ?_
  rw [Real.one_rpow]
  ring

/-- **A Young-type inequality**: `α u r - w r^α ≤ (α - 1) u (u / w)^{1/(α-1)}` for `r ≥ 0`. -/
lemma young_aux {α u w : ℝ} (hα : 1 < α) (hu : 0 < u) (hw : 0 < w) {r : ℝ} (hr : 0 ≤ r) :
    α * u * r - w * r ^ α ≤ (α - 1) * u * (u / w) ^ (1 / (α - 1)) := by
  set r₀ : ℝ := (u / w) ^ (1 / (α - 1)) with hr₀
  have hα1 : 0 < α - 1 := by linarith
  have hr₀pos : 0 < r₀ := Real.rpow_pos_of_pos (by positivity) _
  have h1 : r₀ ^ (α - 1) = u / w := by
    rw [hr₀, ← Real.rpow_mul (by positivity), one_div_mul_cancel hα1.ne', Real.rpow_one]
  have h2 : r₀ ^ α = (u / w) * r₀ := by
    rw [show α = (α - 1) + 1 by ring, Real.rpow_add hr₀pos, Real.rpow_one, h1]
  have hP : 0 < r₀ ^ α := Real.rpow_pos_of_pos hr₀pos _
  have hb := one_add_mul_self_le_rpow_one_add (show (-1 : ℝ) ≤ r / r₀ - 1 by
    have : 0 ≤ r / r₀ := by positivity
    linarith) hα.le
  rw [show 1 + (r / r₀ - 1) = r / r₀ by ring, Real.div_rpow hr hr₀pos.le] at hb
  rw [le_div_iff₀ hP] at hb
  -- `r^α ≥ r₀^α (1 + α (r / r₀ - 1))`
  have h3 : r₀ ^ α * (1 + α * (r / r₀ - 1)) = (u / w) * r₀ * (1 - α) + α * (u / w) * r := by
    rw [h2]; field_simp; ring
  have h4 : (u / w) * r₀ * (1 - α) + α * (u / w) * r ≤ r ^ α := by rw [← h3, mul_comm]; exact hb
  have h5 : w * ((u / w) * r₀ * (1 - α) + α * (u / w) * r) ≤ w * r ^ α := mul_le_mul_of_nonneg_left h4 hw.le
  have h6 : w * ((u / w) * r₀ * (1 - α) + α * (u / w) * r) = u * r₀ * (1 - α) + α * u * r := by
    field_simp
  nlinarith

/-- **The three windows** for the lower bound of the counting function. -/
lemma counting_lower_gen (hρ : μ (Iio 0) = 0)
    (hint : ∀ β : ℝ, 0 < β → Integrable (fun x : ℝ => Real.exp (-β * x)) μ)
    {β T η r₁ r₂ A A₁ A₂ : ℝ} (hβ : 0 < β) (hT : 0 < T) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hr₂ : 1 ≤ r₂) (hr₁0 : 0 < r₁) (hr₁ : r₁ ≤ 1)
    (hA : Real.exp A ≤ laplace μ β)
    (hA₂ : laplace μ (r₂ * β) ≤ Real.exp A₂) (hA₁ : laplace μ (r₁ * β) ≤ Real.exp A₁)
    (h₂ : (r₂ - 1) * ((1 - η) * T) + A₂ ≤ A - Real.log 4)
    (h₁ : -((1 - r₁) * ((1 + η) * T)) + A₁ ≤ A - Real.log 4) :
    (1 / 2) * Real.exp (A + (1 - η) * T) ≤ counting μ ((1 + η) * T / β) := by
  set Xl : ℝ := (1 - η) * T / β with hXl
  set Xh : ℝ := (1 + η) * T / β with hXh
  have hXl0 : 0 ≤ Xl := by
    have : 0 ≤ 1 - η := by linarith
    positivity
  have hXlh : Xl ≤ Xh := by
    rw [hXl, hXh]
    exact div_le_div_of_nonneg_right (by nlinarith) hβ.le
  have hsplit := laplace_eq_split hint hρ hβ hXl0 hXlh
  have hlog4 : Real.exp (A - Real.log 4) = Real.exp A / 4 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  set E := Real.exp A with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- lower window
  have hlow : ∫ x in Icc (0 : ℝ) Xl, Real.exp (-β * x) ∂μ ≤ E / 4 := by
    have h1 := setIntegral_Icc_le hint hβ (show β ≤ r₂ * β by nlinarith) hXl0
    have h2 : (r₂ * β - β) * Xl = (r₂ - 1) * ((1 - η) * T) := by rw [hXl]; field_simp
    rw [h2] at h1
    refine h1.trans ?_
    calc Real.exp ((r₂ - 1) * ((1 - η) * T)) * laplace μ (r₂ * β)
        ≤ Real.exp ((r₂ - 1) * ((1 - η) * T)) * Real.exp A₂ :=
          mul_le_mul_of_nonneg_left hA₂ (Real.exp_pos _).le
      _ = Real.exp ((r₂ - 1) * ((1 - η) * T) + A₂) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (A - Real.log 4) := Real.exp_le_exp.2 h₂
      _ = E / 4 := hlog4
  -- upper window
  have hhigh : ∫ x in Ioi Xh, Real.exp (-β * x) ∂μ ≤ E / 4 := by
    have hβ' : 0 < r₁ * β := by positivity
    have h1 := setIntegral_Ioi_le hint (β := β) (β' := r₁ * β) (Y := Xh) hβ'
      (by nlinarith)
    have h2 : -(β - r₁ * β) * Xh = -((1 - r₁) * ((1 + η) * T)) := by rw [hXh]; field_simp
    rw [h2] at h1
    refine h1.trans ?_
    calc Real.exp (-((1 - r₁) * ((1 + η) * T))) * laplace μ (r₁ * β)
        ≤ Real.exp (-((1 - r₁) * ((1 + η) * T))) * Real.exp A₁ :=
          mul_le_mul_of_nonneg_left hA₁ (Real.exp_pos _).le
      _ = Real.exp (-((1 - r₁) * ((1 + η) * T)) + A₁) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (A - Real.log 4) := Real.exp_le_exp.2 h₁
      _ = E / 4 := hlog4
  have hmid := setIntegral_Ioc_le hint hβ hXl0 hXlh
  have hmid2 : E / 2 ≤ ∫ x in Ioc Xl Xh, Real.exp (-β * x) ∂μ := by linarith
  have hβXl : -β * Xl = -((1 - η) * T) := by rw [hXl]; field_simp
  rw [hβXl] at hmid
  have key : E / 2 ≤ Real.exp (-((1 - η) * T)) * counting μ Xh := hmid2.trans hmid
  have hexp : Real.exp (A + (1 - η) * T) = E * Real.exp ((1 - η) * T) := by
    rw [hE, Real.exp_add]
  rw [hexp]
  have hpos : 0 < Real.exp ((1 - η) * T) := Real.exp_pos _
  have h1' : Real.exp (-((1 - η) * T)) * Real.exp ((1 - η) * T) = 1 := by
    rw [← Real.exp_add]; simp
  calc (1 / 2) * (E * Real.exp ((1 - η) * T)) = (E / 2) * Real.exp ((1 - η) * T) := by ring
    _ ≤ (Real.exp (-((1 - η) * T)) * counting μ Xh) * Real.exp ((1 - η) * T) :=
        mul_le_mul_of_nonneg_right key hpos.le
    _ = counting μ Xh := by
        rw [mul_assoc, mul_comm (counting μ Xh), ← mul_assoc, h1', one_mul]




/-- The inverse temperature `β(y) = (B / α) / y^{α-1}` whose saddle is at `x = y^α`. -/
def betaOf (α B y : ℝ) : ℝ := (B / α) / y ^ (α - 1)

/-- `β(y) > 0` for `y > 0`. -/
lemma betaOf_pos {α B y : ℝ} (hα : 1 < α) (hB : 0 < B) (hy : 0 < y) : 0 < betaOf α B y := by
  have : 0 < α := by linarith
  unfold betaOf; positivity

/-- At the saddle, `β(y) y^α = (B / α) y`. -/
lemma betaOf_mul_pow {α B y : ℝ} (hα : 1 < α) (hy : 0 < y) :
    betaOf α B y * y ^ α = B / α * y := by
  have h1 : y ^ (α - 1) = y ^ α / y := Real.rpow_sub_one hy.ne' α
  have h2 : 0 < y ^ α := Real.rpow_pos_of_pos hy _
  unfold betaOf
  rw [h1]
  field_simp

/-- `s^{1-α} = (s^{α-1})⁻¹` for `s > 0`. -/
lemma rpow_one_sub {α s : ℝ} (hs : 0 < s) : s ^ (1 - α) = (s ^ (α - 1))⁻¹ := by
  rw [show 1 - α = -(α - 1) by ring, Real.rpow_neg hs.le]

/-- Scaling `y ↦ s y` rescales `β` by `s^{1-α}`. -/
lemma betaOf_scale {α B s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    betaOf α B (s * y) = s ^ (1 - α) * betaOf α B y := by
  unfold betaOf
  rw [rpow_one_sub hs, Real.mul_rpow hs.le hy.le]
  have h1 : 0 < s ^ (α - 1) := Real.rpow_pos_of_pos hs _
  have h2 : 0 < y ^ (α - 1) := Real.rpow_pos_of_pos hy _
  field_simp

/-- The counting function `X ↦ μ[0, X]` is monotone. -/
lemma counting_mono {X Y : ℝ} (h : X ≤ Y) : counting μ X ≤ counting μ Y := by
  unfold counting
  exact ENNReal.toReal_mono isCompact_Icc.measure_lt_top.ne (measure_mono (Icc_subset_Icc_right h))

/-- Two-sided eventual bounds from a ratio limit. -/
lemma ratio_bounds {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun y => f y / (c * y)) atTop (𝓝 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in atTop, (1 - δ) * (c * y) ≤ f y ∧ f y ≤ (1 + δ) * (c * y) := by
  have h1 := h.eventually (Ioo_mem_nhds (show 1 - δ < 1 by linarith) (show 1 < 1 + δ by linarith))
  filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with y hy hy0
  have hcy : 0 < c * y := by positivity
  rw [lt_div_iff₀ hcy, div_lt_iff₀ hcy] at hy
  exact ⟨hy.1.le, hy.2.le⟩

/-- A ratio limit from two-sided eventual bounds. -/
lemma tendsto_of_bounds {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ y in atTop, (1 - δ) * (c * y) ≤ f y ∧ f y ≤ (1 + δ) * (c * y)) :
    Tendsto (fun y => f y / (c * y)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity), eventually_gt_atTop (0 : ℝ)] with y hy hy0
  have hcy : 0 < c * y := by positivity
  rw [Real.dist_eq, abs_lt]
  have h1 : (1 - ε / 2) ≤ f y / (c * y) := (le_div_iff₀ hcy).2 hy.1
  have h2 : f y / (c * y) ≤ 1 + ε / 2 := (div_le_iff₀ hcy).2 hy.2
  constructor <;> linarith

/-- From `log μ[0, x] ∼ B x^{1/α}`: `μ[0, t] ≤ K exp ((1 + ε) B t^{1/α})` for all `t ≥ 0`. -/
lemma exists_const_bound {α B : ℝ} (hα : 1 < α) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε)
    (hx : Tendsto (fun Y : ℝ => Real.log (counting μ (Y ^ α)) / (B * Y)) atTop (𝓝 1)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
      counting μ t ≤ K * Real.exp ((1 + ε) * B * t ^ (1 / α)) := by
  have hα0 : 0 < α := by linarith
  have h := ratio_bounds hB hx hε
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1 h
  set Y₁ : ℝ := max Y₀ 1 with hY₁
  have hY₁pos : 0 < Y₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set T₀ : ℝ := Y₁ ^ α with hT₀
  have hT₀0 : 0 ≤ T₀ := Real.rpow_nonneg hY₁pos.le _
  refine ⟨counting μ T₀ + 1, by linarith [counting_nonneg (ρ := μ) T₀], fun t ht => ?_⟩
  have hK1 : 1 ≤ counting μ T₀ + 1 := by linarith [counting_nonneg (ρ := μ) T₀]
  have hE0 : 0 ≤ (1 + ε) * B * t ^ (1 / α) := by positivity
  have hE1 : 1 ≤ Real.exp ((1 + ε) * B * t ^ (1 / α)) := Real.one_le_exp hE0
  by_cases hcase : t ≤ T₀
  · calc counting μ t ≤ counting μ T₀ := counting_mono hcase
      _ ≤ counting μ T₀ + 1 := by linarith
      _ = (counting μ T₀ + 1) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE1 (by linarith)
  · have hcase := not_le.1 hcase
    set Y : ℝ := t ^ (1 / α) with hY
    have hYt : Y ^ α = t := by
      rw [hY, ← Real.rpow_mul ht, one_div_mul_cancel hα0.ne', Real.rpow_one]
    have hYY : Y₁ ≤ Y := by
      have : Y₁ = T₀ ^ (1 / α) := by
        rw [hT₀, ← Real.rpow_mul hY₁pos.le, mul_one_div_cancel hα0.ne', Real.rpow_one]
      rw [this, hY]
      exact Real.rpow_le_rpow hT₀0 hcase.le (by positivity)
    have hb := (hY₀ Y ((le_max_left _ _).trans hYY)).2
    rw [hYt] at hb
    by_cases hF : counting μ t = 0
    · rw [hF]; positivity
    · have hFpos : 0 < counting μ t := lt_of_le_of_ne (counting_nonneg t) (Ne.symm hF)
      have h1 : counting μ t ≤ Real.exp ((1 + ε) * (B * Y)) := by
        rw [← Real.exp_log hFpos]; exact Real.exp_le_exp.2 hb
      calc counting μ t ≤ Real.exp ((1 + ε) * (B * Y)) := h1
        _ = 1 * Real.exp ((1 + ε) * B * t ^ (1 / α)) := by rw [one_mul, hY]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_right hK1 (Real.exp_pos _).le

/-- The Legendre-type bound at the scale `y`. -/
lemma legendre_y {α B : ℝ} (hα : 1 < α) (hB : 0 < B) {u w y t : ℝ} (hu : 0 < u) (hw : 0 < w)
    (hy : 0 < y) (ht : 0 ≤ t) :
    u * B * t ^ (1 / α) ≤
      (B / α) * y * ((α - 1) * u * (u / w) ^ (1 / (α - 1))) + w * betaOf α B y * t := by
  have hα0 : 0 < α := by linarith
  set r : ℝ := t ^ (1 / α) / y with hr
  have hr0 : 0 ≤ r := by positivity
  have h := young_aux hα hu hw hr0
  have ht' : t = y ^ α * r ^ α := by
    rw [hr, Real.div_rpow (Real.rpow_nonneg ht _) hy.le, ← Real.rpow_mul ht,
      one_div_mul_cancel hα0.ne', Real.rpow_one]
    have : 0 < y ^ α := Real.rpow_pos_of_pos hy _
    field_simp
  have hb := betaOf_mul_pow (α := α) (B := B) hα hy
  have e1 : t ^ (1 / α) = y * r := by rw [hr]; field_simp
  have e2 : w * betaOf α B y * t = w * (B / α) * y * r ^ α := by
    rw [ht']
    calc w * betaOf α B y * (y ^ α * r ^ α) = w * (betaOf α B y * y ^ α) * r ^ α := by ring
      _ = _ := by rw [hb]; ring
  rw [e1, e2]
  have hBy : 0 < B / α * y := by positivity
  have h2 := mul_le_mul_of_nonneg_left h hBy.le
  have e3 : (B / α * y) * (α * u * r) = u * B * (y * r) := by field_simp
  have e4 : (B / α * y) * (w * r ^ α) = w * (B / α) * y * r ^ α := by ring
  have e5 : (B / α * y) * (α * u * r - w * r ^ α) = (B / α * y) * (α * u * r) - (B / α * y) * (w * r ^ α) := by ring
  have e6 : (B / α * y) * ((α - 1) * u * (u / w) ^ (1 / (α - 1))) = B / α * y * ((α - 1) * u * (u / w) ^ (1 / (α - 1))) := rfl
  linarith

/-- **Upper bound for the Laplace transform** from the growth bound of the counting function. -/
lemma abelian_upper (hsupp : μ (Iio 0) = 0) {α B : ℝ} (hα : 1 < α) (hB : 0 < B) {ε w K : ℝ}
    (hK0 : 0 ≤ K) (hε : 0 < ε) (hw0 : 0 < w) (hw1 : w < 1)
    (hK : ∀ t : ℝ, 0 ≤ t → counting μ t ≤ K * Real.exp ((1 + ε) * B * t ^ (1 / α))) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => Real.exp (-(betaOf α B y) * x)) μ ∧
      laplace μ (betaOf α B y) ≤
        K * Real.exp ((B / α) * y * ((α - 1) * (1 + ε) * ((1 + ε) / w) ^ (1 / (α - 1)))) / (1 - w) := by
  have hβ := betaOf_pos hα hB hy
  have hθ : 0 < 1 - w := by linarith
  refine abelian_bound hsupp hβ hθ (R := K * Real.exp ((B / α) * y * ((α - 1) * (1 + ε) * ((1 + ε) / w) ^ (1 / (α - 1))))) ?_
  intro t ht
  have hl := legendre_y hα hB (u := 1 + ε) (w := w) (by linarith) hw0 hy ht
  have hl2 : (1 + ε) * B * t ^ (1 / α) ≤ (B / α) * y * ((α - 1) * (1 + ε) * ((1 + ε) / w) ^ (1 / (α - 1))) +
      (1 - (1 - w)) * betaOf α B y * t := by
    have e : (1 - (1 - w)) = w := by ring
    rw [e]
    exact hl
  calc counting μ t ≤ K * Real.exp ((1 + ε) * B * t ^ (1 / α)) := hK t ht
    _ ≤ K * Real.exp ((B / α) * y * ((α - 1) * (1 + ε) * ((1 + ε) / w) ^ (1 / (α - 1))) +
          (1 - (1 - w)) * betaOf α B y * t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hl2) hK0
    _ = _ := by rw [Real.exp_add]; ring

/-- Small values of `(1 + e) ((1 + e) / (1 - e))^q` for small `e > 0`. -/
lemma exists_small_factor (q : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ (1 + e) * ((1 + e) / (1 - e)) ^ q ≤ 1 + δ := by
  have hc : ContinuousAt (fun e : ℝ => (1 + e) * ((1 + e) / (1 - e)) ^ q) 0 := by
    refine ContinuousAt.mul (by fun_prop) ?_
    refine ContinuousAt.rpow_const ?_ (Or.inl (by norm_num))
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  obtain ⟨r, hr, hr'⟩ := Metric.continuousAt_iff.1 hc δ hδ
  set e : ℝ := min (r / 2) (1 / 2) with he
  have he0 : 0 < e := lt_min (by positivity) (by norm_num)
  have he1 : e ≤ 1 / 2 := min_le_right _ _
  have her : e ≤ r / 2 := min_le_left _ _
  refine ⟨e, he0, by linarith, ?_⟩
  have hd : dist e 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_pos he0]; linarith
  have h2 := hr' hd
  simp only [Real.dist_eq, add_zero, sub_zero, div_one, one_mul, Real.one_rpow] at h2
  have := (abs_lt.1 h2).2
  linarith

/-- Every `β > 0` is `β(y)` for some `y > 0`. -/
lemma exists_betaOf {α B β : ℝ} (hα : 1 < α) (hB : 0 < B) (hβ : 0 < β) :
    ∃ y : ℝ, 0 < y ∧ betaOf α B y = β := by
  have hα0 : 0 < α := by linarith
  refine ⟨((B / α) / β) ^ (1 / (α - 1)), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  unfold betaOf
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_pos.2 hα).ne', Real.rpow_one]
  field_simp

/-- **The Abelian direction.** If `log μ[0, x] ∼ B x^{1/α}`, then `e^{-β x}` is integrable for every
`β > 0` and `log L(β(y)) ∼ (α - 1) B y / α`. -/
theorem forward_main (hsupp : μ (Iio 0) = 0) {α B : ℝ} (hα : 1 < α) (hB : 0 < B)
    (hx : Tendsto (fun Y : ℝ => Real.log (counting μ (Y ^ α)) / (B * Y)) atTop (𝓝 1)) :
    (∀ β : ℝ, 0 < β → Integrable (fun x : ℝ => Real.exp (-β * x)) μ) ∧
      Tendsto (fun y : ℝ => Real.log (laplace μ (betaOf α B y)) / ((α - 1) * B / α * y))
        atTop (𝓝 1) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hc : 0 < (α - 1) * B / α := by positivity
  set c : ℝ := (α - 1) * B / α with hcdef
  have hint : ∀ β : ℝ, 0 < β → Integrable (fun x : ℝ => Real.exp (-β * x)) μ := by
    intro β hβ
    obtain ⟨K, hK1, hK⟩ := exists_const_bound hα hB (ε := 1) one_pos hx
    obtain ⟨y, hy, hyβ⟩ := exists_betaOf hα hB hβ
    have := (abelian_upper hsupp hα hB (ε := 1) (w := 1 / 2) (K := K) (by linarith) one_pos
      (by norm_num) (by norm_num) hK hy).1
    rwa [hyβ] at this
  refine ⟨hint, tendsto_of_bounds hc fun δ hδ => ?_⟩
  -- lower bound
  set ε₁ : ℝ := min (1 / 2) (δ * c / B) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁1 : ε₁ ≤ 1 / 2 := min_le_left _ _
  have hε₁2 : ε₁ ≤ δ * c / B := min_le_right _ _
  have hlow := ratio_bounds (f := fun Y : ℝ => Real.log (counting μ (Y ^ α))) hB hx hε₁0
  -- upper bound
  obtain ⟨e, he0, he1, hφ⟩ := exists_small_factor (1 / (α - 1)) (show 0 < δ / 2 by positivity)
  obtain ⟨K, hK1, hK⟩ := exists_const_bound hα hB he0 hx
  filter_upwards [hlow, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * (K / e) / (δ * c))]
    with y hy hy0 hy1
  have hβ := betaOf_pos hα hB hy0
  have hβX := betaOf_mul_pow (α := α) (B := B) hα hy0
  have hcy : 0 < c * y := by positivity
  constructor
  · -- lower
    have hF0 : 0 < (1 - ε₁) * (B * y) := by
      have : 0 < 1 - ε₁ := by linarith
      positivity
    have hlogF := hy.1
    have hFpos : 0 < counting μ (y ^ α) := by
      rcases (counting_nonneg (ρ := μ) (y ^ α)).eq_or_lt with h | h
      · exfalso; rw [← h, Real.log_zero] at hlogF; linarith
      · exact h
    have h1 := counting_mul_exp_le hint hβ (Real.rpow_nonneg hy0.le α)
    have h2 : Real.log (counting μ (y ^ α) * Real.exp (-betaOf α B y * y ^ α)) ≤
        Real.log (laplace μ (betaOf α B y)) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_mul hFpos.ne' (Real.exp_pos _).ne', Real.log_exp, neg_mul, hβX] at h2
    have e1 : c * y = B * y - B / α * y := by rw [hcdef]; field_simp
    have e2 : ε₁ * B ≤ δ * c := by
      rw [le_div_iff₀ hB] at hε₁2; exact hε₁2
    nlinarith [mul_le_mul_of_nonneg_right e2 hy0.le]
  · -- upper
    have hlogL : Real.log (laplace μ (betaOf α B y)) ≤ (1 + δ) * (c * y) := by
      rcases (laplace_nonneg μ (betaOf α B y)).eq_or_lt with h | h
      · rw [← h, Real.log_zero]; positivity
      · rw [Real.log_le_iff_le_exp h]
        have hU := (abelian_upper hsupp hα hB (ε := e) (w := 1 - e) (K := K) (by linarith) he0
          (by linarith) (by linarith) hK hy0).2
        rw [show 1 - (1 - e) = e by ring] at hU
        have hE : (B / α) * y * ((α - 1) * (1 + e) * ((1 + e) / (1 - e)) ^ (1 / (α - 1))) =
            c * y * ((1 + e) * ((1 + e) / (1 - e)) ^ (1 / (α - 1))) := by rw [hcdef]; ring
        rw [hE] at hU
        refine hU.trans ?_
        have h3 : Real.exp (c * y * ((1 + e) * ((1 + e) / (1 - e)) ^ (1 / (α - 1)))) ≤
            Real.exp (c * y * (1 + δ / 2)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hφ hcy.le)
        have h4 : K / e ≤ δ / 2 * (c * y) := by
          have := (div_le_iff₀ (by positivity : 0 < δ * c)).1 hy1
          linarith
        have hKe0 : 0 ≤ K / e := by positivity
        calc K * Real.exp (c * y * ((1 + e) * ((1 + e) / (1 - e)) ^ (1 / (α - 1)))) / e
            = (K / e) * Real.exp (c * y * ((1 + e) * ((1 + e) / (1 - e)) ^ (1 / (α - 1)))) := by ring
          _ ≤ (K / e) * Real.exp (c * y * (1 + δ / 2)) := mul_le_mul_of_nonneg_left h3 hKe0
          _ ≤ Real.exp (δ / 2 * (c * y)) * Real.exp (c * y * (1 + δ / 2)) :=
              mul_le_mul (h4.trans (by linarith [Real.add_one_le_exp (δ / 2 * (c * y))])) le_rfl
                (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp ((1 + δ) * (c * y)) := by rw [← Real.exp_add]; congr 1; ring
    exact hlogL




/-- A nonnegative number with positive logarithm is positive. -/
lemma pos_of_log_pos {x : ℝ} (hx : 0 ≤ x) (h : 0 < Real.log x) : 0 < x := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero] at h; exact absurd h (lt_irrefl _)
  · exact h0

omit [IsFiniteMeasureOnCompacts μ] in
/-- **Integrability from the growth of the Laplace transform.** -/
lemma hint_of_growth (hsupp : μ (Iio 0) = 0) {α B : ℝ} (hα : 1 < α) (hB : 0 < B)
    (hy : Tendsto (fun y : ℝ => Real.log (laplace μ (betaOf α B y)) / ((α - 1) * B / α * y))
      atTop (𝓝 1)) :
    ∀ β : ℝ, 0 < β → Integrable (fun x : ℝ => Real.exp (-β * x)) μ := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hc : 0 < (α - 1) * B / α := by positivity
  intro β hβ
  obtain ⟨yβ, hyβ, hyβe⟩ := exists_betaOf hα hB hβ
  have h := ratio_bounds (f := fun y => Real.log (laplace μ (betaOf α B y))) hc hy
    (δ := 1 / 2) (by norm_num)
  obtain ⟨y₀, hy₀1, hy₀2⟩ := (h.and (eventually_ge_atTop yβ)).exists
  have hy₀pos : 0 < y₀ := lt_of_lt_of_le hyβ hy₀2
  have hlog : 0 < Real.log (laplace μ (betaOf α B y₀)) := by
    have h1 := hy₀1.1
    have hcy : 0 < (α - 1) * B / α * y₀ := by positivity
    linarith
  have hne : laplace μ (betaOf α B y₀) ≠ 0 := by
    intro h0; rw [h0, Real.log_zero] at hlog; exact lt_irrefl _ hlog
  have hI : Integrable (fun x : ℝ => Real.exp (-(betaOf α B y₀) * x)) μ := by
    by_contra hni
    exact hne (integral_undef hni)
  have hβle : betaOf α B y₀ ≤ β := by
    rw [← hyβe]; unfold betaOf
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hyβ _)
      (Real.rpow_le_rpow hyβ.le hy₀2 hα1.le)
  refine hI.mono' (by fun_prop : Continuous fun x : ℝ => Real.exp (-β * x)).aestronglyMeasurable ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hsupp] with x hx
  have hx0 : 0 ≤ x := by simpa using hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hmul := mul_le_mul_of_nonneg_right hβle hx0
  exact Real.exp_le_exp.2 (by linarith)

/-- **Upper bound for the counting function** (saddle estimate `F(X) ≤ e^{βX} L(β)`). -/
lemma backward_upper
    (hint : ∀ β : ℝ, 0 < β → Integrable (fun x : ℝ => Real.exp (-β * x)) μ) {α B : ℝ}
    (hα : 1 < α) (hB : 0 < B)
    (hy : Tendsto (fun y : ℝ => Real.log (laplace μ (betaOf α B y)) / ((α - 1) * B / α * y))
      atTop (𝓝 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Y in atTop, Real.log (counting μ (Y ^ α)) ≤ (1 + δ * ((α - 1) / α)) * (B * Y) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hc : 0 < (α - 1) * B / α := by positivity
  have h := ratio_bounds (f := fun y => Real.log (laplace μ (betaOf α B y))) hc hy hδ
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with Y hY hY0
  have hβ := betaOf_pos hα hB hY0
  have hβX := betaOf_mul_pow (α := α) (B := B) hα hY0
  have hq : 0 ≤ (α - 1) / α := div_nonneg hα1.le hα0.le
  have hq' : 0 ≤ 1 + δ * ((α - 1) / α) := add_nonneg zero_le_one (mul_nonneg hδ.le hq)
  by_cases hF : counting μ (Y ^ α) = 0
  · rw [hF, Real.log_zero]; exact mul_nonneg hq' (by positivity)
  · have hFpos : 0 < counting μ (Y ^ α) := lt_of_le_of_ne (counting_nonneg _) (Ne.symm hF)
    have h1 := counting_mul_exp_le hint hβ (Real.rpow_nonneg hY0.le α)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hFpos.ne' (Real.exp_pos _).ne', Real.log_exp, neg_mul, hβX] at h2
    have h3 := hY.2
    have e : (1 + δ * ((α - 1) / α)) * (B * Y) =
        B / α * Y + (1 + δ) * ((α - 1) * B / α * Y) := by field_simp; ring
    rw [e]; linarith

/-- **The three windows at one scale `y`.** -/
lemma lower_at_scale (hsupp : μ (Iio 0) = 0)
    (hint : ∀ β : ℝ, 0 < β → Integrable (fun x : ℝ => Real.exp (-β * x)) μ) {α B : ℝ}
    (hα : 1 < α) (hB : 0 < B) {η δ s s' m y : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hs0 : 0 < s) (hs1 : s < 1) (hs'1 : 1 < s') (hs'2 : s' < 2) (_hm0 : 0 < m)
    (hg₁ : (1 - η) * (s ^ (1 - α) - 1) + (α - 1) * s ≤ α - 1 - m)
    (hg₂ : (1 + η) * (s' ^ (1 - α) - 1) + (α - 1) * s' ≤ α - 1 - m)
    (hδm : 6 * δ * (α - 1) ≤ m) (hy0 : 0 < y) (h4 : 2 * Real.log 4 ≤ B / α * y * m)
    (h1 : (1 - δ) * ((α - 1) * B / α * y) ≤ Real.log (laplace μ (betaOf α B y)))
    (h2 : (1 - δ) * ((α - 1) * B / α * (s * y)) ≤ Real.log (laplace μ (betaOf α B (s * y))) ∧
      Real.log (laplace μ (betaOf α B (s * y))) ≤ (1 + δ) * ((α - 1) * B / α * (s * y)))
    (h3 : (1 - δ) * ((α - 1) * B / α * (s' * y)) ≤ Real.log (laplace μ (betaOf α B (s' * y))) ∧
      Real.log (laplace μ (betaOf α B (s' * y))) ≤ (1 + δ) * ((α - 1) * B / α * (s' * y))) :
    (1 / 2) * Real.exp ((1 - δ) * (α - 1) * (B / α * y) + (1 - η) * (B / α * y)) ≤
      counting μ ((1 + η) * y ^ α) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hs'0 : 0 < s' := by linarith
  set T : ℝ := B / α * y with hT
  have hT0 : 0 < T := by positivity
  have hβ := betaOf_pos hα hB hy0
  have hβX := betaOf_mul_pow (α := α) (B := B) hα hy0
  have hδ1' : 0 < 1 - δ := by linarith
  have hsy : 0 < s * y := by positivity
  have hs'y : 0 < s' * y := by positivity
  have hcy : (α - 1) * B / α * y = (α - 1) * T := by rw [hT]; ring
  have hLy : 0 < laplace μ (betaOf α B y) := by
    refine pos_of_log_pos (laplace_nonneg _ _) ?_
    have : 0 < (1 - δ) * ((α - 1) * T) := by positivity
    rw [hcy] at h1
    linarith
  have hA : Real.exp ((1 - δ) * (α - 1) * T) ≤ laplace μ (betaOf α B y) := by
    calc Real.exp ((1 - δ) * (α - 1) * T) ≤ Real.exp (Real.log (laplace μ (betaOf α B y))) := by
          refine Real.exp_le_exp.2 ?_
          rw [hcy] at h1
          linarith
      _ = _ := Real.exp_log hLy
  have hA₂ : laplace μ (s ^ (1 - α) * betaOf α B y) ≤ Real.exp ((1 + δ) * (α - 1) * s * T) := by
    rw [← betaOf_scale hs0 hy0]
    have e : (α - 1) * B / α * (s * y) = (α - 1) * s * T := by rw [hT]; ring
    have hpos : 0 < laplace μ (betaOf α B (s * y)) := by
      refine pos_of_log_pos (laplace_nonneg _ _) ?_
      have : 0 < (1 - δ) * ((α - 1) * s * T) := by positivity
      have := h2.1
      rw [e] at this
      linarith
    rw [← Real.log_le_iff_le_exp hpos]
    have := h2.2
    rw [e] at this
    linarith
  have hA₁ : laplace μ (s' ^ (1 - α) * betaOf α B y) ≤ Real.exp ((1 + δ) * (α - 1) * s' * T) := by
    rw [← betaOf_scale hs'0 hy0]
    have e : (α - 1) * B / α * (s' * y) = (α - 1) * s' * T := by rw [hT]; ring
    have hpos : 0 < laplace μ (betaOf α B (s' * y)) := by
      refine pos_of_log_pos (laplace_nonneg _ _) ?_
      have : 0 < (1 - δ) * ((α - 1) * s' * T) := by positivity
      have := h3.1
      rw [e] at this
      linarith
    rw [← Real.log_le_iff_le_exp hpos]
    have := h3.2
    rw [e] at this
    linarith
  have hr₂ : 1 ≤ s ^ (1 - α) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs0 hs1.le (by linarith)
  have hr₁0 : 0 < s' ^ (1 - α) := Real.rpow_pos_of_pos hs'0 _
  have hr₁ : s' ^ (1 - α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs'1.le (by linarith)
  have f2 : T * (6 * δ * (α - 1)) ≤ T * m := mul_le_mul_of_nonneg_left hδm hT0.le
  have hδT : 0 ≤ δ * (α - 1) * T := by positivity
  have f4 : 2 * Real.log 4 ≤ T * m := by rw [hT]; linarith
  have h₂ : (s ^ (1 - α) - 1) * ((1 - η) * T) + (1 + δ) * (α - 1) * s * T ≤
      (1 - δ) * (α - 1) * T - Real.log 4 := by
    have f1 : δ * (α - 1) * T * s ≤ δ * (α - 1) * T := mul_le_of_le_one_right hδT hs1.le
    have e := mul_le_mul_of_nonneg_left hg₁ hT0.le
    linarith
  have h₁ : -((1 - s' ^ (1 - α)) * ((1 + η) * T)) + (1 + δ) * (α - 1) * s' * T ≤
      (1 - δ) * (α - 1) * T - Real.log 4 := by
    have f1 : δ * (α - 1) * T * s' ≤ δ * (α - 1) * T * 2 :=
      mul_le_mul_of_nonneg_left hs'2.le hδT
    have e := mul_le_mul_of_nonneg_left hg₂ hT0.le
    linarith
  have hwin := counting_lower_gen hsupp hint hβ hT0 hη0 hη1 hr₂ hr₁0 hr₁ hA hA₂ hA₁ h₂ h₁
  have hX : (1 + η) * T / betaOf α B y = (1 + η) * y ^ α := by
    have hβX' : betaOf α B y * y ^ α = T := hβX
    rw [← hβX']
    have : 0 < y ^ α := Real.rpow_pos_of_pos hy0 _
    field_simp
  rw [hX] at hwin
  exact hwin

/-- Coefficient comparison at the end of the lower bound. -/
lemma coef_ineq {α B ε η δ ρ y : ℝ} (hα : 1 < α) (hB : 0 < B) (hε : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η)
    (hη2 : η ≤ ε * α / 8) (hδ3 : δ * (α - 1) ≤ ε * α / 8) (hρ1 : 1 ≤ ρ)
    (hρ2 : ρ ≤ 1 + 1 / α * η) (hy0 : 0 < y) (h6 : 2 * Real.log 2 / (ε * B) ≤ y) :
    (1 - ε) * (B * (ρ * y)) ≤ -Real.log 2 + (α - η - δ * (α - 1)) * (B / α * y) := by
  have hα0 : 0 < α := by linarith
  have hcoef : (1 - ε / 2) * ρ * α ≤ α - η - δ * (α - 1) := by
    have h1ε : 0 ≤ 1 - ε / 2 := by linarith
    have h1 : ρ * α ≤ α + η := by
      have := mul_le_mul_of_nonneg_right hρ2 hα0.le
      have e : (1 + 1 / α * η) * α = α + η := by field_simp
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h1ε
    have h3 := mul_pos hε hη0
    nlinarith
  have hmain : (1 - ε / 2) * (B * (ρ * y)) ≤ (α - η - δ * (α - 1)) * (B / α * y) := by
    have := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ B / α * y)
    have e : (1 - ε / 2) * ρ * α * (B / α * y) = (1 - ε / 2) * (B * (ρ * y)) := by field_simp
    linarith
  have hlog2 : Real.log 2 ≤ ε / 2 * (B * (ρ * y)) := by
    have h5 := (div_le_iff₀ (by positivity : 0 < ε * B)).1 h6
    have h7 : B * y ≤ B * (ρ * y) := by
      have := mul_le_mul_of_nonneg_left hρ1 (by positivity : 0 ≤ B * y)
      linarith
    have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ ε / 2)
    linarith
  linarith

/-- **Lower bound for the counting function** by the three windows. -/
lemma backward_lower (hsupp : μ (Iio 0) = 0)
    (hint : ∀ β : ℝ, 0 < β → Integrable (fun x : ℝ => Real.exp (-β * x)) μ) {α B : ℝ}
    (hα : 1 < α) (hB : 0 < B)
    (hy : Tendsto (fun y : ℝ => Real.log (laplace μ (betaOf α B y)) / ((α - 1) * B / α * y))
      atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ Y in atTop, (1 - ε) * (B * Y) ≤ Real.log (counting μ (Y ^ α)) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hc : 0 < (α - 1) * B / α := by positivity
  -- the parameters `η`, `s`, `s'`, `δ`
  set η : ℝ := min (1 / 2) (ε * α / 8) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η ≤ ε * α / 8 := min_le_right _ _
  obtain ⟨s, hs0, hs1, hgs⟩ := exists_lt_of_hasDerivAt_pos
    (hasDerivAt_family (α := α) (c := 1 - η))
    (show 0 < (α - 1) * (1 - (1 - η)) by rw [show 1 - (1 - η) = η by ring]; positivity)
  obtain ⟨s', hs'1, hs'2, hgs'⟩ := exists_lt_of_hasDerivAt_neg
    (hasDerivAt_family (α := α) (c := 1 + η))
    (show (α - 1) * (1 - (1 + η)) < 0 by
      rw [show 1 - (1 + η) = -η by ring]; nlinarith)
  simp only [Real.one_rpow, sub_self, mul_zero, zero_add, mul_one] at hgs hgs'
  obtain ⟨m, hm0, hg₁, hg₂⟩ : ∃ m : ℝ, 0 < m ∧
      (1 - η) * (s ^ (1 - α) - 1) + (α - 1) * s ≤ α - 1 - m ∧
      (1 + η) * (s' ^ (1 - α) - 1) + (α - 1) * s' ≤ α - 1 - m := by
    refine ⟨min (α - 1 - ((1 - η) * (s ^ (1 - α) - 1) + (α - 1) * s))
      (α - 1 - ((1 + η) * (s' ^ (1 - α) - 1) + (α - 1) * s')), lt_min (by linarith) (by linarith),
      ?_, ?_⟩
    · linarith [min_le_left (α - 1 - ((1 - η) * (s ^ (1 - α) - 1) + (α - 1) * s))
        (α - 1 - ((1 + η) * (s' ^ (1 - α) - 1) + (α - 1) * s'))]
    · linarith [min_le_right (α - 1 - ((1 - η) * (s ^ (1 - α) - 1) + (α - 1) * s))
        (α - 1 - ((1 + η) * (s' ^ (1 - α) - 1) + (α - 1) * s'))]
  obtain ⟨δ, hδ0, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 6 * δ * (α - 1) ≤ m ∧
      δ * (α - 1) ≤ ε * α / 8 := by
    refine ⟨min (1 / 2) (min (m / (6 * (α - 1))) (ε * α / (8 * (α - 1)))),
      lt_min (by norm_num) (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_⟩
    · have : min (1 / 2) (min (m / (6 * (α - 1))) (ε * α / (8 * (α - 1)))) ≤ m / (6 * (α - 1)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at this; linarith
    · have : min (1 / 2) (min (m / (6 * (α - 1))) (ε * α / (8 * (α - 1)))) ≤ ε * α / (8 * (α - 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this; linarith
  -- eventual bounds
  have E1 := ratio_bounds (f := fun y => Real.log (laplace μ (betaOf α B y))) hc hy hδ0
  have hts : Tendsto (fun y : ℝ => s * y) atTop atTop := tendsto_id.const_mul_atTop hs0
  have hts' : Tendsto (fun y : ℝ => s' * y) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith)
  have E2 := hts.eventually E1
  have E3 := hts'.eventually E1
  have E4 := eventually_ge_atTop (2 * Real.log 4 / (m * (B / α)))
  have E5 := eventually_gt_atTop (0 : ℝ)
  have E6 := eventually_ge_atTop (2 * Real.log 2 / (ε * B))
  set ρ : ℝ := (1 + η) ^ (1 / α) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (by linarith) _
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow (by linarith) (by positivity)
  have hρ2 : ρ ≤ 1 + 1 / α * η :=
    rpow_one_add_le_one_add_mul_self (by linarith) (by positivity)
      (by rw [div_le_one hα0]; linarith)
  have hρα : ρ ^ α = 1 + η := by
    rw [hρ, ← Real.rpow_mul (by linarith), one_div_mul_cancel hα0.ne', Real.rpow_one]
  have key : ∀ᶠ y in atTop, (1 - ε) * (B * (ρ * y)) ≤ Real.log (counting μ ((ρ * y) ^ α)) := by
    filter_upwards [E1, E2, E3, E4, E5, E6] with y h1 h2 h3 h4 h5 h6
    have hwin := lower_at_scale hsupp hint hα hB (m := m) hη0 (by linarith) hδ0 hδ1 hs0 hs1 hs'1 hs'2
      hm0 hg₁ hg₂ hδ2 h5 (by
        have := (div_le_iff₀ (by positivity : 0 < m * (B / α))).1 h4
        linarith) h1.1 h2 h3
    rw [Real.mul_rpow hρ0.le h5.le, hρα]
    have hpos : 0 < counting μ ((1 + η) * y ^ α) := lt_of_lt_of_le (by positivity) hwin
    have hlog := Real.log_le_log (by positivity) hwin
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at hlog
    have hcoef := coef_ineq (δ := δ) hα hB hε hε1 hη0 hη2 hδ3 hρ1 hρ2 h5 h6
    have hA' : (1 - δ) * (α - 1) * (B / α * y) + (1 - η) * (B / α * y) =
        (α - η - δ * (α - 1)) * (B / α * y) := by ring
    rw [hA'] at hlog
    linarith
  have := (tendsto_id.atTop_div_const hρ0).eventually key
  filter_upwards [this] with Y hY
  have e : ρ * (Y / ρ) = Y := by field_simp
  simp only [id] at hY
  rwa [e] at hY

/-- **The Tauberian direction.** -/
theorem backward_main (hsupp : μ (Iio 0) = 0) {α B : ℝ} (hα : 1 < α) (hB : 0 < B)
    (hy : Tendsto (fun y : ℝ => Real.log (laplace μ (betaOf α B y)) / ((α - 1) * B / α * y))
      atTop (𝓝 1)) :
    Tendsto (fun Y : ℝ => Real.log (counting μ (Y ^ α)) / (B * Y)) atTop (𝓝 1) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hint := hint_of_growth hsupp hα hB hy
  refine tendsto_of_bounds hB fun δ hδ => ?_
  have hup := backward_upper hint hα hB hy hδ
  have hlo := backward_lower hsupp hint hα hB hy (ε := min δ 1) (lt_min hδ one_pos) (min_le_right _ _)
  filter_upwards [hup, hlo, eventually_gt_atTop (0 : ℝ)] with Y h1 h2 hY
  have hBY : 0 < B * Y := by positivity
  have hq : (α - 1) / α ≤ 1 := by rw [div_le_one hα0]; linarith
  constructor
  · have h3 := mul_le_mul_of_nonneg_right (show 1 - δ ≤ 1 - min δ 1 by linarith [min_le_left δ 1]) hBY.le
    linarith
  · have h3 := mul_le_mul_of_nonneg_left hq hδ.le
    have h4 := mul_le_mul_of_nonneg_right (show 1 + δ * ((α - 1) / α) ≤ 1 + δ by linarith) hBY.le
    linarith


end Helpers

/-- The constant of the two statements of Kohlbecker's theorem: `(α-1)(B/α)^{α/(α-1)} (α/B)^{1/(α-1)}
= (α-1) B / α`. -/
lemma const_identity {α B : ℝ} (hα : 1 < α) (hB : 0 < B) :
    (α - 1) * (B / α) ^ (α / (α - 1)) * (α / B) ^ (1 / (α - 1)) = (α - 1) * B / α := by
  have hα0 : 0 < α := by linarith
  have hα1 : α - 1 ≠ 0 := (sub_pos.2 hα).ne'
  have hb : 0 < B / α := by positivity
  have h1 : (B / α) ^ (α / (α - 1)) = (B / α) * (B / α) ^ (1 / (α - 1)) := by
    rw [show α / (α - 1) = 1 + 1 / (α - 1) by field_simp; ring, Real.rpow_add hb, Real.rpow_one]
  have h2 : (α / B) ^ (1 / (α - 1)) = ((B / α) ^ (1 / (α - 1)))⁻¹ := by
    rw [← inv_div, Real.inv_rpow hb.le]
  have h3 : 0 < (B / α) ^ (1 / (α - 1)) := Real.rpow_pos_of_pos hb _
  have h3' : (B / α) ^ (1 / (α - 1)) ≠ 0 := h3.ne'
  have hB' : B ≠ 0 := hB.ne'
  have hα' : α ≠ 0 := hα0.ne'
  rw [h1, h2]
  field_simp


/-- **Kohlbecker's Tauberian theorem**: for `μ` supported by `[0, ∞)` and finite on compact sets, `α > 1`
and `B > 0`, `log μ[0, x] ∼ B x^{1/α}` (`x → ∞`) if and only if
`log M(λ) ∼ (α - 1)(B/α)^{α/(α-1)} λ^{1/(α-1)}` (`λ → ∞`). -/
theorem kohlbecker_iff {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ] (hsupp : μ (Iio 0) = 0)
    {α B : ℝ} (hα : 1 < α) (hB : 0 < B) :
    Tendsto (fun x : ℝ => Real.log (counting μ x) / (B * x ^ (1 / α))) atTop (𝓝 1) ↔
      Tendsto (fun lam : ℝ => Real.log (kohlM μ lam) /
        ((α - 1) * (B / α) ^ (α / (α - 1)) * lam ^ (1 / (α - 1)))) atTop (𝓝 1) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hκ : 0 < α / B := by positivity
  have hX : Tendsto (fun x : ℝ => Real.log (counting μ x) / (B * x ^ (1 / α))) atTop (𝓝 1) ↔
      Tendsto (fun Y : ℝ => Real.log (counting μ (Y ^ α)) / (B * Y)) atTop (𝓝 1) := by
    refine (tendsto_reparam (Φ := fun x => Real.log (counting μ x)) (a := α) (κ := 1) (c := B)
      hα0 one_pos).trans (tendsto_congr' (Filter.Eventually.of_forall fun y => ?_))
    simp
  have hL : Tendsto (fun lam : ℝ => Real.log (kohlM μ lam) /
        ((α - 1) * (B / α) ^ (α / (α - 1)) * lam ^ (1 / (α - 1)))) atTop (𝓝 1) ↔
      Tendsto (fun y : ℝ => Real.log (laplace μ (betaOf α B y)) / ((α - 1) * B / α * y))
        atTop (𝓝 1) := by
    refine (tendsto_reparam (Φ := fun lam => Real.log (kohlM μ lam)) (a := α - 1) (κ := α / B)
      (c := (α - 1) * (B / α) ^ (α / (α - 1))) hα1 hκ).trans (tendsto_congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hlam : 0 < α / B * y ^ (α - 1) := by positivity
    have e : 1 / (α / B * y ^ (α - 1)) = betaOf α B y := by
      unfold betaOf
      have : 0 < y ^ (α - 1) := Real.rpow_pos_of_pos hy _
      have h1 : y ^ (α - 1) ≠ 0 := this.ne'
      have hB' : B ≠ 0 := hB.ne'
      have hα' : α ≠ 0 := hα0.ne'
      field_simp
    rw [kohlM_eq_laplace hsupp hlam, e, const_identity hα hB]
  rw [hX, hL]
  constructor
  · intro hx; exact (forward_main hsupp hα hB hx).2
  · intro hy; exact backward_main hsupp hα hB hy

/-- `ingham_log` at `α = 2` follows from `kohlbecker_iff`. -/
theorem ingham_log_of_kohlbecker {ρ : Measure ℝ} [IsFiniteMeasureOnCompacts ρ]
    (hρ : ρ (Iio 0) = 0) {a : ℝ} (ha : 0 < a)
    (hL : Tendsto (fun β : ℝ => β * Real.log (laplace ρ β)) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun X : ℝ => Real.log (counting ρ X) / (2 * Real.sqrt (a * X))) atTop (𝓝 1) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hR : Tendsto (fun lam : ℝ => Real.log (kohlM ρ lam) /
      ((2 - 1) * (2 * Real.sqrt a / 2) ^ ((2 : ℝ) / (2 - 1)) * lam ^ ((1 : ℝ) / (2 - 1))))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun lam : ℝ => lam⁻¹ * Real.log (laplace ρ lam⁻¹) / a) atTop (𝓝 1) := by
      have := (hL.comp tendsto_inv_atTop_nhdsGT_zero).div_const a
      simpa [div_self ha.ne'] using this
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [kohlM_eq_laplace hρ hlam]
    have e1 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
    have e2 : (1 : ℝ) / (2 - 1) = 1 := by norm_num
    have e3 : (2 * Real.sqrt a / 2) = Real.sqrt a := by ring
    rw [e1, e2, e3, Real.rpow_two, Real.sq_sqrt ha.le, Real.rpow_one, one_div,
      show (2 : ℝ) - 1 = 1 by norm_num]
    field_simp
  have h := (kohlbecker_iff hρ (α := 2) (B := 2 * Real.sqrt a) (by norm_num) (by positivity)).2 hR
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.sqrt_mul ha.le x, Real.sqrt_eq_rpow x]
  congr 1
  ring

open Lightlike.Asymptotics.FreeBosonGrowth in
/-- **Non-vacuity of the left side of `kohlbecker_iff`.** -/
theorem partition_counting_growth :
    Tendsto (fun x : ℝ => Real.log (counting partitionMeasure x) /
      (Real.pi * Real.sqrt (2 / 3) * x ^ (1 / (2 : ℝ)))) atTop (𝓝 1) := by
  refine free_boson_growth.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have h : 2 * Real.sqrt (Real.pi ^ 2 / 6) = Real.pi * Real.sqrt (2 / 3) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have e : 2 * Real.sqrt (Real.pi ^ 2 / 6 * x) = Real.pi * Real.sqrt (2 / 3) * x ^ (1 / (2 : ℝ)) := by
    rw [Real.sqrt_mul (by positivity) x, ← Real.sqrt_eq_rpow x, ← h]
    ring
  rw [e]


end Lightlike.Tauberian
