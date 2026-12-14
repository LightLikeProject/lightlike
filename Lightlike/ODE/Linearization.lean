import Lightlike.ODE.LinearizedStability
import Lightlike.ODE.OpenDomain
import Lightlike.PlanarDynamics.OmegaLimit
import Lightlike.ODE.CommutingRectangle

/-!
# Linearized stability: the nonlinear theorems

For `ẋ = f(x)` with `f : ℝⁿ → ℝⁿ` of class C¹ and `f x₀ = 0`, if every eigenvalue of `Df(x₀)` has negative real part,
then `x₀` is exponentially stable, hence asymptotically stable (`isExponentiallyStable_of_re_neg`; Teschl,
*Ordinary Differential Equations and Dynamical Systems*, Theorem 6.10).

The proof compares a solution near `x₀` with the linear flow `e^{tD}`, `D = Df(x₀)`, on a time window of length `T`
(`norm_sub_exp_le`): near `x₀`, `f x = D (x − x₀) + r(x)` with `‖r(x)‖ ≤ ε ‖x − x₀‖`, so the difference grows at most
like `ε ‖x(0) − x₀‖ T e^{‖D‖ T} e^{(‖D‖+1) T}` (Gronwall). With `‖e^{TD}‖ ≤ 1/4` (`norm_exp_le_of_re_neg`) and `ε` small,
the time-`T` step halves the distance to `x₀`; iterating gives the exponential bound. Solutions exist for all time
because a solution of a cut-off field cannot leave the ball where the cut-off field equals `f`.
-/

open Set Filter Topology Metric

namespace Lightlike.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Bootstrap**: if `u` starts below `r` and, whenever it stays below `r` on `[0, t)`, is below `r` at `t`, then it
stays below `r` on `[0, ∞)`. -/
lemma lt_of_bootstrap {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) {r : ℝ}
    (hboot : ∀ t, 0 ≤ t → (∀ s ∈ Ico 0 t, u s < r) → u t < r) {t : ℝ} (ht : 0 ≤ t) : u t < r := by
  by_contra hlt
  push Not at hlt
  set T := Icc 0 t ∩ u ⁻¹' Ici r
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset
    ((hu.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have hTne : T.Nonempty := ⟨t, ⟨le_rfl.trans' ht, le_rfl⟩, hlt⟩
  set τ := sInf T
  have hτ : τ ∈ T := hTc.sInf_mem hTne
  have hbelow : ∀ s ∈ Ico 0 τ, u s < r := fun s hs => by
    by_contra h
    push Not at h
    exact absurd (csInf_le hTc.bddBelow ⟨⟨hs.1, hs.2.le.trans hτ.1.2⟩, h⟩) (not_le.2 hs.2)
  have := hboot τ hτ.1.1 hbelow
  exact absurd hτ.2 (not_le.2 this)

/-- **Gronwall while near**: if `‖y'‖ ≤ K ‖y‖` wherever `‖y‖ < ρ`, and `‖y a‖ e^{K (b − a)} < ρ`, then
`‖y t‖ ≤ ‖y a‖ e^{K (t − a)}` on `[a, b]`. -/
lemma norm_le_of_deriv_le_near {y y' : ℝ → E} {a b K ρ : ℝ} (hK : 0 ≤ K)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t)
    (hbd : ∀ t ∈ Icc a b, ‖y t‖ < ρ → ‖y' t‖ ≤ K * ‖y t‖)
    (h0 : ‖y a‖ * Real.exp (K * (b - a)) < ρ) :
    ∀ t ∈ Icc a b, ‖y t‖ ≤ ‖y a‖ * Real.exp (K * (t - a)) := by
  have hcont : ContinuousOn y (Icc a b) := fun s hs => (hy s hs).continuousWithinAt
  -- the derivative within `Ici s` on `[a, c)`, `c ≤ b`
  have hder : ∀ c ≤ b, ∀ s ∈ Ico a c, HasDerivWithinAt y (y' s) (Ici s) s := fun c hc s hs =>
    (hy s ⟨hs.1, hs.2.le.trans hc⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2.trans_le hc⟩)
        fun u hu => ⟨hs.1.trans hu.1, hu.2⟩)
  have hexp : ∀ t ∈ Icc a b, ‖y a‖ * Real.exp (K * (t - a)) ≤ ‖y a‖ * Real.exp (K * (b - a)) :=
    fun t ht => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK))
      (norm_nonneg _)
  -- the solution stays in `B(0, ρ)`
  have hin : ∀ t ∈ Icc a b, ‖y t‖ < ρ := by
    intro t ht
    by_contra hlt
    push Not at hlt
    set T := Icc a t ∩ (fun s => ‖y s‖) ⁻¹' Ici ρ
    have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset
      ((continuous_norm.comp_continuousOn (hcont.mono (Icc_subset_Icc le_rfl ht.2))).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici) inter_subset_left
    have hTne : T.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hlt⟩
    set τ := sInf T
    have hτ : τ ∈ T := hTc.sInf_mem hTne
    have hτb : τ ≤ b := hτ.1.2.trans ht.2
    have hbelow : ∀ s ∈ Ico a τ, ‖y s‖ < ρ := fun s hs => by
      by_contra h
      push Not at h
      exact absurd (csInf_le hTc.bddBelow ⟨⟨hs.1, hs.2.le.trans hτ.1.2⟩, h⟩) (not_le.2 hs.2)
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le (hcont.mono (Icc_subset_Icc le_rfl hτb))
      (hder τ hτb) le_rfl (fun s hs => by
        rw [add_zero]; exact hbd s ⟨hs.1, hs.2.le.trans hτb⟩ (hbelow s hs)) τ ⟨hτ.1.1, le_rfl⟩
    rw [gronwallBound_ε0] at hg
    have := hτ.2
    simp only [mem_preimage, mem_Ici] at this
    linarith [hexp τ ⟨hτ.1.1, hτb⟩]
  intro t ht
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont (hder b le_rfl) le_rfl
    (fun s hs => by rw [add_zero]; exact hbd s ⟨hs.1, hs.2.le⟩ (hin s ⟨hs.1, hs.2.le⟩)) t ht
  rwa [gronwallBound_ε0] at hg

/-- **Comparison with the linear flow.** Let `‖f x − D (x − x₀)‖ ≤ ε ‖x − x₀‖` on `B(x₀, ρ)`, `0 ≤ ε ≤ 1`, and let `γ`
solve `ẋ = f(x)` on `[a, b]` with `‖γ a − x₀‖ e^{(‖D‖+1)(b − a)} < ρ`. Then on `[a, b]`,
`‖γ t − x₀‖ ≤ ‖γ a − x₀‖ e^{(‖D‖+1)(t − a)}`, and
`‖γ b − x₀ − e^{(b−a) D} (γ a − x₀)‖ ≤ ε ‖γ a − x₀‖ e^{(‖D‖+1)(b − a)} (b − a) e^{‖D‖ (b − a)}`. -/
theorem norm_sub_exp_le [CompleteSpace E] {f : E → E} {D : E →L[ℝ] E} {x₀ : E} {ε ρ a b : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hab : a ≤ b) (hr : ∀ x, ‖x - x₀‖ < ρ → ‖f x - D (x - x₀)‖ ≤ ε * ‖x - x₀‖) {γ : ℝ → E}
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (f (γ t)) (Icc a b) t)
    (h0 : ‖γ a - x₀‖ * Real.exp ((‖D‖ + 1) * (b - a)) < ρ) :
    (∀ t ∈ Icc a b, ‖γ t - x₀‖ ≤ ‖γ a - x₀‖ * Real.exp ((‖D‖ + 1) * (t - a))) ∧
    ‖γ b - x₀ - NormedSpace.exp ((b - a) • D) (γ a - x₀)‖ ≤
      ε * (‖γ a - x₀‖ * Real.exp ((‖D‖ + 1) * (b - a))) * (b - a) * Real.exp (‖D‖ * (b - a)) := by
  set y : ℝ → E := fun t => γ t - x₀
  have hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (f (γ t)) (Icc a b) t := fun t ht => by
    simpa [y] using (hγ t ht).sub_const x₀
  have hfy : ∀ t, ‖y t‖ < ρ → ‖f (γ t)‖ ≤ (‖D‖ + 1) * ‖y t‖ := fun t ht => by
    have h1 := hr (γ t) ht
    have h2 := D.le_opNorm (y t)
    calc ‖f (γ t)‖ ≤ ‖f (γ t) - D (y t)‖ + ‖D (y t)‖ := by
          have := norm_add_le (f (γ t) - D (y t)) (D (y t)); rwa [sub_add_cancel] at this
      _ ≤ ε * ‖y t‖ + ‖D‖ * ‖y t‖ := add_le_add h1 h2
      _ ≤ (‖D‖ + 1) * ‖y t‖ := by nlinarith [norm_nonneg (y t)]
  have hgrow := norm_le_of_deriv_le_near (by positivity) hy (fun t _ ht => hfy t ht) h0
  refine ⟨hgrow, ?_⟩
  -- the difference with the linear flow
  set M := ‖γ a - x₀‖ * Real.exp ((‖D‖ + 1) * (b - a))
  set z : ℝ → E := fun t => NormedSpace.exp ((t - a) • D) (y a)
  have hz : ∀ t, HasDerivAt z (D (z t)) t := by
    intro t
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) D (t - a)).comp_sub_const t a
    have h2 := (ContinuousLinearMap.apply ℝ E (y a)).hasFDerivAt.comp_hasDerivAt t h1
    exact h2
  set w : ℝ → E := fun t => y t - z t
  have hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (D (w t) + (f (γ t) - D (y t))) (Icc a b) t := fun t ht => by
    have := (hy t ht).sub (hz t).hasDerivWithinAt
    convert this using 1
    simp only [w, map_sub]; abel
  have hw0 : ‖w a‖ ≤ 0 := by simp [w, z, y]
  have hbd : ∀ t ∈ Icc a b, ‖D (w t) + (f (γ t) - D (y t))‖ ≤ ‖D‖ * ‖w t‖ + ε * M := by
    intro t ht
    have hyt := hgrow t ht
    have hyt' : ‖y t‖ ≤ M := hyt.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity))) (norm_nonneg _))
    have hρ : ‖y t‖ < ρ := lt_of_le_of_lt hyt' h0
    calc ‖D (w t) + (f (γ t) - D (y t))‖ ≤ ‖D (w t)‖ + ‖f (γ t) - D (y t)‖ := norm_add_le _ _
      _ ≤ ‖D‖ * ‖w t‖ + ε * ‖y t‖ := add_le_add (D.le_opNorm _) (hr (γ t) hρ)
      _ ≤ ‖D‖ * ‖w t‖ + ε * M := by nlinarith
  have hcmp := norm_le_gronwallBound_Icc hw hw0 hbd b ⟨hab, le_rfl⟩
  have hgb := gronwallBound_zero_le (ε := ε * M) (x := b - a) (norm_nonneg D) (mul_nonneg hε (by positivity))
  have : w b = γ b - x₀ - NormedSpace.exp ((b - a) • D) (γ a - x₀) := rfl
  rw [← this]
  linarith

/-! ### Exponential stability -/

section Main

variable {n : ℕ}

lemma matCLM_toMatrix' (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    matCLM (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) = L := by
  ext v i
  simp [matCLM, Matrix.toLin'_toMatrix']

/-- Near an equilibrium a differentiable field is its linear part up to `ε ‖x − x₀‖`. -/
lemma exists_remainder_le {f : (Fin n → ℝ) → Fin n → ℝ} {x₀ : Fin n → ℝ} (hf : DifferentiableAt ℝ f x₀)
    (h0 : f x₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ x, ‖x - x₀‖ < ρ → ‖f x - fderiv ℝ f x₀ (x - x₀)‖ ≤ ε * ‖x - x₀‖ := by
  have := hf.hasFDerivAt.isLittleO.def hε
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 this
  exact ⟨ρ, hρ, fun x hx => by simpa [h0] using h (by rwa [dist_eq_norm])⟩

/-- `(1/2)^k ≤ 2 e^{−(log 2 / T) t}` when `t < (k + 1) T`. -/
lemma half_pow_le {T t : ℝ} (hT : 0 < T) {k : ℕ} (hk : t < (k + 1) * T) :
    (1 / 2 : ℝ) ^ k ≤ 2 * Real.exp (-(Real.log 2 / T) * t) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (1 / 2 : ℝ) ^ k = Real.exp (-(k * Real.log 2)) := by
    rw [show -((k : ℝ) * Real.log 2) = k * (-Real.log 2) by ring, Real.exp_nat_mul, Real.exp_neg,
      Real.exp_log (by norm_num), one_div]
  have h2 : (2 : ℝ) * Real.exp (-(Real.log 2 / T) * t) = Real.exp (Real.log 2 + -(Real.log 2 / T) * t) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]
  rw [h1, h2, Real.exp_le_exp]
  have : t / T < k + 1 := by rw [div_lt_iff₀ hT]; linarith
  have h3 : -(Real.log 2 / T) * t = -(t / T) * Real.log 2 := by field_simp
  rw [h3]
  nlinarith

/-- **Linearized stability (Teschl, Theorem 6.10).** For `f : ℝⁿ → ℝⁿ` of class C¹ with `f x₀ = 0`, if every complex
eigenvalue of `Df(x₀)` has negative real part, then `x₀` is exponentially stable: there are `δ, C, α > 0` such that
from every point within `δ` of `x₀` a solution exists on `[0, ∞)`, and every solution starting within `δ` satisfies
`‖x(t) − x₀‖ ≤ C e^{−α t} ‖x(0) − x₀‖`; in particular `x₀` is asymptotically stable. -/
theorem isExponentiallyStable_of_re_neg {f : (Fin n → ℝ) → Fin n → ℝ} {x₀ : Fin n → ℝ} (hf : ContDiff ℝ 1 f)
    (h0 : f x₀ = 0)
    (hre : ∀ μ, IsComplexEigenvalue (LinearMap.toMatrix' (fderiv ℝ f x₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) μ →
      μ.re < 0) :
    IsExponentiallyStable f x₀ ∧ IsAsymptoticallyStable f x₀ := by
  set D := fderiv ℝ f x₀
  obtain ⟨C, hC, α, hα, hdecay⟩ := norm_exp_le_of_re_neg _ hre
  rw [matCLM_toMatrix'] at hdecay
  -- a time `T` with `C e^{−α T} ≤ 1/4`
  set T := max 1 (Real.log (4 * C) / α)
  have hT : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCT : C * Real.exp (-α * T) ≤ 1 / 4 := by
    have h1 : Real.log (4 * C) ≤ α * T := by
      have := le_max_right 1 (Real.log (4 * C) / α)
      rw [div_le_iff₀ hα] at this; linarith
    have h2 : Real.exp (-α * T) ≤ Real.exp (-Real.log (4 * C)) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity)] at h2
    calc C * Real.exp (-α * T) ≤ C * (4 * C)⁻¹ := mul_le_mul_of_nonneg_left h2 hC.le
      _ = 1 / 4 := by field_simp
  set K₁ := ‖D‖ + 1
  set Φ := T * Real.exp (‖D‖ * T) * Real.exp (K₁ * T)
  have hΦ : 0 < Φ := by positivity
  set ε := min 1 (1 / (4 * Φ))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεΦ : ε * Φ ≤ 1 / 4 := by
    have := min_le_right 1 (1 / (4 * Φ))
    calc ε * Φ ≤ 1 / (4 * Φ) * Φ := mul_le_mul_of_nonneg_right this hΦ.le
      _ = 1 / 4 := by field_simp
  obtain ⟨ρ, hρ, hr⟩ := exists_remainder_le (hf.differentiable one_ne_zero x₀) h0 hε
  set eK := Real.exp (K₁ * T)
  have heK : 0 < eK := Real.exp_pos _
  set δ := ρ / (4 * eK)
  have hδ : 0 < δ := by positivity
  have hδρ : δ * eK = ρ / 4 := by simp only [δ]; field_simp
  -- one step of length at most `T`
  have hstep : ∀ (γ : ℝ → Fin n → ℝ) (a b : ℝ), a ≤ b → b ≤ a + T →
      (∀ t ∈ Icc a b, HasDerivWithinAt γ (f (γ t)) (Icc a b) t) → ‖γ a - x₀‖ ≤ δ →
      (∀ t ∈ Icc a b, ‖γ t - x₀‖ ≤ ‖γ a - x₀‖ * eK) ∧ (b = a + T → ‖γ b - x₀‖ ≤ ‖γ a - x₀‖ / 2) := by
    intro γ a b hab hbT hγ hδa
    have hexp : Real.exp (K₁ * (b - a)) ≤ eK := Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h0' : ‖γ a - x₀‖ * Real.exp (K₁ * (b - a)) < ρ := by
      calc ‖γ a - x₀‖ * Real.exp (K₁ * (b - a)) ≤ δ * eK :=
            mul_le_mul hδa hexp (Real.exp_pos _).le hδ.le
        _ = ρ / 4 := hδρ
        _ < ρ := by linarith
    obtain ⟨hgrow, hcmp⟩ := norm_sub_exp_le hε.le hε1 hab hr hγ h0'
    refine ⟨fun t ht => (hgrow t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity))) (norm_nonneg _)), fun hb => ?_⟩
    subst hb
    simp only [add_sub_cancel_left] at hcmp
    have hlin : ‖NormedSpace.exp (T • D) (γ a - x₀)‖ ≤ ‖γ a - x₀‖ / 4 := by
      have := ((NormedSpace.exp (T • D)).le_opNorm (γ a - x₀)).trans
        (mul_le_mul_of_nonneg_right (hdecay T hT.le) (norm_nonneg _))
      nlinarith [norm_nonneg (γ a - x₀)]
    have hrest : ε * (‖γ a - x₀‖ * eK) * T * Real.exp (‖D‖ * T) ≤ ‖γ a - x₀‖ / 4 := by
      have : ε * (‖γ a - x₀‖ * eK) * T * Real.exp (‖D‖ * T) = (ε * Φ) * ‖γ a - x₀‖ := by
        simp only [Φ, eK]; ring
      rw [this]; nlinarith [norm_nonneg (γ a - x₀)]
    have hsplit : γ (a + T) - x₀ = (γ (a + T) - x₀ - NormedSpace.exp (T • D) (γ a - x₀)) +
        NormedSpace.exp (T • D) (γ a - x₀) := by abel
    calc ‖γ (a + T) - x₀‖ ≤ ‖γ (a + T) - x₀ - NormedSpace.exp (T • D) (γ a - x₀)‖ +
          ‖NormedSpace.exp (T • D) (γ a - x₀)‖ := by
            conv_lhs => rw [hsplit]
            exact norm_add_le _ _
      _ ≤ ‖γ a - x₀‖ / 4 + ‖γ a - x₀‖ / 4 := add_le_add (hcmp.trans hrest) hlin
      _ = ‖γ a - x₀‖ / 2 := by ring
  -- the exponential bound for every solution on `[0, S]`
  set C' := 2 * eK
  set α' := Real.log 2 / T
  have hbound : ∀ (γ : ℝ → Fin n → ℝ) (S : ℝ), dist (γ 0) x₀ < δ →
      (∀ t ∈ Icc 0 S, HasDerivWithinAt γ (f (γ t)) (Icc 0 S) t) →
      ∀ t ∈ Icc 0 S, dist (γ t) x₀ ≤ C' * Real.exp (-α' * t) * dist (γ 0) x₀ := by
    intro γ S hγ0 hγ t ht
    rw [dist_eq_norm] at hγ0 ⊢
    rw [dist_eq_norm]
    have hsub : ∀ a b, 0 ≤ a → b ≤ S → a ≤ b →
        ∀ s ∈ Icc a b, HasDerivWithinAt γ (f (γ s)) (Icc a b) s := fun a b ha hb hab s hs =>
      (hγ s ⟨ha.trans hs.1, hs.2.trans hb⟩).mono (Icc_subset_Icc ha hb)
    have hiter : ∀ k : ℕ, (k : ℝ) * T ≤ S → ‖γ (k * T) - x₀‖ ≤ (1 / 2) ^ k * ‖γ 0 - x₀‖ := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        push_cast at hk ⊢
        have hkT : (k : ℝ) * T ≤ S := by nlinarith
        have ih' := ih hkT
        have hδk : ‖γ (k * T) - x₀‖ ≤ δ := ih'.trans (by
          have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith [norm_nonneg (γ 0 - x₀)])
        have := (hstep γ (k * T) (k * T + T) (by linarith) le_rfl
          (hsub _ _ (by positivity) (by linarith) (by linarith)) hδk).2 rfl
        rw [show ((k : ℝ) + 1) * T = k * T + T by ring, pow_succ]
        calc ‖γ (k * T + T) - x₀‖ ≤ ‖γ (k * T) - x₀‖ / 2 := this
          _ ≤ (1 / 2) ^ k * ‖γ 0 - x₀‖ / 2 := by linarith
          _ = (1 / 2) ^ k * (1 / 2) * ‖γ 0 - x₀‖ := by ring
    set k := ⌊t / T⌋₊
    have hk1 : (k : ℝ) * T ≤ t := by
      have := Nat.floor_le (div_nonneg ht.1 hT.le)
      rwa [le_div_iff₀ hT] at this
    have hk2 : t < (k + 1) * T := by
      have := Nat.lt_floor_add_one (t / T)
      rwa [div_lt_iff₀ hT] at this
    have hkS : (k : ℝ) * T ≤ S := hk1.trans ht.2
    have hik := hiter k hkS
    have hδk : ‖γ (k * T) - x₀‖ ≤ δ := hik.trans (by
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [norm_nonneg (γ 0 - x₀)])
    have hst := (hstep γ (k * T) t hk1 (by linarith) (hsub _ _ (by positivity) ht.2 hk1) hδk).1 t ⟨hk1, le_rfl⟩
    have hpow := half_pow_le hT hk2
    calc ‖γ t - x₀‖ ≤ ‖γ (k * T) - x₀‖ * eK := hst
      _ ≤ (1 / 2) ^ k * ‖γ 0 - x₀‖ * eK := mul_le_mul_of_nonneg_right hik heK.le
      _ ≤ 2 * Real.exp (-α' * t) * ‖γ 0 - x₀‖ * eK := by
          have := norm_nonneg (γ 0 - x₀)
          have := mul_le_mul_of_nonneg_right hpow this
          nlinarith
      _ = C' * Real.exp (-α' * t) * ‖γ 0 - x₀‖ := by simp only [C']; ring
  have hexp : IsExponentiallyStable f x₀ := by
    refine ⟨δ, hδ, C', by positivity, α', by positivity, fun y hy => ?_, hbound⟩
    -- a solution of a cut-off field, which never leaves the ball where it equals `f`
    obtain ⟨g, Kg, Lg, hK, hL, hgf⟩ := PlanarDynamics.exists_cutoff hf (‖x₀‖ + ρ)
    obtain ⟨η, hη0, hηg⟩ := PlanarDynamics.exists_global_solution hK hL y
    have hgf' : ∀ x, ‖x - x₀‖ < ρ → g x = f x := fun x hx => hgf x (mem_closedBall_zero_iff.2
      (by linarith [norm_le_insert' x x₀, norm_sub_rev x x₀]))
    have hc : ContinuousOn (fun t => ‖η t - x₀‖) (Ici 0) := fun t _ =>
      ((hηg t).continuousAt.sub continuousAt_const).norm.continuousWithinAt
    have hρ2 : C' * dist y x₀ < ρ / 2 := by
      have : C' * δ = ρ / 2 := by simp only [C', δ]; field_simp; ring
      rw [← this]; exact mul_lt_mul_of_pos_left hy (by positivity)
    have hin : ∀ t, 0 ≤ t → ‖η t - x₀‖ < ρ / 2 := by
      intro t ht
      refine lt_of_bootstrap hc (fun t ht hb => ?_) ht
      -- on `[0, t')`, `t' < t`, the solution is a solution of `f` and satisfies the bound
      have hle : ∀ t' ∈ Ico 0 t, ‖η t' - x₀‖ ≤ C' * dist y x₀ := by
        intro t' ht'
        have hsol : ∀ s ∈ Icc 0 t', HasDerivWithinAt η (f (η s)) (Icc 0 t') s := fun s hs => by
          rw [← hgf' _ (by linarith [hb s ⟨hs.1, hs.2.trans_lt ht'.2⟩])]
          exact (hηg s).hasDerivWithinAt
        have := hbound η t' (by rw [hη0]; exact hy) hsol t' ⟨ht'.1, le_rfl⟩
        rw [dist_eq_norm, hη0] at this
        have h1 : Real.exp (-α' * t') ≤ 1 := Real.exp_le_one_iff.2 (by
          have : 0 ≤ α' := by positivity
          nlinarith [ht'.1])
        calc ‖η t' - x₀‖ ≤ C' * Real.exp (-α' * t') * dist y x₀ := this
          _ ≤ C' * 1 * dist y x₀ := by
              have := dist_nonneg (x := y) (y := x₀)
              have : 0 ≤ C' := by positivity
              have := mul_le_mul_of_nonneg_left h1 this
              nlinarith
          _ = C' * dist y x₀ := by ring
      rcases eq_or_lt_of_le ht with h | h
      · subst h; rw [hη0, ← dist_eq_norm]
        have : dist y x₀ ≤ C' * dist y x₀ := by
          have := dist_nonneg (x := y) (y := x₀)
          have : 1 ≤ C' := by
            have : 1 ≤ eK := Real.one_le_exp (by positivity)
            simp only [C']; linarith
          nlinarith
        linarith
      · have hlim : ‖η t - x₀‖ ≤ C' * dist y x₀ := by
          refine le_of_tendsto (((hηg t).continuousAt.sub continuousAt_const).norm.tendsto.mono_left
            (nhdsWithin_le_nhds (s := Iio t))) ?_
          filter_upwards [Ioo_mem_nhdsLT h] with s hs
          exact hle s ⟨hs.1.le, hs.2⟩
        linarith
    refine ⟨η, hη0, fun t ht => ?_⟩
    rw [← hgf' _ (by linarith [hin t ht])]
    exact (hηg t).hasDerivWithinAt
  exact ⟨hexp, hexp.isAsymptoticallyStable⟩

end Main

section OpenDomain

open Metric

variable {n : ℕ}

/-- **Linearized stability on an open set (Teschl, Theorem 6.10).** For `f` of class `C¹` on an open set `U ∋ x₀`
with `f x₀ = 0`, if every complex eigenvalue of `Df(x₀)` has negative real part, then `x₀` is exponentially stable,
and in particular asymptotically stable. The values of `f` outside `U` play no role. -/
theorem isExponentiallyStable_of_re_neg_of_contDiffOn {f : (Fin n → ℝ) → Fin n → ℝ} {x₀ : Fin n → ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ 1 f U) (h0 : f x₀ = 0)
    (hre : ∀ μ, IsComplexEigenvalue (LinearMap.toMatrix' (fderiv ℝ f x₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) μ →
      μ.re < 0) :
    IsExponentiallyStable f x₀ ∧ IsAsymptoticallyStable f x₀ := by
  obtain ⟨g, hg, r, hr, hfg⟩ := exists_contDiff_eventuallyEq hU hx₀ hf
  have hev : g =ᶠ[𝓝 x₀] f := Filter.eventuallyEq_of_mem (ball_mem_nhds x₀ hr) fun x hx => (hfg hx).symm
  have hD : fderiv ℝ g x₀ = fderiv ℝ f x₀ := hev.fderiv_eq
  have hg0 : g x₀ = 0 := by rw [← hfg (mem_ball_self hr), h0]
  have hexp := (isExponentiallyStable_of_re_neg hg hg0 (by rw [hD]; exact hre)).1
  have hf' := hexp.of_eqOn_ball hr hfg
  exact ⟨hf', hf'.isAsymptoticallyStable⟩

end OpenDomain

end Lightlike.ODE
