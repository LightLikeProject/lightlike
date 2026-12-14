import Lightlike.ODE.StableManifold.Hyperbolic

/-!
# Exponential decay on the local unstable and stable manifolds

The Lyapunov–Perron solution `y = lpSol ξ` of `ẏ = S y + G(y)` decays exponentially backward in time:
`‖y(τ)‖ ≤ C e^{βτ} ‖P_u ξ‖` for `τ ≤ 0` (`norm_lpSol_le_exp_Pu`), for every rate `0 ≤ β` with `2Kε < α − β`, where
`ε` is the Lipschitz constant of `G` and `(K, α)` the constants of the exponential dichotomy.

The proof does not need an a priori weighted bound. Writing `m(τ) = ‖y(τ)‖`, the integral equation
`y = e^{τS} P_u ξ − J_u(G ∘ y) + J_s(G ∘ y)` and the kernel bounds give, for `m ≤ c₀ + c₁ e^{βs}` on `s ≤ 0`,
`m(τ) ≤ q c₀ + (K ‖ξ‖ + θ c₁) e^{βτ}` with `q = 2Kε/α` and `θ = 2Kε/(α − β)` (`norm_lpSol_le_step`). Starting from
`m ≤ ‖y‖` (`c₀ = ‖y‖`, `c₁ = 0`) and iterating `n` times gives `m(τ) ≤ qⁿ ‖y‖ + K ‖ξ‖/(1 − θ) · e^{βτ}`
(`norm_lpSol_le_pow`), and `qⁿ → 0` (`q ≤ θ < 1`) gives the claim (`norm_lpSol_le_exp`).

A backward orbit staying in the ball of the cut-off is a bounded solution of the cut-off equation, hence is `lpSol`
(`IsBackwardOrbitIn.eq_lpSol`), so it decays at the same rate. The local unstable manifold of
`exists_local_unstable_graph`, rebuilt with the cut-off level `ε = (α − β)/(4(K + 1))`, carries this decay
(`exists_local_unstable_graph_decay`, `exists_backward_decay`); time reversal gives forward decay on the local stable
manifold (`exists_local_stable_graph_decay`, `exists_forward_decay`); for a hyperbolic matrix
(`hyperbolic_local_manifolds_decay`) both hold for every rate `0 < β < α`, `α` the rate of the dichotomy.

## References

* `teschl-2012`: G. Teschl, Ordinary Differential Equations and Dynamical Systems, AMS GSM 140 (2012),
  Theorem 9.4, estimate (9.21): `|Φ(t, x) − x₀| ≤ C e^{∓tα}` for `±t ≥ 0` on `M^±`.
-/

namespace Lightlike.ODE

open MeasureTheory Set Filter Topology NormedSpace BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {S : E →L[ℝ] E}

namespace ExpDichotomy

variable {D : ExpDichotomy S} {g : ℝ → E}

/-- **The stable integral against an exponential weight.** If `‖g(s)‖ ≤ b₀ + b₁ e^{βs}` for `s ≤ 0`, then for `τ ≤ 0`
`‖J_s g τ‖ ≤ K b₀/α + K b₁ e^{βτ}/(α + β)`. -/
theorem norm_Js_le_exp {b₀ b₁ β : ℝ} (hβ : 0 ≤ β)
    (hb : ∀ s, s ≤ 0 → ‖g s‖ ≤ b₀ + b₁ * Real.exp (β * s)) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖D.Js g τ‖ ≤ D.K * b₀ / D.α + D.K * b₁ * Real.exp (β * τ) / (D.α + β) := by
  have hα := D.hα
  have hK := D.hK
  have hαβ : 0 < D.α + β := by linarith
  have hf1 : IntegrableOn (fun s => D.K * b₀ * Real.exp (-D.α * τ) * Real.exp (D.α * s)) (Iic τ) :=
    (integrableOn_exp_mul_Iic hα τ).const_mul _
  have hf2 : IntegrableOn (fun s => D.K * b₁ * Real.exp (-D.α * τ) * Real.exp ((D.α + β) * s)) (Iic τ) :=
    (integrableOn_exp_mul_Iic hαβ τ).const_mul _
  have hf : IntegrableOn (fun s => D.K * b₀ * Real.exp (-D.α * τ) * Real.exp (D.α * s) +
      D.K * b₁ * Real.exp (-D.α * τ) * Real.exp ((D.α + β) * s)) (Iic τ) := hf1.add hf2
  unfold Js
  refine (norm_integral_le_of_norm_le hf (ae_restrict_of_forall_mem measurableSet_Iic fun s hs => ?_)).trans
    (le_of_eq ?_)
  · have h1 := D.norm_kernel_s_le hs (g s)
    have h2 : D.K * Real.exp (-D.α * (τ - s)) * ‖g s‖ ≤
        D.K * Real.exp (-D.α * (τ - s)) * (b₀ + b₁ * Real.exp (β * s)) :=
      mul_le_mul_of_nonneg_left (hb s (hs.trans hτ)) (by positivity)
    have e1 : Real.exp (-D.α * (τ - s)) = Real.exp (-D.α * τ) * Real.exp (D.α * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp ((D.α + β) * s) = Real.exp (D.α * s) * Real.exp (β * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : D.K * Real.exp (-D.α * (τ - s)) * (b₀ + b₁ * Real.exp (β * s)) =
        D.K * b₀ * Real.exp (-D.α * τ) * Real.exp (D.α * s) +
          D.K * b₁ * Real.exp (-D.α * τ) * Real.exp ((D.α + β) * s) := by
      rw [e1, e2]; ring
    linarith
  · rw [integral_add hf1 hf2, integral_const_mul, integral_const_mul, integral_exp_mul_Iic hα,
      integral_exp_mul_Iic hαβ]
    have e1 : Real.exp (-D.α * τ) * Real.exp (D.α * τ) = 1 := by rw [← Real.exp_add]; simp
    have e2 : Real.exp (-D.α * τ) * Real.exp ((D.α + β) * τ) = Real.exp (β * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc D.K * b₀ * Real.exp (-D.α * τ) * (Real.exp (D.α * τ) / D.α) +
          D.K * b₁ * Real.exp (-D.α * τ) * (Real.exp ((D.α + β) * τ) / (D.α + β))
        = D.K * b₀ / D.α * (Real.exp (-D.α * τ) * Real.exp (D.α * τ)) +
          D.K * b₁ / (D.α + β) * (Real.exp (-D.α * τ) * Real.exp ((D.α + β) * τ)) := by ring
      _ = D.K * b₀ / D.α + D.K * b₁ * Real.exp (β * τ) / (D.α + β) := by rw [e1, e2]; ring

/-- **The unstable integral against an exponential weight.** If `‖g(s)‖ ≤ b₀ + b₁ e^{βs}` for `s ≤ 0` and `β < α`,
then for `τ ≤ 0` `‖J_u g τ‖ ≤ K b₀/α + K b₁ e^{βτ}/(α − β)`. -/
theorem norm_Ju_le_exp {b₀ b₁ β : ℝ} (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hβ : β < D.α)
    (hb : ∀ s, s ≤ 0 → ‖g s‖ ≤ b₀ + b₁ * Real.exp (β * s)) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖D.Ju g τ‖ ≤ D.K * b₀ / D.α + D.K * b₁ * Real.exp (β * τ) / (D.α - β) := by
  have hα := D.hα
  have hK := D.hK
  have hαβ : 0 < D.α - β := by linarith
  have hαβ' : D.α - β ≠ 0 := hαβ.ne'
  set f : ℝ → ℝ := fun s => D.K * b₀ * Real.exp (-D.α * (s - τ)) +
    D.K * b₁ * Real.exp (D.α * τ) * Real.exp ((β - D.α) * s) with hf
  have hfc : Continuous f := by simp only [hf]; fun_prop
  unfold Ju
  refine (intervalIntegral.norm_integral_le_of_norm_le hτ (Eventually.of_forall fun s hs => ?_)
    (hfc.intervalIntegrable _ _)).trans ?_
  · have h1 := D.norm_kernel_u_le hs.1.le (g s)
    have h2 : D.K * Real.exp (-D.α * (s - τ)) * ‖g s‖ ≤
        D.K * Real.exp (-D.α * (s - τ)) * (b₀ + b₁ * Real.exp (β * s)) :=
      mul_le_mul_of_nonneg_left (hb s hs.2) (by positivity)
    have e : Real.exp (-D.α * (s - τ)) * Real.exp (β * s) = Real.exp (D.α * τ) * Real.exp ((β - D.α) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h3 : D.K * Real.exp (-D.α * (s - τ)) * (b₀ + b₁ * Real.exp (β * s)) = f s := by
      simp only [hf]; linear_combination (D.K * b₁) * e
    linarith
  · set F : ℝ → ℝ := fun s => -(D.K * b₀ / D.α) * Real.exp (-D.α * (s - τ)) -
      D.K * b₁ * Real.exp (D.α * τ) / (D.α - β) * Real.exp ((β - D.α) * s) with hFdef
    have hF : ∀ x ∈ uIcc τ 0, HasDerivAt F (f x) x := by
      intro x _
      have h1 := ((((hasDerivAt_id x).sub_const τ).const_mul (-D.α)).exp).const_mul (-(D.K * b₀ / D.α))
      have h2 := (((hasDerivAt_id x).const_mul (β - D.α)).exp).const_mul
        (D.K * b₁ * Real.exp (D.α * τ) / (D.α - β))
      refine (h1.sub h2).congr_deriv ?_
      simp only [id, hf]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hfc.intervalIntegrable _ _)]
    have e0 : Real.exp (-D.α * (0 - τ)) = Real.exp (D.α * τ) := by congr 1; ring
    have e1 : Real.exp (-D.α * (τ - τ)) = 1 := by simp
    have e3 : Real.exp ((β - D.α) * 0) = 1 := by simp
    have e2 : Real.exp (D.α * τ) * Real.exp ((β - D.α) * τ) = Real.exp (β * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hF0 : F 0 = -(D.K * b₀ / D.α) * Real.exp (D.α * τ) -
        D.K * b₁ * Real.exp (D.α * τ) / (D.α - β) := by
      simp only [hFdef]; rw [e0, e3]; ring
    have hFτ : F τ = -(D.K * b₀ / D.α) - D.K * b₁ * Real.exp (β * τ) / (D.α - β) := by
      simp only [hFdef]; rw [e1]
      linear_combination (-(D.K * b₁ / (D.α - β))) * e2
    rw [hF0, hFτ]
    have n1 : 0 ≤ D.K * b₀ / D.α * Real.exp (D.α * τ) := by positivity
    have n2 : 0 ≤ D.K * b₁ * Real.exp (D.α * τ) / (D.α - β) :=
      div_nonneg (by positivity) hαβ.le
    nlinarith

omit [CompleteSpace E] in
/-- `‖e^{τS} P_u ξ‖ ≤ K e^{βτ} ‖ξ‖` for `τ ≤ 0` and `β ≤ α`. -/
theorem norm_exp_Pu_le_exp {τ β : ℝ} (hτ : τ ≤ 0) (hβ : β ≤ D.α) (ξ : E) :
    ‖exp (τ • S) (D.Pu ξ)‖ ≤ D.K * Real.exp (β * τ) * ‖ξ‖ := by
  have h := D.bu (-τ) (by linarith)
  rw [neg_neg] at h
  calc ‖exp (τ • S) (D.Pu ξ)‖ = ‖(exp (τ • S) * D.Pu) ξ‖ := rfl
    _ ≤ ‖exp (τ • S) * D.Pu‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ D.K * Real.exp (-D.α * -τ) * ‖ξ‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ ≤ D.K * Real.exp (β * τ) * ‖ξ‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) D.hK)
          (norm_nonneg _)
        nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (neg_nonneg.mpr hτ)]

variable {G : E → E} {ε : ℝ} (hG : ∀ x y, ‖G x - G y‖ ≤ ε * ‖x - y‖) (hG0 : G 0 = 0)
  (hε : 0 ≤ ε) (hsmall : 2 * D.K * ε < D.α)

/-- **One step of the backward bootstrap.** If `‖y_ξ(s)‖ ≤ c₀ + c₁ e^{βs}` for `s ≤ 0`, then for `τ ≤ 0`
`‖y_ξ(τ)‖ ≤ (2Kε/α) c₀ + (K‖ξ‖ + (2Kε/(α − β)) c₁) e^{βτ}`. -/
theorem norm_lpSol_le_step (ξ : E) {β c₀ c₁ : ℝ} (hβ0 : 0 ≤ β) (hrate : 2 * D.K * ε < D.α - β)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hy : ∀ s, s ≤ 0 → ‖D.lpSol hG hG0 hε hsmall ξ s‖ ≤ c₀ + c₁ * Real.exp (β * s)) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖D.lpSol hG hG0 hε hsmall ξ τ‖ ≤ 2 * D.K * ε / D.α * c₀ +
      (D.K * ‖ξ‖ + 2 * D.K * ε / (D.α - β) * c₁) * Real.exp (β * τ) := by
  have hα := D.hα
  have hK := D.hK
  have hαβ : 0 < D.α - β := by nlinarith
  have hgb : ∀ s, s ≤ 0 → ‖G (D.lpSol hG hG0 hε hsmall ξ s)‖ ≤ ε * c₀ + ε * c₁ * Real.exp (β * s) := fun s hs =>
    ((norm_G_le hG hG0 _).trans (mul_le_mul_of_nonneg_left (hy s hs) hε)).trans (le_of_eq (by ring))
  have hu := norm_Ju_le_exp (D := D) (g := fun s => G (D.lpSol hG hG0 hε hsmall ξ s)) (mul_nonneg hε hc₀)
    (mul_nonneg hε hc₁) (by linarith) hgb hτ
  have hs := norm_Js_le_exp (D := D) (g := fun s => G (D.lpSol hG hG0 hε hsmall ξ s)) hβ0 hgb hτ
  have hp := norm_exp_Pu_le_exp (D := D) (β := β) hτ (by linarith) ξ
  have hdec := lpSol_apply_of_nonpos hG hG0 hε hsmall ξ hτ
  unfold lpFun at hdec
  rw [hdec]
  have h1 := norm_add_le (exp (τ • S) (D.Pu ξ) - D.Ju (fun s => G (D.lpSol hG hG0 hε hsmall ξ s)) τ)
    (D.Js (fun s => G (D.lpSol hG hG0 hε hsmall ξ s)) τ)
  have h2 := norm_sub_le (exp (τ • S) (D.Pu ξ)) (D.Ju (fun s => G (D.lpSol hG hG0 hε hsmall ξ s)) τ)
  have h3 : D.K * (ε * c₁) * Real.exp (β * τ) / (D.α + β) ≤ D.K * (ε * c₁) * Real.exp (β * τ) / (D.α - β) :=
    div_le_div_of_nonneg_left (by positivity) hαβ (by linarith)
  calc _ ≤ D.K * Real.exp (β * τ) * ‖ξ‖ + (D.K * (ε * c₀) / D.α + D.K * (ε * c₁) * Real.exp (β * τ) / (D.α - β)) +
        (D.K * (ε * c₀) / D.α + D.K * (ε * c₁) * Real.exp (β * τ) / (D.α - β)) := by linarith
    _ = _ := by ring

/-- **The bootstrap, `n` times.** Under `2Kε < α − β` (`0 ≤ β`), for every `n` there is `0 ≤ c₁ ≤ K‖ξ‖/(1 − θ)`,
`θ = 2Kε/(α − β)`, with `‖y_ξ(s)‖ ≤ qⁿ ‖y_ξ‖ + c₁ e^{βs}` for `s ≤ 0`, where `q = 2Kε/α` and `‖y_ξ‖` is the
supremum norm. -/
theorem norm_lpSol_le_pow (ξ : E) {β : ℝ} (hβ0 : 0 ≤ β) (hrate : 2 * D.K * ε < D.α - β) (n : ℕ) :
    ∃ c₁ : ℝ, 0 ≤ c₁ ∧ c₁ ≤ D.K * ‖ξ‖ / (1 - 2 * D.K * ε / (D.α - β)) ∧
      ∀ s, s ≤ 0 → ‖D.lpSol hG hG0 hε hsmall ξ s‖ ≤
        (2 * D.K * ε / D.α) ^ n * ‖D.lpSol hG hG0 hε hsmall ξ‖ + c₁ * Real.exp (β * s) := by
  have hα := D.hα
  have hK := D.hK
  have hαβ : 0 < D.α - β := by nlinarith
  set θ := 2 * D.K * ε / (D.α - β) with hθ
  set q := 2 * D.K * ε / D.α with hq
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one hαβ).mpr hrate
  have hq0 : 0 ≤ q := by positivity
  induction n with
  | zero =>
    refine ⟨0, le_rfl, by have := D.hK; positivity, fun s _ => ?_⟩
    simpa using (D.lpSol hG hG0 hε hsmall ξ).norm_coe_le_norm s
  | succ n ih =>
    obtain ⟨c₁, hc₁, hle, hyb⟩ := ih
    have hc₀ : 0 ≤ q ^ n * ‖D.lpSol hG hG0 hε hsmall ξ‖ := by positivity
    refine ⟨D.K * ‖ξ‖ + θ * c₁, by positivity, ?_, fun s hs => ?_⟩
    · have hc : c₁ * (1 - θ) ≤ D.K * ‖ξ‖ := (le_div_iff₀ (by linarith)).mp hle
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hc hθ0]
    · have := norm_lpSol_le_step hG hG0 hε hsmall ξ hβ0 hrate hc₀ hc₁ hyb hs
      calc _ ≤ _ := this
        _ = _ := by rw [pow_succ]; ring

/-- **Backward decay of the Lyapunov–Perron solution.** For `0 ≤ β` with `2Kε < α − β` and `τ ≤ 0`,
`‖y_ξ(τ)‖ ≤ K/(1 − 2Kε/(α − β)) · e^{βτ} ‖ξ‖`. -/
theorem norm_lpSol_le_exp (ξ : E) {β : ℝ} (hβ0 : 0 ≤ β) (hrate : 2 * D.K * ε < D.α - β) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖D.lpSol hG hG0 hε hsmall ξ τ‖ ≤
      D.K / (1 - 2 * D.K * ε / (D.α - β)) * Real.exp (β * τ) * ‖ξ‖ := by
  have hα := D.hα
  have hK := D.hK
  have hq0 : 0 ≤ 2 * D.K * ε / D.α := by positivity
  have hq1 : 2 * D.K * ε / D.α < 1 := (div_lt_one hα).mpr hsmall
  have hbd : ∀ n : ℕ, ‖D.lpSol hG hG0 hε hsmall ξ τ‖ ≤
      (2 * D.K * ε / D.α) ^ n * ‖D.lpSol hG hG0 hε hsmall ξ‖ +
        D.K * ‖ξ‖ / (1 - 2 * D.K * ε / (D.α - β)) * Real.exp (β * τ) := fun n => by
    obtain ⟨c₁, h0, hle, hyb⟩ := norm_lpSol_le_pow hG hG0 hε hsmall ξ hβ0 hrate n
    exact (hyb τ hτ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le))
  have hlim : Tendsto (fun n : ℕ => (2 * D.K * ε / D.α) ^ n * ‖D.lpSol hG hG0 hε hsmall ξ‖ +
      D.K * ‖ξ‖ / (1 - 2 * D.K * ε / (D.α - β)) * Real.exp (β * τ)) atTop
      (𝓝 (0 * ‖D.lpSol hG hG0 hε hsmall ξ‖ +
        D.K * ‖ξ‖ / (1 - 2 * D.K * ε / (D.α - β)) * Real.exp (β * τ))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const _).add_const _
  have := ge_of_tendsto' hlim hbd
  rw [zero_mul, zero_add] at this
  refine this.trans (le_of_eq ?_)
  ring

/-- **Backward decay in terms of the unstable data.** For `0 ≤ β` with `2Kε < α − β` and `τ ≤ 0`,
`‖y_ξ(τ)‖ ≤ K/(1 − 2Kε/(α − β)) · e^{βτ} ‖P_u ξ‖`. -/
theorem norm_lpSol_le_exp_Pu (ξ : E) {β : ℝ} (hβ0 : 0 ≤ β) (hrate : 2 * D.K * ε < D.α - β) {τ : ℝ}
    (hτ : τ ≤ 0) :
    ‖D.lpSol hG hG0 hε hsmall ξ τ‖ ≤
      D.K / (1 - 2 * D.K * ε / (D.α - β)) * Real.exp (β * τ) * ‖D.Pu ξ‖ := by
  rw [← lpSol_Pu hG hG0 hε hsmall ξ]
  exact norm_lpSol_le_exp hG hG0 hε hsmall (D.Pu ξ) hβ0 hrate hτ

end ExpDichotomy

open ExpDichotomy

/-- **A backward orbit in the ball is the Lyapunov–Perron solution.** If `G = N` on the closed ball of radius `r`
and `γ` is a backward orbit of `ẋ = S x + N(x)` in that ball, then `γ(τ) = y_{γ(0)}(τ)` for `τ ≤ 0`, where `y_ξ` is
the Lyapunov–Perron solution of the cut-off equation `ẏ = S y + G(y)`. -/
theorem IsBackwardOrbitIn.eq_lpSol {D : ExpDichotomy S} {N G : E → E} {ε : ℝ}
    (hG : ∀ x y, ‖G x - G y‖ ≤ ε * ‖x - y‖) (hG0 : G 0 = 0) (hε : 0 ≤ ε) (hsmall : 2 * D.K * ε < D.α) {r : ℝ}
    (hagree : ∀ x, ‖x‖ ≤ r → G x = N x) {γ : ℝ → E} (hγ : IsBackwardOrbitIn S N r γ) {τ : ℝ} (hτ : τ ≤ 0) :
    γ τ = D.lpSol hG hG0 hε hsmall (γ 0) τ := by
  obtain ⟨hball, hder⟩ := hγ
  have hcont : ContinuousOn γ (Iic 0) := fun t ht => (hder t ht).continuousWithinAt
  set y : ℝ →ᵇ E := ofNormedAddCommGroup (fun t => γ (min t 0))
    (hcont.comp_continuous (continuous_id.min continuous_const) fun t => min_le_right t 0) r
    (fun t => hball _ (min_le_right t 0))
  have hyt : ∀ t, t ≤ 0 → y t = γ t := fun t ht => by
    show γ (min t 0) = γ t; rw [min_eq_left ht]
  have hy0 : ∀ t, y t = y (min t 0) := fun t => by
    rw [hyt (min t 0) (min_le_right t 0)]; rfl
  have hdery : ∀ τ, τ ≤ 0 → HasDerivWithinAt y (S (y τ) + G (y τ)) (Iic 0) τ := by
    intro τ hτ
    have hGN : G (γ τ) = N (γ τ) := hagree _ (hball τ hτ)
    rw [hyt τ hτ, hGN]
    exact (hder τ hτ).congr_of_mem (fun t ht => hyt t ht) hτ
  have hξ : D.Pu (γ 0) = D.Pu (y 0) := by rw [hyt 0 le_rfl]
  have hy := eq_lpSol_of_solution hG hG0 hε hsmall y hy0 hdery hξ
  rw [← hyt τ hτ, hy]

/-- **The local unstable manifold, with decay** (Teschl, Theorem 9.4, estimate (9.21), unstable side). The statement of
`exists_local_unstable_graph` for `ẋ = S x + N(x)`, together with, for any `0 ≤ β < α` (`α` the rate of the exponential
dichotomy of `S`), a constant `C ≥ 0` such that every backward orbit `γ` in the ball of radius `r` satisfies
`‖γ(τ)‖ ≤ C e^{βτ} ‖P_u γ(0)‖` for `τ ≤ 0`. The cut-off is taken at the level `ε = (α − β)/(4(K + 1))`, so `r`
depends on `β`. -/
theorem exists_local_unstable_graph_decay (D : ExpDichotomy S) {N : E → E} (hN : ContDiff ℝ 1 N) (hN0 : N 0 = 0)
    (hD : fderiv ℝ N 0 = 0) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < D.α) :
    ∃ r > 0, ∃ ρ > 0, ∃ h : E → E, h 0 = 0 ∧ HasFDerivAt h (0 : E →L[ℝ] E) 0 ∧
      (∃ L, ∀ ξ η, ‖h ξ - h η‖ ≤ L * ‖ξ - η‖) ∧ (∀ ξ, D.Pu (h ξ) = 0) ∧ (∀ ξ, h (D.Pu ξ) = h ξ) ∧
      (∀ x, ‖D.Pu x‖ < ρ → ((∃ γ : ℝ → E, γ 0 = x ∧ IsBackwardOrbitIn S N r γ) ↔ x = D.Pu x + h (D.Pu x))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ → E, IsBackwardOrbitIn S N r γ →
        ∀ τ, τ ≤ 0 → ‖γ τ‖ ≤ C * Real.exp (β * τ) * ‖D.Pu (γ 0)‖ := by
  have hK := D.hK
  have hα := D.hα
  have hαβ : 0 < D.α - β := by linarith
  set ε := (D.α - β) / (4 * (D.K + 1)) with hεdef
  have hεpos : 0 < ε := div_pos hαβ (by positivity)
  have hrate : 2 * D.K * ε < D.α - β := by
    rw [hεdef, show 2 * D.K * ((D.α - β) / (4 * (D.K + 1))) = (D.α - β) * (2 * D.K / (4 * (D.K + 1))) by ring]
    have : 2 * D.K / (4 * (D.K + 1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  have hsmall : 2 * D.K * ε < D.α := by linarith
  obtain ⟨r, hr, hlip, hagree⟩ := exists_cutoff hN hD hεpos
  set G : E → E := fun x => N (radialRetract r x)
  have hG : ∀ x y, ‖G x - G y‖ ≤ ε * ‖x - y‖ := hlip
  have hG0 : G 0 = 0 := by simp only [G]; rw [hagree 0 (by simp; exact hr.le), hN0]
  have hGN : ∀ x, ‖x‖ ≤ r → G x = N x := fun x hx => by simp only [G]; exact hagree x hx
  have hGo : ∀ δ > 0, ∃ ρ > 0, ∀ x, ‖x‖ ≤ ρ → ‖G x‖ ≤ δ * ‖x‖ := by
    intro δ hδ
    obtain ⟨ρ, hρ, hb⟩ := small_of_fderiv_zero hN hN0 hD δ hδ
    refine ⟨min ρ r, lt_min hρ hr, fun x hx => ?_⟩
    rw [hGN x (hx.trans (min_le_right _ _))]
    exact hb x (hx.trans (min_le_left _ _))
  set h := lpGraph hG hG0 hεpos.le hsmall (D := D)
  have hq : 0 < 1 - 2 * (D.K * ε / D.α) := one_sub_lpConst_pos hsmall
  set c := D.K / (1 - 2 * (D.K * ε / D.α))
  have hc : 0 ≤ c := div_nonneg hK hq.le
  have hdep : ∀ ξ, h (D.Pu ξ) = h ξ := fun ξ => by simp only [h, lpGraph, lpSol_Pu]
  have hθ : 0 < 1 - 2 * D.K * ε / (D.α - β) := by
    have := (div_lt_one hαβ).mpr hrate
    linarith
  refine ⟨r, hr, r / (c + 1), by positivity, h, lpGraph_zero hG hG0 hεpos.le hsmall,
    hasFDerivAt_lpGraph_zero hG hG0 hεpos.le hsmall hGo, ⟨‖D.Ps‖ * c, fun ξ η => ?_⟩, fun ξ => D.Pu_Ps _, hdep,
    fun x hx => ⟨?_, ?_⟩, D.K / (1 - 2 * D.K * ε / (D.α - β)), div_nonneg hK hθ.le, fun γ hγ τ hτ => ?_⟩
  · refine (norm_lpGraph_sub_le hG hG0 hεpos.le hsmall ξ η).trans (le_of_eq ?_)
    simp only [c]; ring
  · -- an orbit in the ball is the Lyapunov–Perron solution
    rintro ⟨γ, hγ0, hγ⟩
    have h0 := IsBackwardOrbitIn.eq_lpSol hG hG0 hεpos.le hsmall hGN hγ (le_refl (0 : ℝ))
    rw [hγ0, lpSol_zero_eq] at h0
    rw [hdep x]
    exact h0
  · -- a point of the graph starts the Lyapunov–Perron solution, which stays in the ball
    intro hxg
    set y := D.lpSol hG hG0 hεpos.le hsmall (D.Pu x)
    have hyb : ∀ t, ‖y t‖ ≤ r := by
      intro t
      refine (y.norm_coe_le_norm t).trans ((norm_lpSol_le hG hG0 hεpos.le hsmall _).trans ?_)
      rw [mul_div_right_comm]
      calc c * ‖D.Pu x‖ ≤ c * (r / (c + 1)) := mul_le_mul_of_nonneg_left hx.le hc
        _ ≤ r := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    refine ⟨y, ?_, fun t _ => hyb t, fun t ht => ?_⟩
    · rw [lpSol_zero_eq, D.Pu_Pu]; exact hxg.symm
    · have hGt : G (y t) = N (y t) := hGN _ (hyb t)
      rw [← hGt]
      exact hasDerivWithinAt_lpSol hG hG0 hεpos.le hsmall _ ht
  · rw [IsBackwardOrbitIn.eq_lpSol hG hG0 hεpos.le hsmall hGN hγ hτ]
    exact norm_lpSol_le_exp_Pu hG hG0 hεpos.le hsmall (γ 0) hβ0 hrate hτ

/-- **Decay of backward orbits near a fixed point** (Teschl, Theorem 9.4, estimate (9.21), unstable side). For
`ẋ = S x + N(x)` with `N` `C¹`, `N(0) = 0`, `DN(0) = 0`, an exponential dichotomy `(K, α)` of `S` and `0 ≤ β < α`,
there are `r > 0` and `C ≥ 0` such that every backward orbit `γ` in the ball of radius `r` satisfies
`‖γ(τ)‖ ≤ C e^{βτ} ‖P_u γ(0)‖` for `τ ≤ 0`. -/
theorem exists_backward_decay (D : ExpDichotomy S) {N : E → E} (hN : ContDiff ℝ 1 N) (hN0 : N 0 = 0)
    (hD : fderiv ℝ N 0 = 0) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < D.α) :
    ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ → E, IsBackwardOrbitIn S N r γ →
      ∀ τ, τ ≤ 0 → ‖γ τ‖ ≤ C * Real.exp (β * τ) * ‖D.Pu (γ 0)‖ := by
  obtain ⟨r, hr, -, -, -, -, -, -, -, -, -, C, hC, hdecay⟩ := exists_local_unstable_graph_decay D hN hN0 hD hβ0 hβ
  exact ⟨r, hr, C, hC, hdecay⟩

/-- **The local stable manifold, with decay** (Teschl, Theorem 9.4, estimate (9.21), stable side). The statement of
`exists_local_stable_graph` for `ẋ = S x + N(x)`, together with, for any `0 ≤ β < α` (`α` the rate of the exponential
dichotomy of `S`), a constant `C ≥ 0` such that every forward orbit `γ` in the ball of radius `r` satisfies
`‖γ(t)‖ ≤ C e^{−βt} ‖P_s γ(0)‖` for `t ≥ 0`. -/
theorem exists_local_stable_graph_decay (D : ExpDichotomy S) {N : E → E} (hN : ContDiff ℝ 1 N) (hN0 : N 0 = 0)
    (hD : fderiv ℝ N 0 = 0) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < D.α) :
    ∃ r > 0, ∃ ρ > 0, ∃ h : E → E, h 0 = 0 ∧ HasFDerivAt h (0 : E →L[ℝ] E) 0 ∧
      (∃ L, ∀ ξ η, ‖h ξ - h η‖ ≤ L * ‖ξ - η‖) ∧ (∀ ξ, D.Ps (h ξ) = 0) ∧ (∀ ξ, h (D.Ps ξ) = h ξ) ∧
      (∀ x, ‖D.Ps x‖ < ρ → ((∃ γ : ℝ → E, γ 0 = x ∧ IsForwardOrbitIn S N r γ) ↔ x = D.Ps x + h (D.Ps x))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ → E, IsForwardOrbitIn S N r γ →
        ∀ t, 0 ≤ t → ‖γ t‖ ≤ C * Real.exp (-β * t) * ‖D.Ps (γ 0)‖ := by
  have hN' : ContDiff ℝ 1 fun x => -N x := hN.neg
  have hD' : fderiv ℝ (fun x => -N x) 0 = 0 := by
    rw [show (fun x => -N x) = -N from rfl, fderiv_neg, hD, neg_zero]
  obtain ⟨r, hr, ρ, hρ, h, h0, hd, hL, hval, hdep, hiff, C, hC, hdec⟩ :=
    exists_local_unstable_graph_decay D.reverse hN' (by simp [hN0]) hD' hβ0 hβ
  refine ⟨r, hr, ρ, hρ, h, h0, hd, hL, hval, hdep, fun x hx => ?_, C, hC, fun γ hγ t ht => ?_⟩
  · change _ ↔ x = D.reverse.Pu x + h (D.reverse.Pu x)
    rw [← hiff x hx]
    constructor
    · rintro ⟨γ, hγ0, hγ⟩
      exact ⟨fun t => γ (-t), by simpa using hγ0, isForwardOrbitIn_iff.mp hγ⟩
    · rintro ⟨γ, hγ0, hγ⟩
      refine ⟨fun t => γ (-t), by simpa using hγ0, isForwardOrbitIn_iff.mpr ?_⟩
      simpa using hγ
  · have := hdec (fun t => γ (-t)) (isForwardOrbitIn_iff.mp hγ) (-t) (by linarith)
    simpa [ExpDichotomy.reverse] using this

/-- **Decay of forward orbits near a fixed point** (Teschl, Theorem 9.4, estimate (9.21), stable side). For
`ẋ = S x + N(x)` with `N` `C¹`, `N(0) = 0`, `DN(0) = 0`, an exponential dichotomy `(K, α)` of `S` and `0 ≤ β < α`,
there are `r > 0` and `C ≥ 0` such that every forward orbit `γ` in the ball of radius `r` satisfies
`‖γ(t)‖ ≤ C e^{−βt} ‖P_s γ(0)‖` for `t ≥ 0`. -/
theorem exists_forward_decay (D : ExpDichotomy S) {N : E → E} (hN : ContDiff ℝ 1 N) (hN0 : N 0 = 0)
    (hD : fderiv ℝ N 0 = 0) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < D.α) :
    ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ → E, IsForwardOrbitIn S N r γ →
      ∀ t, 0 ≤ t → ‖γ t‖ ≤ C * Real.exp (-β * t) * ‖D.Ps (γ 0)‖ := by
  obtain ⟨r, hr, -, -, -, -, -, -, -, -, -, C, hC, hdecay⟩ := exists_local_stable_graph_decay D hN hN0 hD hβ0 hβ
  exact ⟨r, hr, C, hC, hdecay⟩

section Hyperbolic

open Matrix

variable {n : ℕ}

/-- **The local manifolds of a hyperbolic fixed point, with exponential decay** (Teschl, Theorem 9.4, estimates (9.20)
and (9.21), with the Lipschitz graphs of `hyperbolic_local_manifolds`). For `ẋ = A x + N(x)` with `A` hyperbolic and
`N` `C¹`, `N(0) = 0`, `DN(0) = 0`, there is an exponential dichotomy of `A` (of rate `α`, with the relevant eigenvectors
as in `hyperbolic_local_manifolds`) such that for every `0 < β < α` there are `r, ρ > 0`, a Lipschitz graph map `h`
with `h(0) = 0`, `Dh(0) = 0`, and `C ≥ 0` with: the points `x`, `‖P_u x‖ < ρ`, having a backward orbit in the ball of
radius `r` are exactly the points `P_u x + h(P_u x)`, and every such orbit satisfies `‖γ(τ)‖ ≤ C e^{βτ} ‖γ(0)‖` for
`τ ≤ 0`; and the same for forward orbits, `P_s`, and `‖γ(t)‖ ≤ C e^{−βt} ‖γ(0)‖` for `t ≥ 0`. -/
theorem hyperbolic_local_manifolds_decay {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHyperbolicMatrix A)
    {N : (Fin n → ℝ) → Fin n → ℝ} (hN : ContDiff ℝ 1 N) (hN0 : N 0 = 0) (hD : fderiv ℝ N 0 = 0) :
    ∃ D : ExpDichotomy (matCLM A),
      (∀ (v : Fin n → ℝ) (μ : ℝ), A *ᵥ v = μ • v → v ≠ 0 → (D.Pu v = v ↔ 0 < μ) ∧ (D.Ps v = v ↔ μ < 0)) ∧
      ∀ β : ℝ, 0 < β → β < D.α →
        (∃ r > 0, ∃ ρ > 0, ∃ h : (Fin n → ℝ) → Fin n → ℝ, h 0 = 0 ∧ HasFDerivAt h (0 : (Fin n → ℝ) →L[ℝ] _) 0 ∧
          (∃ L, ∀ ξ η, ‖h ξ - h η‖ ≤ L * ‖ξ - η‖) ∧ (∀ ξ, D.Pu (h ξ) = 0) ∧ (∀ ξ, h (D.Pu ξ) = h ξ) ∧
          (∀ x, ‖D.Pu x‖ < ρ →
            ((∃ γ : ℝ → Fin n → ℝ, γ 0 = x ∧ IsBackwardOrbitIn (matCLM A) N r γ) ↔ x = D.Pu x + h (D.Pu x))) ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ → Fin n → ℝ, IsBackwardOrbitIn (matCLM A) N r γ →
            ∀ τ, τ ≤ 0 → ‖γ τ‖ ≤ C * Real.exp (β * τ) * ‖γ 0‖) ∧
        (∃ r > 0, ∃ ρ > 0, ∃ h : (Fin n → ℝ) → Fin n → ℝ, h 0 = 0 ∧ HasFDerivAt h (0 : (Fin n → ℝ) →L[ℝ] _) 0 ∧
          (∃ L, ∀ ξ η, ‖h ξ - h η‖ ≤ L * ‖ξ - η‖) ∧ (∀ ξ, D.Ps (h ξ) = 0) ∧ (∀ ξ, h (D.Ps ξ) = h ξ) ∧
          (∀ x, ‖D.Ps x‖ < ρ →
            ((∃ γ : ℝ → Fin n → ℝ, γ 0 = x ∧ IsForwardOrbitIn (matCLM A) N r γ) ↔ x = D.Ps x + h (D.Ps x))) ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ → Fin n → ℝ, IsForwardOrbitIn (matCLM A) N r γ →
            ∀ t, 0 ≤ t → ‖γ t‖ ≤ C * Real.exp (-β * t) * ‖γ 0‖) := by
  obtain ⟨D, hD'⟩ := exists_expDichotomy_of_hyperbolic hA
  refine ⟨D, hD', fun β hβ0 hβ => ⟨?_, ?_⟩⟩
  · obtain ⟨r, hr, ρ, hρ, h, h0, hd, hL, hval, hdep, hiff, C, hC, hdec⟩ :=
      exists_local_unstable_graph_decay D hN hN0 hD hβ0.le hβ
    refine ⟨r, hr, ρ, hρ, h, h0, hd, hL, hval, hdep, hiff, C * ‖D.Pu‖, by positivity, fun γ hγ τ hτ => ?_⟩
    calc ‖γ τ‖ ≤ C * Real.exp (β * τ) * ‖D.Pu (γ 0)‖ := hdec γ hγ τ hτ
      _ ≤ C * Real.exp (β * τ) * (‖D.Pu‖ * ‖γ 0‖) :=
          mul_le_mul_of_nonneg_left (D.Pu.le_opNorm _) (by positivity)
      _ = C * ‖D.Pu‖ * Real.exp (β * τ) * ‖γ 0‖ := by ring
  · obtain ⟨r, hr, ρ, hρ, h, h0, hd, hL, hval, hdep, hiff, C, hC, hdec⟩ :=
      exists_local_stable_graph_decay D hN hN0 hD hβ0.le hβ
    refine ⟨r, hr, ρ, hρ, h, h0, hd, hL, hval, hdep, hiff, C * ‖D.Ps‖, by positivity, fun γ hγ t ht => ?_⟩
    calc ‖γ t‖ ≤ C * Real.exp (-β * t) * ‖D.Ps (γ 0)‖ := hdec γ hγ t ht
      _ ≤ C * Real.exp (-β * t) * (‖D.Ps‖ * ‖γ 0‖) :=
          mul_le_mul_of_nonneg_left (D.Ps.le_opNorm _) (by positivity)
      _ = C * ‖D.Ps‖ * Real.exp (-β * t) * ‖γ 0‖ := by ring

end Hyperbolic

end Lightlike.ODE
