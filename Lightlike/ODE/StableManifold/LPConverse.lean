import Lightlike.ODE.StableManifold.LPSolution

/-!
# Bounded backward solutions are Lyapunov–Perron fixed points

A bounded continuous `y` that solves `ẏ = S y + G(y)` on `(−∞, 0]` (and is constant on `[0, ∞)`) is the
Lyapunov–Perron solution with the unstable data `P_u y(0)` (`eq_lpSol_of_solution`). The unstable part follows from the
variation of constants on `[τ, 0]` (`Pu_eq_of_solution`); the stable part from the variation of constants on `[σ, τ]`
and `σ → −∞`, where boundedness makes `e^{(τ−σ)S} P_s y(σ) → 0` (`Ps_eq_of_solution`).
-/

namespace Lightlike.ODE

open MeasureTheory Set Filter Topology NormedSpace BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {S : E →L[ℝ] E}

omit [CompleteSpace E] in
theorem exp_smul_apply_comm (S : E →L[ℝ] E) (t : ℝ) (v : E) : exp (t • S) (S v) = S (exp (t • S) v) := by
  have h : Commute S (exp (t • S)) := ((Commute.refl S).smul_right t).exp_right
  exact (congrArg (fun T : E →L[ℝ] E => T v) h.eq).symm

/-- **Variation of constants.** If `ẏ = S y + g` on `(a, b)` and `P` commutes with `S`, then
`e^{−bS} P y(b) − e^{−aS} P y(a) = ∫_a^b e^{−sS} P g(s) ds`. -/
theorem exp_neg_proj_sub_eq_integral {P : E →L[ℝ] E} (hc : Commute S P) {y g : ℝ → E} (hy : Continuous y)
    (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) (hder : ∀ x ∈ Ioo a b, HasDerivAt y (S (y x) + g x) x) :
    exp ((-b) • S) (P (y b)) - exp ((-a) • S) (P (y a)) = ∫ s in a..b, exp ((-s) • S) (P (g s)) := by
  have hPS : ∀ v, P (S v) = S (P v) := fun v => (congrArg (fun T : E →L[ℝ] E => T v) hc.eq).symm
  have hE : Continuous fun s : ℝ => exp ((-s) • S) := (continuous_exp_smul S).comp continuous_neg
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hE.clm_apply (P.continuous.comp hy)).continuousOn (fun x hx => ?_)
    ((hE.clm_apply (P.continuous.comp hg)).intervalIntegrable _ _)).symm
  have h1 : HasDerivAt (fun u : ℝ => exp ((-u) • S)) ((-1 : ℝ) • (S * exp ((-x) • S))) x :=
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) S (-x)).scomp x (hasDerivAt_neg x)
  have h2 : HasDerivAt (fun u => P (y u)) (P (S (y x) + g x)) x := P.hasFDerivAt.comp_hasDerivAt x (hder x hx)
  refine (h1.clm_apply h2).congr_deriv ?_
  rw [map_add, map_add, hPS, exp_smul_apply_comm]
  change (-1 : ℝ) • S (exp ((-x) • S) (P (y x))) + (S (exp ((-x) • S) (P (y x))) + _) = _
  rw [neg_one_smul, neg_add_cancel_left]; rfl

namespace ExpDichotomy

variable (D : ExpDichotomy S)

/-- Applying `e^{τS}` to `∫_σ^ρ e^{−sS} P g` gives `∫_σ^ρ e^{(τ−s)S} P g`. -/
theorem exp_apply_integral (P : E →L[ℝ] E) {g : ℝ → E} (hg : Continuous g) (σ ρ τ : ℝ) :
    exp (τ • S) (∫ s in σ..ρ, exp ((-s) • S) (P (g s))) = ∫ s in σ..ρ, exp ((τ - s) • S) (P (g s)) := by
  have hf : Continuous fun s => exp ((-s) • S) (P (g s)) :=
    ((continuous_exp_smul S).comp continuous_neg).clm_apply (P.continuous.comp hg)
  simp_rw [kernel_apply_eq P τ]
  exact ((exp (τ • S)).intervalIntegral_comp_comm (hf.intervalIntegrable σ ρ)).symm

variable {y g : ℝ → E}

/-- The unstable part of a backward solution: `P_u y(τ) = e^{τS} P_u y(0) − J_u g(τ)`. -/
theorem Pu_eq_of_solution (hy : Continuous y) (hg : Continuous g)
    (hder : ∀ x, x < 0 → HasDerivAt y (S (y x) + g x) x) {τ : ℝ} (hτ : τ ≤ 0) :
    D.Pu (y τ) = exp (τ • S) (D.Pu (y 0)) - D.Ju g τ := by
  have h := exp_neg_proj_sub_eq_integral D.cu hy hg hτ fun x hx => hder x hx.2
  have h' := congrArg (fun v => exp (τ • S) v) h
  rw [map_sub, exp_apply_integral D.Pu hg, neg_zero, zero_smul, exp_zero, one_apply_eq_self,
    exp_smul_exp_neg_smul_apply] at h'
  unfold Ju
  rw [← h']; abel

/-- The stable part of a bounded backward solution: `P_s y(τ) = J_s g(τ)`. -/
theorem Ps_eq_of_solution (hy : Continuous y) (hg : Continuous g) {B M : ℝ} (hB : ∀ s, s ≤ 0 → ‖y s‖ ≤ B)
    (hM : ∀ s, ‖g s‖ ≤ M) (hder : ∀ x, x < 0 → HasDerivAt y (S (y x) + g x) x) {τ : ℝ} (hτ : τ ≤ 0) :
    D.Ps (y τ) = D.Js g τ := by
  -- for `σ ≤ τ`, `P_s y(τ) − e^{(τ−σ)S} P_s y(σ) = ∫_σ^τ e^{(τ−s)S} P_s g`
  have hvc : ∀ σ, σ ≤ τ → D.Ps (y τ) - exp ((τ - σ) • S) (D.Ps (y σ)) =
      ∫ s in σ..τ, exp ((τ - s) • S) (D.Ps (g s)) := by
    intro σ hσ
    have h := exp_neg_proj_sub_eq_integral D.cs hy hg hσ fun x hx => hder x (lt_of_lt_of_le hx.2 hτ)
    have h' := congrArg (fun v => exp (τ • S) v) h
    rw [map_sub, exp_apply_integral D.Ps hg, exp_smul_exp_neg_smul_apply, ← kernel_apply_eq] at h'
    exact h'
  have hlim1 : Tendsto (fun σ => ∫ s in σ..τ, exp ((τ - s) • S) (D.Ps (g s))) atBot (𝓝 (D.Js g τ)) :=
    intervalIntegral_tendsto_integral_Iic τ (integrableOn_Js hg hM τ) tendsto_id
  have hlim0 : Tendsto (fun σ => exp ((τ - σ) • S) (D.Ps (y σ))) atBot (𝓝 0) := by
    have hexp : Tendsto (fun σ : ℝ => D.K * B * Real.exp (-D.α * τ) * Real.exp (D.α * σ)) atBot (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot D.hα)).const_mul
        (D.K * B * Real.exp (-D.α * τ))
      simpa using this
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_le_atBot τ] with σ hσ
    have h1 := D.norm_kernel_s_le hσ (y σ)
    have h2 : D.K * Real.exp (-D.α * (τ - σ)) * ‖y σ‖ ≤ D.K * Real.exp (-D.α * (τ - σ)) * B :=
      mul_le_mul_of_nonneg_left (hB σ (hσ.trans hτ)) (by have := D.hK; positivity)
    have h3 : D.K * Real.exp (-D.α * (τ - σ)) * B = D.K * B * Real.exp (-D.α * τ) * Real.exp (D.α * σ) := by
      rw [mul_assoc (D.K * B), ← Real.exp_add]; ring_nf
    linarith
  have hlim2 : Tendsto (fun σ => D.Ps (y τ) - exp ((τ - σ) • S) (D.Ps (y σ))) atBot (𝓝 (D.Ps (y τ))) := by
    simpa using (tendsto_const_nhds (x := D.Ps (y τ))).sub hlim0
  refine tendsto_nhds_unique hlim2 (hlim1.congr' ?_)
  filter_upwards [eventually_le_atBot τ] with σ hσ
  exact (hvc σ hσ).symm

variable {D} {G : E → E} {ε : ℝ} (hG : ∀ x y, ‖G x - G y‖ ≤ ε * ‖x - y‖) (hG0 : G 0 = 0)

/-- **Bounded backward solutions are the Lyapunov–Perron solutions.** A bounded continuous `y`, constant on
`[0, ∞)`, solving `ẏ = S y + G(y)` on `(−∞, 0]`, is `lpSol ξ` for every `ξ` with `P_u ξ = P_u y(0)`. -/
theorem eq_lpSol_of_solution (hε : 0 ≤ ε) (hsmall : 2 * D.K * ε < D.α) (y : ℝ →ᵇ E)
    (hy0 : ∀ t, y t = y (min t 0)) (hder : ∀ τ, τ ≤ 0 → HasDerivWithinAt y (S (y τ) + G (y τ)) (Iic 0) τ)
    {ξ : E} (hξ : D.Pu ξ = D.Pu (y 0)) : y = D.lpSol hG hG0 hε hsmall ξ := by
  have hder' : ∀ x, x < 0 → HasDerivAt y (S (y x) + G (y x)) x := fun x hx =>
    (hder x hx.le).hasDerivAt (Iic_mem_nhds hx)
  have hgc := continuous_G_comp hG y
  refine (contractingWith_lpOp hG hG0 hε hsmall ξ).fixedPoint_unique ?_
  ext t
  rw [lpOp_apply, hy0 t]
  set τ := min t 0
  have hτ : τ ≤ 0 := min_le_right t 0
  have hsplit : y τ = D.Ps (y τ) + D.Pu (y τ) := by
    calc y τ = (1 : E →L[ℝ] E) (y τ) := rfl
      _ = (D.Ps + D.Pu) (y τ) := by rw [D.sum]
      _ = _ := rfl
  have hs := D.Ps_eq_of_solution y.continuous hgc (B := ‖y‖) (fun s _ => y.norm_coe_le_norm s)
    (norm_G_comp_le hG hG0 hε y) hder' hτ
  have hu := D.Pu_eq_of_solution y.continuous hgc hder' hτ
  unfold lpFun
  rw [hsplit, hs, hu, hξ]
  abel

end ExpDichotomy

end Lightlike.ODE
