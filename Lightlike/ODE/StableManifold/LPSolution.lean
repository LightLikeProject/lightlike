import Lightlike.ODE.StableManifold.LPOperator

/-!
# The Lyapunov–Perron fixed point solves the differential equation

The fixed point `y = lpSol ξ` of the Lyapunov–Perron operator solves `ẏ = S y + G(y)` on `(−∞, 0]`
(`hasDerivWithinAt_lpSol`): on `τ ≤ 0` it is `e^{τS}(P_u ξ − ∫_0^τ e^{−sS} P_u g + C + ∫_0^τ e^{−sS} P_s g)` with
`g = G ∘ y`, whose derivative is `S y + (P_u + P_s) g = S y + G(y)`.
-/

namespace Lightlike.ODE

open MeasureTheory Set Filter Topology NormedSpace BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {S : E →L[ℝ] E}

theorem exp_smul_exp_neg_smul_apply (S : E →L[ℝ] E) (τ : ℝ) (v : E) : exp (τ • S) (exp ((-τ) • S) v) = v := by
  have h := exp_add_smul S τ (-τ)
  rw [add_neg_cancel, zero_smul, exp_zero] at h
  rw [show exp (τ • S) (exp ((-τ) • S) v) = (exp (τ • S) * exp ((-τ) • S)) v from rfl, ← h]; rfl

/-- `τ ↦ e^{τS}(c + ∫_0^τ f)` has derivative `S (e^{τS}(c + ∫_0^τ f)) + e^{τS} f(τ)`. -/
theorem hasDerivAt_exp_smul_primitive (S : E →L[ℝ] E) (c : E) {f : ℝ → E} (hf : Continuous f) (τ : ℝ) :
    HasDerivAt (fun t => exp (t • S) (c + ∫ s in (0 : ℝ)..t, f s))
      (S (exp (τ • S) (c + ∫ s in (0 : ℝ)..τ, f s)) + exp (τ • S) (f τ)) τ := by
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) S τ
  have h2 := (hasDerivAt_const τ c).add (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 τ)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt)
  have h := h1.clm_apply h2
  convert h using 1
  simp

namespace ExpDichotomy

variable (D : ExpDichotomy S) {g : ℝ → E} {M : ℝ}

theorem Js_eq (hg : Continuous g) (hM : ∀ s, ‖g s‖ ≤ M) {τ : ℝ} (hτ : τ ≤ 0) :
    D.Js g τ = exp (τ • S) ((∫ s in Iic 0, exp ((-s) • S) (D.Ps (g s))) +
      ∫ s in (0 : ℝ)..τ, exp ((-s) • S) (D.Ps (g s))) := by
  have hI0 := integrableOn_Js0 (D := D) hg hM
  have hIτ : IntegrableOn (fun s => exp ((-s) • S) (D.Ps (g s))) (Iic τ) := hI0.mono_set (Iic_subset_Iic.mpr hτ)
  have h1 : D.Js g τ = exp (τ • S) (∫ s in Iic τ, exp ((-s) • S) (D.Ps (g s))) := by
    unfold Js
    simp_rw [kernel_apply_eq D.Ps τ]
    exact (exp (τ • S)).integral_comp_comm hIτ
  rw [h1]
  congr 1
  have h2 := intervalIntegral.integral_Iic_sub_Iic hIτ hI0
  rw [intervalIntegral.integral_symm] at h2
  calc ∫ s in Iic τ, exp ((-s) • S) (D.Ps (g s))
      = (∫ s in Iic 0, exp ((-s) • S) (D.Ps (g s))) -
          ((∫ s in Iic 0, exp ((-s) • S) (D.Ps (g s))) - ∫ s in Iic τ, exp ((-s) • S) (D.Ps (g s))) := by abel
    _ = _ := by rw [h2]; abel

theorem Ju_eq (hg : Continuous g) (τ : ℝ) :
    D.Ju g τ = exp (τ • S) (0 + ∫ s in (0 : ℝ)..τ, -exp ((-s) • S) (D.Pu (g s))) := by
  have hf1c : Continuous fun s => exp ((-s) • S) (D.Pu (g s)) :=
    ((continuous_exp_smul S).comp continuous_neg).clm_apply (D.Pu.continuous.comp hg)
  unfold Ju
  simp_rw [kernel_apply_eq D.Pu τ]
  rw [(exp (τ • S)).intervalIntegral_comp_comm (hf1c.intervalIntegrable τ 0), intervalIntegral.integral_symm,
    intervalIntegral.integral_neg, zero_add]

variable {D} {G : E → E} {ε : ℝ} (hG : ∀ x y, ‖G x - G y‖ ≤ ε * ‖x - y‖) (hG0 : G 0 = 0)

theorem lpSol_apply_of_nonpos (hε : 0 ≤ ε) (hsmall : 2 * D.K * ε < D.α) (ξ : E) {τ : ℝ} (hτ : τ ≤ 0) :
    D.lpSol hG hG0 hε hsmall ξ τ = D.lpFun G ξ (D.lpSol hG hG0 hε hsmall ξ) τ := by
  conv_lhs => rw [← lpSol_isFixedPt hG hG0 hε hsmall ξ]
  rw [lpOp_apply, min_eq_left hτ]

/-- **The Lyapunov–Perron fixed point solves `ẏ = S y + G(y)` on `(−∞, 0]`.** -/
theorem hasDerivWithinAt_lpSol (hε : 0 ≤ ε) (hsmall : 2 * D.K * ε < D.α) (ξ : E) {τ : ℝ} (hτ : τ ≤ 0) :
    HasDerivWithinAt (D.lpSol hG hG0 hε hsmall ξ)
      (S (D.lpSol hG hG0 hε hsmall ξ τ) + G (D.lpSol hG hG0 hε hsmall ξ τ)) (Iic 0) τ := by
  set y := D.lpSol hG hG0 hε hsmall ξ
  set g : ℝ → E := fun s => G (y s) with hgdef
  have hg : Continuous g := continuous_G_comp hG y
  have hM := norm_G_comp_le hG hG0 hε y
  set f0 : ℝ → E := fun s => exp ((-s) • S) (D.Ps (g s))
  set f1 : ℝ → E := fun s => -exp ((-s) • S) (D.Pu (g s))
  have hf0 : Continuous f0 := ((continuous_exp_smul S).comp continuous_neg).clm_apply (D.Ps.continuous.comp hg)
  have hf1 : Continuous f1 := (((continuous_exp_smul S).comp continuous_neg).clm_apply (D.Pu.continuous.comp hg)).neg
  set C : E := ∫ s in Iic 0, f0 s
  set Φ : ℝ → E := fun t => exp (t • S) (D.Pu ξ) - exp (t • S) (0 + ∫ s in (0 : ℝ)..t, f1 s) +
    exp (t • S) (C + ∫ s in (0 : ℝ)..t, f0 s)
  have hyΦ : ∀ t ∈ Iic (0 : ℝ), y t = Φ t := by
    intro t ht
    rw [lpSol_apply_of_nonpos hG hG0 hε hsmall ξ ht]
    unfold lpFun
    rw [D.Ju_eq hg, D.Js_eq hg hM ht]
  have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) S τ).clm_apply (hasDerivAt_const τ (D.Pu ξ))
  have h2 := hasDerivAt_exp_smul_primitive S 0 hf1 τ
  have h3 := hasDerivAt_exp_smul_primitive S C hf0 τ
  have hΦ : HasDerivAt Φ (S (Φ τ) + g τ) τ := by
    refine ((h1.sub h2).add h3).congr_deriv ?_
    have hsplit : g τ = D.Ps (g τ) + D.Pu (g τ) := by
      calc g τ = (1 : E →L[ℝ] E) (g τ) := rfl
        _ = (D.Ps + D.Pu) (g τ) := by rw [D.sum]
        _ = _ := rfl
    have e0 : exp (τ • S) (f0 τ) = D.Ps (g τ) := exp_smul_exp_neg_smul_apply S τ _
    have e1 : exp (τ • S) (f1 τ) = -D.Pu (g τ) := by
      simp only [f1, map_neg, exp_smul_exp_neg_smul_apply]
    rw [e0, e1]
    simp only [Φ, map_zero, add_zero, map_sub, map_add]
    rw [show (S * exp (τ • S)) (D.Pu ξ) = S (exp (τ • S) (D.Pu ξ)) from rfl]
    set a := D.Ps (g τ)
    set b := D.Pu (g τ)
    rw [hsplit]
    abel
  have hyτ : y τ = Φ τ := hyΦ τ hτ
  have := (hΦ.hasDerivWithinAt (s := Iic 0)).congr_of_mem hyΦ hτ
  rw [← hyτ] at this
  exact this

end ExpDichotomy

end Lightlike.ODE
