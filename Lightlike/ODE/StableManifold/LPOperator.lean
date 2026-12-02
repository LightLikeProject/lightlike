import Lightlike.ODE.StableManifold.LyapunovPerron
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The Lyapunov–Perron operator and its fixed point

For an exponential dichotomy of `S` and a globally `ε`-Lipschitz `G` with `G 0 = 0`, the Lyapunov–Perron operator
`T_ξ y (τ) = e^{τS} P_u ξ − J_u(G ∘ y)(τ) + J_s(G ∘ y)(τ)` (for `τ ≤ 0`; extended constantly to `τ > 0`) maps bounded
continuous functions to bounded continuous functions (`lpOp`), and is a contraction with constant `2Kε/α` when
`2Kε < α` (`lipschitzWith_lpOp`). Its fixed point `lpSol ξ` depends Lipschitz-continuously on `ξ`
(`dist_lpSol_le`). The fixed points are the backward solutions of `ẏ = Sy + G(y)` bounded on `(−∞, 0]` with unstable
part `P_u ξ` at time `0` (shown in `LPSolution.lean`).

## References

* `teschl-2012`: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, §9.2, Theorem 9.4 (the stable
  and unstable manifolds of a hyperbolic fixed point as graphs tangent to the linear subspaces) and Theorem 9.5.
-/

namespace Lightlike.ODE

open MeasureTheory Set Filter Topology NormedSpace BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {S : E →L[ℝ] E}

namespace ExpDichotomy

variable (D : ExpDichotomy S)

theorem Js_sub {g₁ g₂ : ℝ → E} (h₁ : Continuous g₁) (h₂ : Continuous g₂) {M₁ M₂ : ℝ}
    (hM₁ : ∀ s, ‖g₁ s‖ ≤ M₁) (hM₂ : ∀ s, ‖g₂ s‖ ≤ M₂) (τ : ℝ) :
    D.Js g₁ τ - D.Js g₂ τ = D.Js (g₁ - g₂) τ := by
  unfold Js
  rw [← integral_sub (integrableOn_Js h₁ hM₁ τ) (integrableOn_Js h₂ hM₂ τ)]
  congr 1; funext s; simp [map_sub]

theorem Ju_sub {g₁ g₂ : ℝ → E} (h₁ : Continuous g₁) (h₂ : Continuous g₂) (τ : ℝ) :
    D.Ju g₁ τ - D.Ju g₂ τ = D.Ju (g₁ - g₂) τ := by
  unfold Ju
  rw [← intervalIntegral.integral_sub ((continuous_kernel_apply D.Pu h₁ τ).intervalIntegrable _ _)
    ((continuous_kernel_apply D.Pu h₂ τ).intervalIntegrable _ _)]
  congr 1; funext s; simp [map_sub]

/-- `‖e^{τS} P_u ξ‖ ≤ K ‖ξ‖` for `τ ≤ 0`. -/
theorem norm_exp_Pu_le {τ : ℝ} (hτ : τ ≤ 0) (ξ : E) : ‖exp (τ • S) (D.Pu ξ)‖ ≤ D.K * ‖ξ‖ := by
  have h := D.bu (-τ) (by linarith)
  rw [neg_neg] at h
  calc ‖exp (τ • S) (D.Pu ξ)‖ = ‖(exp (τ • S) * D.Pu) ξ‖ := rfl
    _ ≤ ‖exp (τ • S) * D.Pu‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ D.K * Real.exp (-D.α * -τ) * ‖ξ‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ ≤ D.K * ‖ξ‖ := by
        have h1 : Real.exp (-D.α * -τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [D.hα])
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right D.hK h1) (norm_nonneg _)

variable {G : E → E} {ε : ℝ} (hG : ∀ x y, ‖G x - G y‖ ≤ ε * ‖x - y‖) (hG0 : G 0 = 0)

include hG in
theorem continuous_of_lip : Continuous G := by
  refine Metric.continuous_iff.mpr fun x δ hδ => ?_
  by_cases hε : ε ≤ 0
  · refine ⟨1, one_pos, fun y _ => ?_⟩
    rw [dist_eq_norm]
    have := hG y x
    have h0 : ε * ‖y - x‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε (norm_nonneg _)
    linarith [norm_nonneg (G y - G x)]
  · push_neg at hε
    refine ⟨δ / ε, by positivity, fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    calc ‖G y - G x‖ ≤ ε * ‖y - x‖ := hG y x
      _ < ε * (δ / ε) := by gcongr
      _ = δ := by field_simp

include hG hG0 in
theorem norm_G_le (x : E) : ‖G x‖ ≤ ε * ‖x‖ := by
  simpa [hG0] using hG x 0

/-- The Lyapunov–Perron map on `τ ≤ 0`. -/
noncomputable def lpFun (G : E → E) (ξ : E) (y : ℝ →ᵇ E) (τ : ℝ) : E :=
  exp (τ • S) (D.Pu ξ) - D.Ju (fun s => G (y s)) τ + D.Js (fun s => G (y s)) τ

variable {D}

include hG in
theorem continuous_G_comp (y : ℝ →ᵇ E) : Continuous fun s => G (y s) :=
  (continuous_of_lip hG).comp y.continuous

include hG hG0 in
theorem norm_G_comp_le (hε : 0 ≤ ε) (y : ℝ →ᵇ E) (s : ℝ) : ‖G (y s)‖ ≤ ε * ‖y‖ :=
  (norm_G_le hG hG0 (y s)).trans (mul_le_mul_of_nonneg_left (y.norm_coe_le_norm s) hε)

include hG hG0 in
theorem continuousOn_lpFun (hε : 0 ≤ ε) (ξ : E) (y : ℝ →ᵇ E) : ContinuousOn (D.lpFun G ξ y) (Iic 0) := by
  unfold lpFun
  exact (((continuous_exp_smul S).clm_apply continuous_const).continuousOn.sub
    (continuous_Ju (continuous_G_comp hG y)).continuousOn).add
    (continuousOn_Js (continuous_G_comp hG y) (norm_G_comp_le hG hG0 hε y))

include hG hG0 in
theorem norm_lpFun_le (hε : 0 ≤ ε) (ξ : E) (y : ℝ →ᵇ E) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖D.lpFun G ξ y τ‖ ≤ D.K * ‖ξ‖ + 2 * (D.K * (ε * ‖y‖) / D.α) := by
  have hM0 : 0 ≤ ε * ‖y‖ := mul_nonneg hε (norm_nonneg _)
  have h1 := D.norm_exp_Pu_le hτ ξ
  have h2 := norm_Ju_le (D := D) (norm_G_comp_le hG hG0 hε y) hM0 hτ
  have h3 := norm_Js_le (D := D) (continuous_G_comp hG y) (norm_G_comp_le hG hG0 hε y) hM0 τ
  unfold lpFun
  calc _ ≤ ‖exp (τ • S) (D.Pu ξ) - D.Ju (fun s => G (y s)) τ‖ + ‖D.Js (fun s => G (y s)) τ‖ := norm_add_le _ _
    _ ≤ ‖exp (τ • S) (D.Pu ξ)‖ + ‖D.Ju (fun s => G (y s)) τ‖ + ‖D.Js (fun s => G (y s)) τ‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ _ := by linarith

/-- **The Lyapunov–Perron operator** on bounded continuous functions. -/
noncomputable def lpOp (hε : 0 ≤ ε) (ξ : E) (y : ℝ →ᵇ E) : ℝ →ᵇ E :=
  ofNormedAddCommGroup (fun t => D.lpFun G ξ y (min t 0))
    ((continuousOn_lpFun hG hG0 hε ξ y).comp_continuous (continuous_id.min continuous_const)
      (fun t => min_le_right t 0))
    (D.K * ‖ξ‖ + 2 * (D.K * (ε * ‖y‖) / D.α)) (fun t => norm_lpFun_le hG hG0 hε ξ y (min_le_right t 0))

theorem lpOp_apply (hε : 0 ≤ ε) (ξ : E) (y : ℝ →ᵇ E) (t : ℝ) :
    D.lpOp hG hG0 hε ξ y t = D.lpFun G ξ y (min t 0) := rfl

include hG hG0 in
/-- The two operators differ by at most `2Kε/α` times the distance. -/
theorem dist_lpFun_le (hε : 0 ≤ ε) (ξ : E) (y z : ℝ →ᵇ E) {τ : ℝ} (hτ : τ ≤ 0) :
    dist (D.lpFun G ξ y τ) (D.lpFun G ξ z τ) ≤ 2 * (D.K * (ε * dist y z) / D.α) := by
  set gy : ℝ → E := fun s => G (y s)
  set gz : ℝ → E := fun s => G (z s)
  have hgy := continuous_G_comp hG y
  have hgz := continuous_G_comp hG z
  have hdiff : ∀ s, ‖(gy - gz) s‖ ≤ ε * dist y z := fun s => by
    simp only [Pi.sub_apply, gy, gz]
    exact (hG _ _).trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact y.dist_coe_le_dist s) hε)
  have hM0 : 0 ≤ ε * dist y z := mul_nonneg hε dist_nonneg
  have e : D.lpFun G ξ y τ - D.lpFun G ξ z τ = -(D.Ju (gy - gz) τ) + D.Js (gy - gz) τ := by
    unfold lpFun
    rw [← D.Ju_sub hgy hgz, ← D.Js_sub hgy hgz (norm_G_comp_le hG hG0 hε y) (norm_G_comp_le hG hG0 hε z)]
    abel
  rw [dist_eq_norm, e]
  have h2 := norm_Ju_le (D := D) hdiff hM0 hτ
  have h3 := norm_Js_le (D := D) (hgy.sub hgz) hdiff hM0 τ
  calc _ ≤ ‖-(D.Ju (gy - gz) τ)‖ + ‖D.Js (gy - gz) τ‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_neg]; linarith

include hG hG0 in
/-- **The Lyapunov–Perron operator is Lipschitz** with constant `2Kε/α`. -/
theorem lipschitzWith_lpOp (hε : 0 ≤ ε) (ξ : E) :
    LipschitzWith ⟨2 * (D.K * ε / D.α), by have := D.hK; have := D.hα; positivity⟩ (D.lpOp hG hG0 hε ξ) := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  change _ ≤ (2 * (D.K * ε / D.α)) * dist y z
  refine (BoundedContinuousFunction.dist_le (by have := D.hK; have := D.hα; positivity)).mpr fun t => ?_
  rw [lpOp_apply, lpOp_apply]
  refine (dist_lpFun_le hG hG0 hε ξ y z (min_le_right t 0)).trans (le_of_eq ?_)
  ring

include hG hG0 in
theorem contractingWith_lpOp (hε : 0 ≤ ε) (hsmall : 2 * D.K * ε < D.α) (ξ : E) :
    ContractingWith ⟨2 * (D.K * ε / D.α), by have := D.hK; have := D.hα; positivity⟩ (D.lpOp hG hG0 hε ξ) := by
  refine ⟨NNReal.coe_lt_coe.mp ?_, lipschitzWith_lpOp hG hG0 hε ξ⟩
  change 2 * (D.K * ε / D.α) < ((1 : NNReal) : ℝ)
  rw [NNReal.coe_one]
  have hα := D.hα
  rw [show 2 * (D.K * ε / D.α) = 2 * D.K * ε / D.α by ring, div_lt_one hα]
  exact hsmall

/-- **The Lyapunov–Perron solution** with unstable data `ξ`: the fixed point of the operator. -/
noncomputable def lpSol (hε : 0 ≤ ε) (hsmall : 2 * D.K * ε < D.α) (ξ : E) : ℝ →ᵇ E :=
  ContractingWith.fixedPoint (D.lpOp hG hG0 hε ξ) (contractingWith_lpOp hG hG0 hε hsmall ξ)

theorem lpSol_isFixedPt (hε : 0 ≤ ε) (hsmall : 2 * D.K * ε < D.α) (ξ : E) :
    D.lpOp hG hG0 hε ξ (D.lpSol hG hG0 hε hsmall ξ) = D.lpSol hG hG0 hε hsmall ξ :=
  ContractingWith.fixedPoint_isFixedPt _

/-- **The solution depends Lipschitz-continuously on the unstable data.** -/
theorem dist_lpSol_le (hε : 0 ≤ ε) (hsmall : 2 * D.K * ε < D.α) (ξ η : E) :
    dist (D.lpSol hG hG0 hε hsmall ξ) (D.lpSol hG hG0 hε hsmall η) ≤
      D.K * dist ξ η / (1 - 2 * (D.K * ε / D.α)) := by
  refine (contractingWith_lpOp hG hG0 hε hsmall ξ).dist_fixedPoint_fixedPoint_of_dist_le' _
    (ContractingWith.fixedPoint_isFixedPt _) (ContractingWith.fixedPoint_isFixedPt _) fun z => ?_
  refine (BoundedContinuousFunction.dist_le (by have := D.hK; positivity)).mpr fun t => ?_
  rw [lpOp_apply, lpOp_apply, dist_eq_norm]
  unfold lpFun
  rw [show exp (min t 0 • S) (D.Pu ξ) - D.Ju (fun s => G (z s)) (min t 0) + D.Js (fun s => G (z s)) (min t 0) -
      (exp (min t 0 • S) (D.Pu η) - D.Ju (fun s => G (z s)) (min t 0) + D.Js (fun s => G (z s)) (min t 0)) =
      exp (min t 0 • S) (D.Pu (ξ - η)) by rw [map_sub, map_sub]; abel, dist_eq_norm]
  exact D.norm_exp_Pu_le (min_le_right t 0) _

end ExpDichotomy


end Lightlike.ODE
