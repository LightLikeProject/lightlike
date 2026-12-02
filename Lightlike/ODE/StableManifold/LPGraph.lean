import Lightlike.ODE.StableManifold.LPConverse

/-!
# The graph map of the unstable manifold

The **graph map** `h(ξ) = P_s y_ξ(0)` (`lpGraph`), with `y_ξ = lpSol ξ` the Lyapunov–Perron solution, satisfies
`y_ξ(0) = P_u ξ + h(ξ)` (`lpSol_zero_eq`): the initial points of the bounded backward solutions form the graph of `h`
over the unstable subspace. The map `h` vanishes at `0` (`lpGraph_zero`), is Lipschitz (`norm_lpGraph_sub_le`), and,
when `‖G(x)‖ = o(‖x‖)` at `0`, is differentiable at `0` with derivative `0` (`hasFDerivAt_lpGraph_zero`): the graph is
tangent to the unstable subspace.
-/

namespace Lightlike.ODE

open MeasureTheory Set Filter Topology NormedSpace BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {S : E →L[ℝ] E}

namespace ExpDichotomy

variable {D : ExpDichotomy S} {G : E → E} {ε : ℝ} (hG : ∀ x y, ‖G x - G y‖ ≤ ε * ‖x - y‖) (hG0 : G 0 = 0)
  (hε : 0 ≤ ε) (hsmall : 2 * D.K * ε < D.α)

omit [CompleteSpace E] in
include hsmall in
theorem one_sub_lpConst_pos : 0 < 1 - 2 * (D.K * ε / D.α) := by
  have hα := D.hα
  rw [sub_pos, show 2 * (D.K * ε / D.α) = 2 * D.K * ε / D.α by ring, div_lt_one hα]
  exact hsmall

theorem lpSol_zero : D.lpSol hG hG0 hε hsmall 0 = 0 := by
  refine ((contractingWith_lpOp hG hG0 hε hsmall 0).fixedPoint_unique ?_).symm
  ext t
  simp [lpOp_apply, lpFun, Js, Ju, hG0]

/-- `‖y_ξ‖ ≤ K ‖ξ‖ / (1 − 2Kε/α)`. -/
theorem norm_lpSol_le (ξ : E) :
    ‖D.lpSol hG hG0 hε hsmall ξ‖ ≤ D.K * ‖ξ‖ / (1 - 2 * (D.K * ε / D.α)) := by
  have h := dist_lpSol_le hG hG0 hε hsmall ξ 0
  rwa [lpSol_zero, dist_zero_right, dist_zero_right] at h

theorem hasDerivAt_lpSol_of_neg (ξ : E) {x : ℝ} (hx : x < 0) :
    HasDerivAt (D.lpSol hG hG0 hε hsmall ξ)
      (S (D.lpSol hG hG0 hε hsmall ξ x) + G (D.lpSol hG hG0 hε hsmall ξ x)) x :=
  (hasDerivWithinAt_lpSol hG hG0 hε hsmall ξ hx.le).hasDerivAt (Iic_mem_nhds hx)

/-- `P_s y_ξ(0) = J_s(G ∘ y_ξ)(0)`. -/
theorem Ps_lpSol_zero (ξ : E) :
    D.Ps (D.lpSol hG hG0 hε hsmall ξ 0) = D.Js (fun s => G (D.lpSol hG hG0 hε hsmall ξ s)) 0 :=
  D.Ps_eq_of_solution (D.lpSol hG hG0 hε hsmall ξ).continuous
    (continuous_G_comp hG _) (B := ‖D.lpSol hG hG0 hε hsmall ξ‖) (fun s _ => (D.lpSol hG hG0 hε hsmall ξ).norm_coe_le_norm s)
    (norm_G_comp_le hG hG0 hε _) (fun _ hx => hasDerivAt_lpSol_of_neg hG hG0 hε hsmall ξ hx) le_rfl

/-- **The graph map** `h(ξ) = P_s y_ξ(0)`. -/
noncomputable def lpGraph (ξ : E) : E := D.Ps (D.lpSol hG hG0 hε hsmall ξ 0)

/-- The initial point of the Lyapunov–Perron solution is `P_u ξ + h(ξ)`. -/
theorem lpSol_zero_eq (ξ : E) : D.lpSol hG hG0 hε hsmall ξ 0 = D.Pu ξ + lpGraph hG hG0 hε hsmall ξ := by
  unfold lpGraph
  rw [Ps_lpSol_zero]
  conv_lhs => rw [lpSol_apply_of_nonpos hG hG0 hε hsmall ξ le_rfl]
  unfold lpFun
  rw [zero_smul, exp_zero, show D.Ju (fun s => G (D.lpSol hG hG0 hε hsmall ξ s)) 0 = 0 from
    intervalIntegral.integral_same, sub_zero]
  rfl

theorem lpGraph_zero : lpGraph hG hG0 hε hsmall (D := D) 0 = 0 := by
  unfold lpGraph
  rw [lpSol_zero]
  simp

/-- **The graph map is Lipschitz.** -/
theorem norm_lpGraph_sub_le (ξ η : E) :
    ‖lpGraph hG hG0 hε hsmall ξ - lpGraph hG hG0 hε hsmall η‖ ≤
      ‖D.Ps‖ * (D.K * ‖ξ - η‖ / (1 - 2 * (D.K * ε / D.α))) := by
  unfold lpGraph
  rw [← map_sub]
  refine (D.Ps.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact (BoundedContinuousFunction.dist_coe_le_dist 0).trans (dist_lpSol_le hG hG0 hε hsmall ξ η)

/-- The graph map is small where `G` is: if `‖G x‖ ≤ δ ‖x‖` on the ball of radius `ρ`, then
`‖h(ξ)‖ ≤ (K/α) δ c ‖ξ‖` for `c ‖ξ‖ ≤ ρ`, `c = K / (1 − 2Kε/α)`. -/
theorem norm_lpGraph_le_of_small {δ ρ : ℝ} (hδ : 0 ≤ δ) (hGρ : ∀ x, ‖x‖ ≤ ρ → ‖G x‖ ≤ δ * ‖x‖) {ξ : E}
    (hξ : D.K * ‖ξ‖ / (1 - 2 * (D.K * ε / D.α)) ≤ ρ) :
    ‖lpGraph hG hG0 hε hsmall ξ‖ ≤
      D.K * (δ * (D.K * ‖ξ‖ / (1 - 2 * (D.K * ε / D.α)))) / D.α := by
  set y := D.lpSol hG hG0 hε hsmall ξ
  have hy := norm_lpSol_le hG hG0 hε hsmall ξ
  have hM : ∀ s, ‖G (y s)‖ ≤ δ * (D.K * ‖ξ‖ / (1 - 2 * (D.K * ε / D.α))) := fun s =>
    (hGρ _ ((y.norm_coe_le_norm s).trans (hy.trans hξ))).trans
      (mul_le_mul_of_nonneg_left ((y.norm_coe_le_norm s).trans hy) hδ)
  have hM0 : 0 ≤ δ * (D.K * ‖ξ‖ / (1 - 2 * (D.K * ε / D.α))) :=
    mul_nonneg hδ (div_nonneg (mul_nonneg D.hK (norm_nonneg _)) (one_sub_lpConst_pos hsmall).le)
  unfold lpGraph
  rw [Ps_lpSol_zero]
  exact norm_Js_le (continuous_G_comp hG y) hM hM0 0

/-- **The graph is tangent to the unstable subspace.** If `‖G(x)‖ = o(‖x‖)` at `0`, the graph map is differentiable
at `0` with derivative `0`. -/
theorem hasFDerivAt_lpGraph_zero (hGo : ∀ δ > 0, ∃ ρ > 0, ∀ x, ‖x‖ ≤ ρ → ‖G x‖ ≤ δ * ‖x‖) :
    HasFDerivAt (lpGraph hG hG0 hε hsmall (D := D)) (0 : E →L[ℝ] E) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, lpGraph_zero, sub_zero, zero_apply]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set q := 1 - 2 * (D.K * ε / D.α)
  have hq : 0 < q := one_sub_lpConst_pos hsmall
  set A := D.K * (D.K / q) / D.α
  have hA : 0 ≤ A := div_nonneg (mul_nonneg D.hK (div_nonneg D.hK hq.le)) D.hα.le
  obtain ⟨ρ, hρ, hGρ⟩ := hGo (c / (A + 1)) (by positivity)
  have hr : 0 < ρ / (D.K / q + 1) := by have := div_nonneg D.hK hq.le; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with ξ hξ
  rw [mem_ball_zero_iff] at hξ
  have hKq : 0 ≤ D.K / q := div_nonneg D.hK hq.le
  have hξρ : D.K * ‖ξ‖ / q ≤ ρ := by
    rw [mul_div_right_comm]
    have h1 : D.K / q * ‖ξ‖ ≤ (D.K / q + 1) * ‖ξ‖ := by nlinarith [norm_nonneg ξ]
    have h2 : (D.K / q + 1) * ‖ξ‖ ≤ ρ := by
      rw [lt_div_iff₀ (by positivity)] at hξ; linarith
    linarith
  refine (norm_lpGraph_le_of_small hG hG0 hε hsmall (by positivity) hGρ hξρ).trans ?_
  have e : D.K * (c / (A + 1) * (D.K * ‖ξ‖ / q)) / D.α = c * ‖ξ‖ * (A / (A + 1)) := by
    simp only [A]; field_simp
  rw [e]
  have : A / (A + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  nlinarith [norm_nonneg ξ, mul_nonneg hc.le (norm_nonneg ξ)]

end ExpDichotomy

end Lightlike.ODE
