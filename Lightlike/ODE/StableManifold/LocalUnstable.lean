import Lightlike.ODE.StableManifold.LPGraph
import Lightlike.ODE.StableManifold.Cutoff

/-!
# The local unstable manifold

For `ẋ = S x + N(x)` with `S` carrying an exponential dichotomy and `N` a `C¹` map with `N(0) = 0` and
`DN(0) = 0`, the points near `0` whose backward orbit stays in a small ball are exactly the graph
`{u + h(u)}` over the unstable subspace of a Lipschitz map `h` with values in the stable subspace, `h(0) = 0` and
`Dh(0) = 0` (`exists_local_unstable_graph`): the local unstable manifold is a Lipschitz graph tangent to the unstable
subspace.

The proof cuts `N` off outside a small ball (`exists_cutoff`) to a globally `ε`-Lipschitz `G` with `2Kε < α`; the
backward orbits in the ball are then the bounded backward solutions of `ẋ = S x + G(x)`, which are the Lyapunov–Perron
solutions (`eq_lpSol_of_solution`), and their initial points form the graph of `lpGraph`.

## References

* `teschl-2012`: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Theorem 9.4 and Theorem 9.5. The
  graph map here is Lipschitz and differentiable at `0` with derivative `0`, not `Cᵏ` as there.
-/

namespace Lightlike.ODE

open MeasureTheory Set Filter Topology NormedSpace BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {S : E →L[ℝ] E}

/-- `γ` solves `ẋ = S x + N(x)` on `(−∞, 0]` and stays in the closed ball of radius `r` there. -/
def IsBackwardOrbitIn (S : E →L[ℝ] E) (N : E → E) (r : ℝ) (γ : ℝ → E) : Prop :=
  (∀ t, t ≤ 0 → ‖γ t‖ ≤ r) ∧ ∀ t, t ≤ 0 → HasDerivWithinAt γ (S (γ t) + N (γ t)) (Iic 0) t

omit [CompleteSpace E] in
/-- A `C¹` map with `N 0 = 0` and `DN(0) = 0` is `o(‖x‖)` at `0`. -/
theorem small_of_fderiv_zero {N : E → E} (hN : ContDiff ℝ 1 N) (hN0 : N 0 = 0) (hD : fderiv ℝ N 0 = 0) :
    ∀ δ > 0, ∃ ρ > 0, ∀ x, ‖x‖ ≤ ρ → ‖N x‖ ≤ δ * ‖x‖ := by
  intro δ hδ
  have h := ((hN.differentiable one_ne_zero) 0).hasFDerivAt
  rw [hD, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at h
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (h hδ)
  refine ⟨ρ / 2, by positivity, fun x hx => ?_⟩
  have := hball (show dist x 0 < ρ by rw [dist_zero_right]; linarith)
  simpa [hN0] using this

namespace ExpDichotomy

variable (D : ExpDichotomy S)

omit [CompleteSpace E] in
theorem Pu_mul_Pu : D.Pu * D.Pu = D.Pu := by
  have h : D.Pu * (D.Ps + D.Pu) = D.Pu := by rw [D.sum, mul_one]
  rwa [mul_add, D.us, zero_add] at h

omit [CompleteSpace E] in
theorem Pu_Pu (v : E) : D.Pu (D.Pu v) = D.Pu v := congrArg (fun T : E →L[ℝ] E => T v) D.Pu_mul_Pu

omit [CompleteSpace E] in
theorem Pu_Ps (v : E) : D.Pu (D.Ps v) = 0 := congrArg (fun T : E →L[ℝ] E => T v) D.us

variable {D} {G : E → E} {ε : ℝ} (hG : ∀ x y, ‖G x - G y‖ ≤ ε * ‖x - y‖) (hG0 : G 0 = 0)
  (hε : 0 ≤ ε) (hsmall : 2 * D.K * ε < D.α)

/-- The Lyapunov–Perron solution depends on `ξ` only through `P_u ξ`. -/
theorem lpSol_Pu (ξ : E) : D.lpSol hG hG0 hε hsmall (D.Pu ξ) = D.lpSol hG hG0 hε hsmall ξ := by
  refine ((contractingWith_lpOp hG hG0 hε hsmall (D.Pu ξ)).fixedPoint_unique ?_).symm
  have e : D.lpOp hG hG0 hε (D.Pu ξ) (D.lpSol hG hG0 hε hsmall ξ) =
      D.lpOp hG hG0 hε ξ (D.lpSol hG hG0 hε hsmall ξ) := by
    ext t; simp only [lpOp_apply, lpFun, D.Pu_Pu]
  exact e.trans (lpSol_isFixedPt hG hG0 hε hsmall ξ)

end ExpDichotomy

open ExpDichotomy

/-- **The local unstable manifold is a Lipschitz graph tangent to the unstable subspace.** For `ẋ = S x + N(x)`, with
an exponential dichotomy of `S` and `N` `C¹` with `N(0) = 0`, `DN(0) = 0`, there are radii `r, ρ > 0` and a map `h`
with `h(0) = 0`, `Dh(0) = 0`, Lipschitz, with values in the stable subspace and depending only on the unstable part,
such that a point `x` with `‖P_u x‖ < ρ` has a backward orbit staying in the ball of radius `r` if and only if
`x = P_u x + h(P_u x)`. -/
theorem exists_local_unstable_graph (D : ExpDichotomy S) {N : E → E} (hN : ContDiff ℝ 1 N) (hN0 : N 0 = 0)
    (hD : fderiv ℝ N 0 = 0) :
    ∃ r > 0, ∃ ρ > 0, ∃ h : E → E, h 0 = 0 ∧ HasFDerivAt h (0 : E →L[ℝ] E) 0 ∧
      (∃ L, ∀ ξ η, ‖h ξ - h η‖ ≤ L * ‖ξ - η‖) ∧ (∀ ξ, D.Pu (h ξ) = 0) ∧ (∀ ξ, h (D.Pu ξ) = h ξ) ∧
      ∀ x, ‖D.Pu x‖ < ρ → ((∃ γ : ℝ → E, γ 0 = x ∧ IsBackwardOrbitIn S N r γ) ↔ x = D.Pu x + h (D.Pu x)) := by
  -- the cutoff
  set ε := D.α / (4 * (D.K + 1)) with hεdef
  have hK := D.hK
  have hα := D.hα
  have hεpos : 0 < ε := by positivity
  have hsmall : 2 * D.K * ε < D.α := by
    rw [hεdef, show 2 * D.K * (D.α / (4 * (D.K + 1))) = D.α * (2 * D.K / (4 * (D.K + 1))) by ring]
    have : 2 * D.K / (4 * (D.K + 1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  obtain ⟨r, hr, hlip, hagree⟩ := exists_cutoff hN hD hεpos
  set G : E → E := fun x => N (radialRetract r x)
  have hG : ∀ x y, ‖G x - G y‖ ≤ ε * ‖x - y‖ := hlip
  have hG0 : G 0 = 0 := by simp only [G]; rw [hagree 0 (by simp; exact hr.le), hN0]
  have hGo : ∀ δ > 0, ∃ ρ > 0, ∀ x, ‖x‖ ≤ ρ → ‖G x‖ ≤ δ * ‖x‖ := by
    intro δ hδ
    obtain ⟨ρ, hρ, hb⟩ := small_of_fderiv_zero hN hN0 hD δ hδ
    refine ⟨min ρ r, lt_min hρ hr, fun x hx => ?_⟩
    simp only [G]; rw [hagree x (hx.trans (min_le_right _ _))]
    exact hb x (hx.trans (min_le_left _ _))
  set h := lpGraph hG hG0 hεpos.le hsmall (D := D)
  set q := 1 - 2 * (D.K * ε / D.α)
  have hq : 0 < q := one_sub_lpConst_pos hsmall
  set c := D.K / q
  have hc : 0 ≤ c := div_nonneg hK hq.le
  refine ⟨r, hr, r / (c + 1), by positivity, h, lpGraph_zero hG hG0 hεpos.le hsmall,
    hasFDerivAt_lpGraph_zero hG hG0 hεpos.le hsmall hGo, ⟨‖D.Ps‖ * c, fun ξ η => ?_⟩, fun ξ => D.Pu_Ps _,
    fun ξ => by simp only [h, lpGraph, lpSol_Pu], fun x hx => ⟨?_, ?_⟩⟩
  · refine (norm_lpGraph_sub_le hG hG0 hεpos.le hsmall ξ η).trans (le_of_eq ?_)
    simp only [c]; ring
  · -- an orbit in the ball is a bounded backward solution of the cut-off equation
    rintro ⟨γ, hγ0, hball, hder⟩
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
    have hξ : D.Pu (D.Pu x) = D.Pu (y 0) := by rw [hyt 0 le_rfl, hγ0, D.Pu_Pu]
    have hy := eq_lpSol_of_solution hG hG0 hεpos.le hsmall y hy0 hdery hξ
    have hx0 : x = y 0 := by rw [hyt 0 le_rfl, hγ0]
    calc x = y 0 := hx0
      _ = D.lpSol hG hG0 hεpos.le hsmall (D.Pu x) 0 := by rw [hy]
      _ = D.Pu x + h (D.Pu x) := by rw [lpSol_zero_eq, D.Pu_Pu]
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
    · have hGN : G (y t) = N (y t) := hagree _ (hyb t)
      rw [← hGN]
      exact hasDerivWithinAt_lpSol hG hG0 hεpos.le hsmall _ ht

end Lightlike.ODE
