import Lightlike.ODE.Instability
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Linearized stability for a vector field on an open set

Teschl's Theorem 6.10 and Berglund's Corollary 2.2.11 take a vector field `f` of class `C¹` on an open set
`M ∋ x₀`, while `isExponentiallyStable_of_re_neg` and `not_isLyapunovStable_of_re_pos` take `f` of class `C¹` on all
of `ℝⁿ`. This file removes that difference.

Stability of an equilibrium depends only on the field near it: if `f = g` on a ball around `x₀`, then `x₀` is
exponentially (or Lyapunov) stable for `f` exactly when it is for `g`, since solutions that start close enough stay in
the ball (`IsExponentiallyStable.of_eqOn_ball`, `IsLyapunovStable.of_eqOn_ball`). A field of class `C¹` on an open
set agrees near `x₀` with a field of class `C¹` on the whole space, its product with a bump function
(`exists_contDiff_eventuallyEq`), and the two have the same derivative at `x₀`.

## Main results

* `Lightlike.ODE.isExponentiallyStable_of_re_neg_of_contDiffOn`: Teschl, Theorem 6.10, for `f` of class `C¹` on an
  open set containing `x₀`.
* `Lightlike.ODE.not_isLyapunovStable_of_re_pos_of_contDiffOn`: Berglund, Corollary 2.2.11, for `f` of class `C¹`
  on an open set containing `x₀`.

The values of `f` outside the open set play no role: the stability notions only see solutions that start near `x₀`,
and those that stay near `x₀`.
-/

open Set Filter Topology Metric

namespace Lightlike.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A solution on `[0, T]` that starts strictly inside the closed ball of radius `ρ` and that cannot reach the sphere
of radius `ρ` while it stays in the ball (the hypothesis `hstay`) stays in the ball of radius `ρ` throughout. -/
lemma stays_in_ball {γ : ℝ → E} {x₀ : E} {T ρ : ℝ} (hγ : ContinuousOn γ (Icc 0 T)) (h0 : dist (γ 0) x₀ < ρ)
    (hstay : ∀ s ∈ Icc 0 T, (∀ t ∈ Icc 0 s, dist (γ t) x₀ ≤ ρ) → dist (γ s) x₀ < ρ) :
    ∀ t ∈ Icc 0 T, dist (γ t) x₀ < ρ := by
  by_contra hne
  simp only [not_forall, not_lt, exists_prop] at hne
  set S := {t ∈ Icc 0 T | ρ ≤ dist (γ t) x₀} with hS
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, hle⟩ := hne
    exact ⟨t, ht, hle⟩
  have hScl : IsClosed S :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set s := sInf S with hs
  have hsS : s ∈ S := hScl.csInf_mem hSne hSbdd
  have hbefore : ∀ t ∈ Icc 0 s, t < s → dist (γ t) x₀ < ρ := by
    intro t ht hts
    by_contra hlt
    rw [not_lt] at hlt
    have : s ≤ t := csInf_le hSbdd ⟨⟨ht.1, ht.2.trans hsS.1.2⟩, hlt⟩
    linarith
  have hs0 : 0 < s := by
    rcases hsS.1.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hsS.2
      rw [← h] at this
      linarith
  -- at `s` itself the distance is at most `ρ`, as a limit from the left
  have hats : dist (γ s) x₀ ≤ ρ := by
    have hcont : ContinuousWithinAt γ (Ico 0 s) s :=
      (hγ s hsS.1).mono (fun t ht => ⟨ht.1, ht.2.le.trans hsS.1.2⟩)
    have : (𝓝[Ico 0 s] s).NeBot := right_nhdsWithin_Ico_neBot hs0
    refine le_of_tendsto ((hcont.tendsto).dist tendsto_const_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hbefore t ⟨ht.1, ht.2.le⟩ ht.2).le
  have hall : ∀ t ∈ Icc 0 s, dist (γ t) x₀ ≤ ρ := by
    intro t ht
    rcases ht.2.lt_or_eq with h | h
    · exact (hbefore t ht h).le
    · rw [h]; exact hats
  have := hstay s hsS.1 hall
  linarith [hsS.2]

/-- **Exponential stability depends only on the field near the equilibrium.** If `x₀` is exponentially stable for
`g` and `f = g` on a ball around `x₀`, then `x₀` is exponentially stable for `f`. -/
theorem IsExponentiallyStable.of_eqOn_ball {f g : E → E} {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hfg : EqOn f g (ball x₀ r)) (hg : IsExponentiallyStable g x₀) : IsExponentiallyStable f x₀ := by
  obtain ⟨δ, hδ, C, hC, α, hα, hex, hbd⟩ := hg
  set ρ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by linarith
  set δ' := min δ (ρ / (C + 1)) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by positivity)
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  -- the decay bound keeps a solution starting within `δ'` inside the ball of radius `ρ`
  have hsmall : ∀ d t : ℝ, 0 ≤ t → d < δ' → 0 ≤ d → C * Real.exp (-α * t) * d < ρ := by
    intro d t ht hd hd0
    have he : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h1 : C * Real.exp (-α * t) * d ≤ C * d := by
      have := mul_le_mul_of_nonneg_left he hC.le
      nlinarith [Real.exp_pos (-α * t)]
    have h2 : d < ρ / (C + 1) := lt_of_lt_of_le hd (min_le_right _ _)
    have h3 : C * d < ρ := by
      rw [lt_div_iff₀ (by linarith)] at h2
      nlinarith
    linarith
  refine ⟨δ', hδ'0, C, hC, α, hα, ?_, ?_⟩
  · intro y hy
    obtain ⟨γ, hγ0, hγ⟩ := hex y (lt_of_lt_of_le hy hδ'δ)
    -- the solution of `g` stays in the ball, where it solves `f`
    have hin : ∀ t, 0 ≤ t → dist (γ t) x₀ < ρ := by
      intro t ht
      have := hbd γ t (by rw [hγ0]; exact lt_of_lt_of_le hy hδ'δ)
        (fun s hs => (hγ s hs.1).mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩
      rw [hγ0] at this
      exact lt_of_le_of_lt this (hsmall _ t ht hy dist_nonneg)
    refine ⟨γ, hγ0, fun t ht => ?_⟩
    rw [hfg (show γ t ∈ ball x₀ r from lt_trans (hin t ht) hρr)]
    exact hγ t ht
  · intro γ T h0 hγ
    have hcont : ContinuousOn γ (Icc 0 T) := fun t ht => (hγ t ht).continuousWithinAt
    -- a solution of `f` on `[0, s]` that stays in the closed ball of radius `ρ` solves `g` there
    have hsol : ∀ s ∈ Icc 0 T, (∀ t ∈ Icc 0 s, dist (γ t) x₀ ≤ ρ) →
        ∀ t ∈ Icc 0 s, HasDerivWithinAt γ (g (γ t)) (Icc 0 s) t := by
      intro s hs hle t ht
      rw [← hfg (show γ t ∈ ball x₀ r from lt_of_le_of_lt (hle t ht) hρr)]
      exact (hγ t ⟨ht.1, ht.2.trans hs.2⟩).mono (Icc_subset_Icc_right hs.2)
    have hin : ∀ t ∈ Icc 0 T, dist (γ t) x₀ < ρ := by
      have hρ' : ρ / (C + 1) ≤ ρ := div_le_self hρ0.le (by linarith)
      refine stays_in_ball hcont (lt_of_lt_of_le (lt_of_lt_of_le h0 (min_le_right _ _)) hρ') ?_
      · intro s hs hle
        have := hbd γ s (lt_of_lt_of_le h0 hδ'δ) (hsol s hs hle) s ⟨hs.1, le_rfl⟩
        exact lt_of_le_of_lt this (hsmall _ s hs.1 h0 dist_nonneg)
    intro t ht
    exact hbd γ T (lt_of_lt_of_le h0 hδ'δ)
      (hsol T ⟨ht.1.trans ht.2, le_rfl⟩ (fun s hs => (hin s hs).le)) t ht

/-- **Lyapunov stability depends only on the field near the equilibrium.** If `x₀` is Lyapunov stable for `g` and
`f = g` on a ball around `x₀`, then `x₀` is Lyapunov stable for `f`. -/
theorem IsLyapunovStable.of_eqOn_ball {f g : E → E} {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hfg : EqOn f g (ball x₀ r)) (hg : IsLyapunovStable g x₀) : IsLyapunovStable f x₀ := by
  intro ε hε
  set ε' := min ε (r / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  obtain ⟨δ, hδ, hst⟩ := hg ε' hε'0
  refine ⟨min δ ε', lt_min hδ hε'0, fun γ T h0 hγ => ?_⟩
  have hcont : ContinuousOn γ (Icc 0 T) := fun t ht => (hγ t ht).continuousWithinAt
  have hsol : ∀ s ∈ Icc 0 T, (∀ t ∈ Icc 0 s, dist (γ t) x₀ ≤ ε') →
      ∀ t ∈ Icc 0 s, HasDerivWithinAt γ (g (γ t)) (Icc 0 s) t := by
    intro s hs hle t ht
    have : dist (γ t) x₀ < r := lt_of_le_of_lt (hle t ht)
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    rw [← hfg (show γ t ∈ ball x₀ r from this)]
    exact (hγ t ⟨ht.1, ht.2.trans hs.2⟩).mono (Icc_subset_Icc_right hs.2)
  have hin : ∀ t ∈ Icc 0 T, dist (γ t) x₀ < ε' :=
    stays_in_ball hcont (lt_of_lt_of_le h0 (min_le_right _ _)) fun s hs hle =>
      hst γ s (lt_of_lt_of_le h0 (min_le_left _ _)) (hsol s hs hle) s ⟨hs.1, le_rfl⟩
  intro t ht
  exact lt_of_lt_of_le (hin t ht) (min_le_left _ _)

/-- A field of class `C¹` on an open set `U ∋ x₀` agrees near `x₀` with a field of class `C¹` on the whole space:
its product with a smooth bump function supported in `U` and equal to `1` near `x₀`. -/
theorem exists_contDiff_eventuallyEq [FiniteDimensional ℝ E] {f : E → E} {U : Set E} {x₀ : E} (hU : IsOpen U)
    (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ 1 f U) :
    ∃ g : E → E, ContDiff ℝ 1 g ∧ ∃ r > 0, EqOn f g (ball x₀ r) := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  let φ : ContDiffBump x₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  refine ⟨fun x => φ x • f x, ?_, R / 4, by positivity, fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact (φ.contDiff.contDiffAt).smul ((hf x hx).contDiffAt (hU.mem_nhds hx))
    · have hxt : x ∉ tsupport φ := by
        rw [φ.tsupport_eq]
        intro hxb
        exact hx (hRU (lt_of_le_of_lt (mem_closedBall.1 hxb) (show R / 2 < R by linarith)))
      have hz : (fun x => φ x • f x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hxt)] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  · simp [φ.one_of_mem_closedBall (mem_closedBall.2 (le_of_lt (mem_ball.1 hx)))]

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

/-- **Linearized instability on an open set (Berglund, Corollary 2.2.11).** For `f` of class `C¹` on an open set
`U ∋ x₀` with `f x₀ = 0`, if some complex eigenvalue of `Df(x₀)` has positive real part, then `x₀` is not Lyapunov
stable. The values of `f` outside `U` play no role. -/
theorem not_isLyapunovStable_of_re_pos_of_contDiffOn {f : (Fin n → ℝ) → Fin n → ℝ} {x₀ : Fin n → ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ 1 f U) (h0 : f x₀ = 0)
    (hre : ∃ μ, IsComplexEigenvalue (LinearMap.toMatrix' (fderiv ℝ f x₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) μ ∧
      0 < μ.re) :
    ¬ IsLyapunovStable f x₀ := by
  obtain ⟨g, hg, r, hr, hfg⟩ := exists_contDiff_eventuallyEq hU hx₀ hf
  have hev : g =ᶠ[𝓝 x₀] f := Filter.eventuallyEq_of_mem (ball_mem_nhds x₀ hr) fun x hx => (hfg hx).symm
  have hD : fderiv ℝ g x₀ = fderiv ℝ f x₀ := hev.fderiv_eq
  have hg0 : g x₀ = 0 := by rw [← hfg (mem_ball_self hr), h0]
  intro hst
  exact not_isLyapunovStable_of_re_pos hg hg0 (by rw [hD]; exact hre)
    (hst.of_eqOn_ball hr (fun x hx => (hfg hx).symm))

end Lightlike.ODE
