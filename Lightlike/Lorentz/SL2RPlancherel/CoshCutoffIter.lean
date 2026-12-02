import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.CoshCutoff

/-!
# Compactly supported approximation by functions of `cosh t`, with `k` derivatives

The `C^k` form of `exists_cosh_cutoff_approx`: a smooth even `h` vanishing for `|t| > T₀` is approximated by `P ∘ cosh`,
`P` smooth with compact support, with `h - P ∘ cosh` vanishing for `|t| > T` and bounded with its first `k` derivatives
by `C ε` (`exists_cosh_cutoff_approx_iter`).

The derivative in the variable `v = cosh t` is `D_v = (1/sinh t) d/dt`. An odd smooth `f` is `g · sinh` with `g` even and
smooth (`exists_smooth_div_sinh`): `f(t) = t ∫₀¹ f'(st) ds` and `sinh t = t ∫₀¹ cosh(st) ds`, and the moments
`t ↦ ∫₀¹ sⁿ ψ(ts) ds` of a smooth `ψ` are smooth (`contDiff_cMom`, differentiation under the integral). Hence `h` has a
chain `e₀ = h, e_j' = e_{j+1} sinh` of even smooth functions (`exists_cosh_chain`), all vanishing for `|t| > T₀`.
Weierstrass' theorem in `v` approximates `e_k`, and `k` antiderivatives in `v`, fixed at `v = cosh T` where every `e_j`
vanishes, give a polynomial `q` with `q^{(j)} ∘ cosh` close to `e_j` (mean value theorem in `t`, `d/dt = sinh · D_v`).
The derivatives of `h - q ∘ cosh` are combinations of the errors `e_j - q^{(j)} ∘ cosh` with universal smooth
coefficients (`iteratedDeriv_eq_sum_cCoef`), and the cutoff in `v` is the one of the `k = 1` case.
-/

open Set Real Polynomial Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

/-- The moment `t ↦ ∫₀¹ sⁿ ψ(t s) ds`. -/
def cMom (ψ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, s ^ n * ψ (t * s)

/-- **Differentiation of a moment** under the integral sign. -/
theorem hasDerivAt_cMom (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (n : ℕ) (t₀ : ℝ) :
    HasDerivAt (cMom ψ n) (cMom (deriv ψ) (n + 1) t₀) t₀ := by
  have hc : Continuous ψ := hψ.continuous
  have hdc : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  have hd : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ) (|t₀| + 1)).exists_bound_of_continuousOn
    hdc.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (x₀ := t₀) (bound := fun _ => B)
    (F := fun x s => s ^ n * ψ (x * s)) (F' := fun x s => s ^ (n + 1) * deriv ψ (x * s))
    (Metric.ball_mem_nhds t₀ one_pos)
    (Eventually.of_forall fun x => ((continuous_pow n).mul (hc.comp (continuous_const.mul
      continuous_id))).aestronglyMeasurable)
    (((continuous_pow n).mul (hc.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    (((continuous_pow (n + 1)).mul (hdc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun s hs x hx => by
      rw [uIoc_of_le zero_le_one] at hs
      have hx' : |x| ≤ |t₀| + 1 := by
        have := Metric.mem_ball.1 hx
        rw [Real.dist_eq] at this
        have := abs_sub_abs_le_abs_sub x t₀
        linarith
      have hxs : x * s ∈ Metric.closedBall (0 : ℝ) (|t₀| + 1) := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hs.1]
        nlinarith [abs_nonneg x, hs.2]
      have h1 := hB _ hxs
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hs.1]
      rw [Real.norm_eq_abs] at h1
      calc s ^ (n + 1) * |deriv ψ (x * s)| ≤ 1 * B :=
            mul_le_mul (pow_le_one₀ hs.1.le hs.2) h1 (abs_nonneg _) zero_le_one
        _ = B := one_mul B)
    intervalIntegrable_const
    (Eventually.of_forall fun s _ x _ => by
      have := ((hd (x * s)).hasDerivAt.comp x ((hasDerivAt_id x).mul_const s)).const_mul (s ^ n)
      exact this.congr_deriv (by ring))
  exact key.2

lemma contDiff_iterate_deriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (j : ℕ) : ContDiff ℝ ∞ (deriv^[j] ψ) :=
  hψ.iterate_deriv j

/-- The iterated derivatives of a moment. -/
theorem iteratedDeriv_cMom {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (n : ℕ) :
    ∀ j, iteratedDeriv j (cMom ψ n) = cMom (deriv^[j] ψ) (n + j)
  | 0 => by simp
  | j + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_cMom hψ n j]
    funext t
    rw [(hasDerivAt_cMom _ ((contDiff_iterate_deriv hψ j).of_le (by simp)) _ t).deriv,
      Function.iterate_succ_apply', add_assoc]

/-- **The moments of a smooth function are smooth.** -/
theorem contDiff_cMom {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (n : ℕ) : ContDiff ℝ ∞ (cMom ψ n) := by
  refine contDiff_of_differentiable_iteratedDeriv (n := ⊤) fun m _ => ?_
  rw [iteratedDeriv_cMom hψ n m]
  exact fun t => (hasDerivAt_cMom _ ((contDiff_iterate_deriv hψ m).of_le (by simp)) _ t).differentiableAt

/-- **An odd smooth function is an even smooth function times `sinh`.** -/
theorem exists_smooth_div_sinh (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (ho : ∀ t, f (-t) = -f t) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, g (-t) = g t) ∧ ∀ t, f t = g t * Real.sinh t := by
  have hf0 : f 0 = 0 := by have := ho 0; simp only [neg_zero] at this; linarith
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hde : ∀ t, deriv f (-t) = deriv f t := by
    intro t
    have h1 : f = fun x => -f (-x) := funext fun x => by rw [ho, neg_neg]
    have h2 : deriv f t = deriv (fun x => -f (-x)) t := by rw [← h1]
    rw [h2, deriv.fun_neg, deriv_comp_neg, neg_neg]
  set m := cMom (deriv f) 0 with hm
  set c := cMom Real.cosh 0 with hc
  have hmc : ContDiff ℝ ∞ m := contDiff_cMom hd 0
  have hcc : ContDiff ℝ ∞ c := contDiff_cMom Real.contDiff_cosh 0
  have hc1 : ∀ t, 1 ≤ c t := by
    intro t
    have hcont : Continuous fun s : ℝ => s ^ 0 * Real.cosh (t * s) := by fun_prop
    have : ∫ s in (0 : ℝ)..1, (1 : ℝ) ≤ ∫ s in (0 : ℝ)..1, s ^ 0 * Real.cosh (t * s) :=
      intervalIntegral.integral_mono_on (by norm_num) (by simp) (hcont.intervalIntegrable 0 1)
        (fun s _ => by rw [pow_zero, one_mul]; exact Real.one_le_cosh _)
    simpa [hc, cMom] using this
  have hcne : ∀ t, c t ≠ 0 := fun t => (lt_of_lt_of_le one_pos (hc1 t)).ne'
  have hfm : ∀ t, f t = t * m t := by
    intro t
    have := sub_eq_mul_integral f t (hf.of_le (by simp))
    rw [hf0, sub_zero] at this
    simpa [hm, cMom] using this
  have hsc : ∀ t, Real.sinh t = t * c t := by
    intro t
    have := sub_eq_mul_integral Real.sinh t Real.contDiff_sinh
    rw [Real.deriv_sinh, Real.sinh_zero, sub_zero] at this
    simpa [hc, cMom] using this
  refine ⟨fun t => m t / c t, hmc.div hcc hcne, fun t => ?_, fun t => ?_⟩
  · simp only [hm, hc, cMom, pow_zero, one_mul, neg_mul, hde, Real.cosh_neg]
  · show f t = m t / c t * Real.sinh t
    rw [hfm, hsc]
    field_simp [hcne t]

/-- The derivative of an even smooth function is an even smooth function times `sinh`. -/
theorem exists_deriv_eq_mul_sinh (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (he : ∀ t, h (-t) = h t) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, g (-t) = g t) ∧ ∀ t, deriv h t = g t * Real.sinh t := by
  refine exists_smooth_div_sinh (deriv h) (contDiff_infty_iff_deriv.1 hh).2 fun t => ?_
  have h1 : h = fun x => h (-x) := funext fun x => (he x).symm
  have h2 : deriv h (-t) = deriv (fun x => h (-x)) (-t) := by rw [← h1]
  rw [h2, deriv_comp_neg, neg_neg]

/-- **The chain of `D_v`-derivatives**: `e₀ = h`, `e_j' = e_{j+1} sinh`, all even and smooth. -/
theorem exists_cosh_chain (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (he : ∀ t, h (-t) = h t) :
    ∃ e : ℕ → ℝ → ℝ, e 0 = h ∧ (∀ j, ContDiff ℝ ∞ (e j)) ∧ (∀ j t, e j (-t) = e j t) ∧
      ∀ j t, deriv (e j) t = e (j + 1) t * Real.sinh t := by
  let Sm := {f : ℝ → ℝ // ContDiff ℝ ∞ f ∧ ∀ t, f (-t) = f t}
  have step : ∀ f : Sm, ∃ g : Sm, ∀ t, deriv f.1 t = g.1 t * Real.sinh t := fun f => by
    obtain ⟨g, hg, hge, hgd⟩ := exists_deriv_eq_mul_sinh f.1 f.2.1 f.2.2
    exact ⟨⟨g, hg, hge⟩, hgd⟩
  choose N hN using step
  let E : ℕ → Sm := fun j => N^[j] ⟨h, hh, he⟩
  refine ⟨fun j => (E j).1, rfl, fun j => (E j).2.1, fun j => (E j).2.2, fun j t => ?_⟩
  show deriv (E j).1 t = (N^[j + 1] ⟨h, hh, he⟩).1 t * Real.sinh t
  rw [Function.iterate_succ_apply']
  exact hN (E j) t

/-- The chain vanishes where `h` vanishes on a neighbourhood. -/
theorem cosh_chain_zero {h : ℝ → ℝ} {e : ℕ → ℝ → ℝ} (h0 : e 0 = h)
    (hd : ∀ j t, deriv (e j) t = e (j + 1) t * Real.sinh t) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ t, R < |t| → h t = 0) : ∀ j t, R < |t| → e j t = 0
  | 0, t, ht => by rw [h0]; exact hs t ht
  | j + 1, t, ht => by
    have hev : ∀ᶠ s in 𝓝 t, R < |s| := (isOpen_lt continuous_const continuous_abs).mem_nhds ht
    have hz : e j =ᶠ[𝓝 t] fun _ => (0 : ℝ) := hev.mono fun s hs' => cosh_chain_zero h0 hd hR hs j s hs'
    have h1 := hd j t
    rw [hz.deriv_eq, deriv_const] at h1
    have hsinh : Real.sinh t ≠ 0 := by
      rw [Ne, Real.sinh_eq_zero]; intro h'; rw [h', abs_zero] at ht; linarith
    exact (mul_eq_zero.1 h1.symm).resolve_right hsinh

/-- A polynomial antiderivative vanishing at `V`. -/
def polyAnti (V : ℝ) (p : ℝ[X]) : ℝ[X] :=
  (exists_polynomial_derivative_eq p).choose - C ((exists_polynomial_derivative_eq p).choose.eval V)

lemma derivative_polyAnti (V : ℝ) (p : ℝ[X]) : derivative (polyAnti V p) = p := by
  rw [polyAnti, derivative_sub, derivative_C, sub_zero, (exists_polynomial_derivative_eq p).choose_spec]

lemma eval_polyAnti (V : ℝ) (p : ℝ[X]) : (polyAnti V p).eval V = 0 := by
  rw [polyAnti, eval_sub, eval_C, sub_self]

/-- The iterated antiderivatives of `p` vanishing at `V`. -/
def polyAntiIter (V : ℝ) (p : ℝ[X]) : ℕ → ℝ[X]
  | 0 => p
  | m + 1 => polyAnti V (polyAntiIter V p m)

/-- **Approximation of a `D_v`-chain** by the derivatives in `v` of one polynomial: on `[-T, T]`,
`|e_j - q_j ∘ cosh| ≤ (2T sinh T + 1)^k δ` for `j ≤ k`, with `q_j' = q_{j+1}`. -/
theorem exists_poly_chain_approx (e : ℕ → ℝ → ℝ) (hc : ∀ j, ContDiff ℝ ∞ (e j))
    (hev : ∀ j t, e j (-t) = e j t) (hd : ∀ j t, deriv (e j) t = e (j + 1) t * Real.sinh t) (k : ℕ)
    {T : ℝ} (hT : 0 ≤ T) (hzero : ∀ j, e j T = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : ℕ → ℝ[X], (∀ j < k, derivative (Q j) = Q (j + 1)) ∧
      ∀ j ≤ k, ∀ t ∈ Icc (-T) T, |e j t - (Q j).eval (Real.cosh t)| ≤ (2 * T * Real.sinh T + 1) ^ k * δ := by
  set V := Real.cosh T
  set S := Real.sinh T
  have hS0 : 0 ≤ S := Real.sinh_nonneg_iff.2 hT
  set L := 2 * T * S + 1 with hL
  have hL1 : 1 ≤ L := by nlinarith [mul_nonneg hT hS0]
  have hKc : ContinuousOn (fun v => e k (Real.arcosh v)) (Icc 1 V) :=
    (hc k).continuous.comp_continuousOn (Real.continuousOn_arcosh.mono Icc_subset_Ici_self)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 1 V _ hKc δ hδ
  set qs := polyAntiIter V p
  refine ⟨fun j => qs (k - j), fun j hj => ?_, ?_⟩
  · show derivative (qs (k - j)) = qs (k - (j + 1))
    rw [show k - j = (k - (j + 1)) + 1 by omega]
    exact derivative_polyAnti V _
  have habs : ∀ x ∈ Icc (-T) T, |x| ≤ T := fun x hx => abs_le.2 ⟨hx.1, hx.2⟩
  have hcosh : ∀ x ∈ Icc (-T) T, Real.cosh x ∈ Icc 1 V := fun x hx =>
    ⟨Real.one_le_cosh x, Real.cosh_le_cosh.2 (by rw [abs_of_nonneg hT]; exact habs x hx)⟩
  have hkx : ∀ j x, e j (Real.arcosh (Real.cosh x)) = e j x := by
    intro j x
    rw [← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg x)]
    rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
    · rw [h1, hev]
  -- the error at depth `m` from the top
  have herr : ∀ m ≤ k, ∀ t ∈ Icc (-T) T, |e (k - m) t - (qs m).eval (Real.cosh t)| ≤ L ^ m * δ := by
    intro m
    induction m with
    | zero =>
      intro _ t ht
      have := hp _ (hcosh t ht)
      rw [hkx] at this
      rw [abs_sub_comm, pow_zero, one_mul]
      simpa [qs, polyAntiIter] using this.le
    | succ m ih =>
      intro hm t ht
      set f := fun s => e (k - (m + 1)) s - (qs (m + 1)).eval (Real.cosh s) with hf
      have hfd : ∀ x, HasDerivAt f ((e (k - m) x - (qs m).eval (Real.cosh x)) * Real.sinh x) x := by
        intro x
        have h1 : HasDerivAt (e (k - (m + 1))) (e (k - m) x * Real.sinh x) x := by
          have := ((hc (k - (m + 1))).differentiable (by simp) x).hasDerivAt
          rw [hd, show k - (m + 1) + 1 = k - m by omega] at this
          exact this
        have h2 : HasDerivAt (fun s => (qs (m + 1)).eval (Real.cosh s)) ((qs m).eval (Real.cosh x) * Real.sinh x) x := by
          have := ((qs (m + 1)).hasDerivAt (Real.cosh x)).comp x (Real.hasDerivAt_cosh x)
          rwa [show qs (m + 1) = polyAnti V (qs m) from rfl, derivative_polyAnti] at this
        convert h1.sub h2 using 1
        ring
      have hT' : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
      have hfT : f T = 0 := by
        show e (k - (m + 1)) T - (polyAnti V (qs m)).eval V = 0
        rw [hzero, eval_polyAnti, sub_zero]
      have := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (C := L ^ m * δ * S)
        (fun x _ => (hfd x).differentiableAt)
        (fun x hx => by
          rw [(hfd x).deriv, Real.norm_eq_abs, abs_mul]
          have h2 : |Real.sinh x| ≤ S := by
            rw [Real.abs_sinh]; exact Real.sinh_le_sinh.2 (habs x hx)
          exact mul_le_mul (ih (by omega) x hx) h2 (abs_nonneg _) (by positivity))
        (convex_Icc (-T) T) hT' ht
      rw [hfT, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
      have hd2 : |t - T| ≤ 2 * T := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      calc |f t| ≤ L ^ m * δ * S * |t - T| := this
        _ ≤ L ^ m * δ * S * (2 * T) := mul_le_mul_of_nonneg_left hd2 (by positivity)
        _ = L ^ m * δ * (2 * T * S) := by ring
        _ ≤ L ^ m * δ * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = L ^ (m + 1) * δ := by ring
  intro j hj t ht
  have := herr (k - j) (by omega) t ht
  rw [show k - (k - j) = j by omega] at this
  exact this.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) hδ.le)

/-- The universal coefficients of the iterated derivatives along a `D_v`-chain:
`a_{0,i} = [i = 0]`, `a_{j+1,i} = a_{j,i}' + a_{j,i-1} sinh`. -/
def cCoef : ℕ → ℕ → ℝ → ℝ
  | 0, i => fun _ => if i = 0 then 1 else 0
  | j + 1, i => fun t => deriv (cCoef j i) t + (if i = 0 then 0 else cCoef j (i - 1) t * Real.sinh t)

theorem contDiff_cCoef : ∀ j i, ContDiff ℝ ∞ (cCoef j i)
  | 0, i => contDiff_const
  | j + 1, i => by
    refine ((contDiff_infty_iff_deriv.1 (contDiff_cCoef j i)).2).add ?_
    split_ifs
    · exact contDiff_const
    · exact (contDiff_cCoef j (i - 1)).mul Real.contDiff_sinh

lemma deriv_zero_fun' (t : ℝ) : deriv (0 : ℝ → ℝ) t = 0 := by
  rw [show (0 : ℝ → ℝ) = fun _ => 0 from rfl, deriv_const]

theorem cCoef_eq_zero : ∀ j i, j < i → cCoef j i = 0
  | 0, i, h => funext fun _ => by simp [cCoef, show i ≠ 0 by omega]
  | j + 1, i, h => by
    funext t
    simp only [cCoef, cCoef_eq_zero j i (by omega), cCoef_eq_zero j (i - 1) (by omega), Pi.zero_apply,
      deriv_zero_fun', zero_mul, ite_self, add_zero]

/-- **The iterated derivatives along a `D_v`-chain**: if `u_i' = u_{i+1} sinh` for `i < N`, then for `j ≤ N`
`(u₀)^{(j)} = Σ_{i ≤ j} a_{j,i} u_i`. -/
theorem iteratedDeriv_eq_sum_cCoef (u : ℕ → ℝ → ℝ) (N : ℕ) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hd : ∀ i < N, ∀ t, deriv (u i) t = u (i + 1) t * Real.sinh t) :
    ∀ j ≤ N, iteratedDeriv j (u 0) = fun t => ∑ i ∈ Finset.range (j + 1), cCoef j i t * u i t := by
  intro j
  induction j with
  | zero => intro _; funext t; simp [cCoef]
  | succ j ih =>
    intro hj
    rw [iteratedDeriv_succ, ih (by omega)]
    funext t
    have hder : ∀ i ∈ Finset.range (j + 1), HasDerivAt (fun t => cCoef j i t * u i t)
        (deriv (cCoef j i) t * u i t + cCoef j i t * Real.sinh t * u (i + 1) t) t := by
      intro i hi
      have h1 := ((contDiff_cCoef j i).differentiable (by simp) t).hasDerivAt
      have h2 := ((hu i).differentiable (by simp) t).hasDerivAt
      rw [hd i (by simp at hi; omega)] at h2
      exact (h1.mul h2).congr_deriv (by ring)
    rw [(HasDerivAt.fun_sum hder).deriv, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun i => cCoef (j + 1) i t * u i t)]
    simp only [cCoef, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun i => (if i = 0 then (0 : ℝ) else cCoef j (i - 1) t * Real.sinh t) * u i t),
      cCoef_eq_zero j (j + 1) (by omega)]
    simp only [Nat.add_sub_cancel, show ∀ i : ℕ, i + 1 ≠ 0 from fun i => Nat.succ_ne_zero i, ↓reduceIte,
      Finset.sum_range_succ, deriv_zero_fun', zero_mul, add_zero]
    ring

lemma iteratedDeriv_zero_fun' : ∀ j, iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) = fun _ => 0
  | 0 => by simp
  | j + 1 => by rw [iteratedDeriv_succ, iteratedDeriv_zero_fun' j]; funext t; simp

/-- **Cutoff approximation by `P ∘ cosh` with `k` derivatives**: a smooth even `h`, vanishing for `|t| > T₀`, is
approximated by `P ∘ cosh` with `P` smooth of compact support. The error `h - P ∘ cosh` vanishes for `|t| > T`, and it
and its first `k` derivatives are bounded by `C ε`; `T` and `C` do not depend on `ε`. -/
theorem exists_cosh_cutoff_approx_iter (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (he : ∀ t, h (-t) = h t)
    (T0 : ℝ) (hs : ∀ t, T0 < |t| → h t = 0) (k : ℕ) :
    ∃ T C : ℝ, 0 ≤ T ∧ 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧
      HasCompactSupport P ∧ ∀ t : ℝ, (T < |t| → h t - P (Real.cosh t) = 0) ∧
        ∀ j ≤ k, |iteratedDeriv j h t - iteratedDeriv j (fun s => P (Real.cosh s)) t| ≤ C * ε := by
  obtain ⟨e, he0, hec, hee, hed⟩ := exists_cosh_chain h hh he
  set R : ℝ := max T0 0 with hRdef
  have hR0 : 0 ≤ R := le_max_right _ _
  have hsR : ∀ t, R < |t| → h t = 0 := fun t ht => hs t (lt_of_le_of_lt (le_max_left _ _) ht)
  have hez := cosh_chain_zero he0 hed hR0 hsR
  set V : ℝ := Real.cosh R with hV
  have hV1 : 1 ≤ V := Real.one_le_cosh R
  let X : ContDiffBump (0 : ℝ) := ⟨V + 1, V + 2, by linarith, by linarith⟩
  have hXc : ContDiff ℝ ∞ X := X.contDiff
  have hXs : HasCompactSupport X := X.hasCompactSupport
  set T : ℝ := Real.arcosh (V + 2) with hT
  have hcT : Real.cosh T = V + 2 := Real.cosh_arcosh (by linarith)
  have hT0 : 0 ≤ T := Real.arcosh_nonneg (by linarith)
  have hRT : R < T := by
    have : Real.cosh R < Real.cosh T := by rw [hcT]; linarith
    have h2 := Real.cosh_lt_cosh.1 this
    rwa [abs_of_nonneg hR0, abs_of_nonneg hT0] at h2
  have hzT : ∀ j, e j T = 0 := fun j => hez j T (by rw [abs_of_nonneg hT0]; exact hRT)
  set S : ℝ := Real.sinh T
  set L : ℝ := 2 * T * S + 1
  have hS0 : 0 ≤ S := Real.sinh_nonneg_iff.2 hT0
  have hL0 : 0 ≤ L := by positivity
  -- bounds of the universal coefficients and of the cutoff on `[-T, T]`
  have hAex : ∀ j i, ∃ A, ∀ t ∈ Icc (-T) T, ‖cCoef j i t‖ ≤ A := fun j i =>
    (isCompact_Icc).exists_bound_of_continuousOn (contDiff_cCoef j i).continuous.continuousOn
  choose A hA using hAex
  set Atot : ℝ := ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1), |A j i|
  have hAle : ∀ j ≤ k, ∀ i ≤ k, ∀ t ∈ Icc (-T) T, |cCoef j i t| ≤ Atot := by
    intro j hj i hi t ht
    have h1 : |A j i| ≤ ∑ i' ∈ Finset.range (k + 1), |A j i'| :=
      Finset.single_le_sum (f := fun i' => |A j i'|) (fun _ _ => abs_nonneg _) (by simp; omega)
    have h2 : ∑ i' ∈ Finset.range (k + 1), |A j i'| ≤ Atot :=
      Finset.single_le_sum (f := fun j' => ∑ i' ∈ Finset.range (k + 1), |A j' i'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (by simp; omega)
    exact ((Real.norm_eq_abs _ ▸ hA j i t ht).trans (le_abs_self _)).trans (h1.trans h2)
  have hAtot0 : 0 ≤ Atot := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Xc : ℝ → ℝ := fun s => X (Real.cosh s)
  have hXcc : ContDiff ℝ ∞ Xc := hXc.comp Real.contDiff_cosh
  have hBex : ∀ m, ∃ B, ∀ t ∈ Icc (-T) T, ‖iteratedDeriv m Xc t‖ ≤ B := fun m =>
    (isCompact_Icc).exists_bound_of_continuousOn
      (hXcc.continuous_iteratedDeriv m (by simp)).continuousOn
  choose BX hBX using hBex
  set Btot : ℝ := ∑ m ∈ Finset.range (k + 1), |BX m|
  have hBle : ∀ m ≤ k, ∀ t ∈ Icc (-T) T, ‖iteratedDeriv m Xc t‖ ≤ Btot := by
    intro m hm t ht
    exact ((hBX m t ht).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun m' => |BX m'|) (fun _ _ => abs_nonneg _) (by simp; omega))
  have hBtot0 : 0 ≤ Btot := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set E1 : ℝ := (k + 1) * (Atot * L ^ k)
  have hE10 : 0 ≤ E1 := by positivity
  refine ⟨T, E1 * (1 + 2 ^ k * Btot), hT0, by positivity, fun ε hε => ?_⟩
  obtain ⟨Q, hQd, hQb⟩ := exists_poly_chain_approx e hec hee hed k hT0 hzT hε
  have hqc := contDiff_polynomial_eval (Q 0)
  refine ⟨fun v => (Q 0).eval v * X v, hqc.mul hXc,
    HasCompactSupport.mul_left (f := fun v : ℝ => (Q 0).eval v) (f' := X) hXs, fun t => ?_⟩
  -- the errors along the chain
  set err : ℕ → ℝ → ℝ := fun i s => e i s - (Q i).eval (Real.cosh s) with herr
  have herrc : ∀ i, ContDiff ℝ ∞ (err i) := fun i =>
    (hec i).sub ((contDiff_polynomial_eval (Q i)).comp Real.contDiff_cosh)
  have herrd : ∀ i < k, ∀ t, deriv (err i) t = err (i + 1) t * Real.sinh t := by
    intro i hi t
    have h1 := ((hec i).differentiable (by simp) t).hasDerivAt
    rw [hed] at h1
    have h2 := ((Q i).hasDerivAt (Real.cosh t)).comp t (Real.hasDerivAt_cosh t)
    rw [hQd i hi] at h2
    have h3 : HasDerivAt (err i) (e (i + 1) t * Real.sinh t - (Q (i + 1)).eval (Real.cosh t) * Real.sinh t) t :=
      h1.sub h2
    rw [h3.deriv]
    simp only [herr]
    ring
  have hstr := iteratedDeriv_eq_sum_cCoef err k herrc herrd
  have hE : ∀ j ≤ k, ∀ t ∈ Icc (-T) T, |iteratedDeriv j (err 0) t| ≤ E1 * ε := by
    intro j hj t ht
    rw [hstr j hj]
    calc |∑ i ∈ Finset.range (j + 1), cCoef j i t * err i t|
        ≤ ∑ i ∈ Finset.range (j + 1), |cCoef j i t * err i t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (j + 1), Atot * (L ^ k * ε) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ j := by simp at hi; omega
          rw [abs_mul]
          exact mul_le_mul (hAle j hj i (by omega) t ht) (hQb i (by omega) t ht) (abs_nonneg _) hAtot0
      _ = (j + 1) * (Atot * (L ^ k * ε)) := by simp
      _ ≤ (k + 1) * (Atot * (L ^ k * ε)) := by
          gcongr
      _ = E1 * ε := by ring
  have hC1 : E1 * ε ≤ E1 * (1 + 2 ^ k * Btot) * ε := by
    have : E1 ≤ E1 * (1 + 2 ^ k * Btot) := le_mul_of_one_le_right hE10 (by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k])
    nlinarith
  have hXzero : ∀ s : ℝ, T ≤ |s| → X (Real.cosh s) = 0 := by
    intro s hs'
    apply X.zero_of_le_dist
    have : Real.cosh T ≤ Real.cosh s := Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg hT0])
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.cosh_pos s)]
    show V + 2 ≤ _
    linarith
  have hhzero : ∀ s : ℝ, T < |s| → h s = 0 := fun s hs' => hsR s (lt_trans hRT hs')
  beta_reduce
  by_cases hout : T < |t|
  · have hev : ∀ᶠ s in 𝓝 t, T < |s| := (isOpen_lt continuous_const continuous_abs).mem_nhds hout
    have e1 : h =ᶠ[𝓝 t] fun _ => (0 : ℝ) := hev.mono fun s hs' => hhzero s hs'
    have e2 : (fun s => (Q 0).eval (Real.cosh s) * X (Real.cosh s)) =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      hev.mono fun s hs' => by simp [hXzero s hs'.le]
    refine ⟨fun _ => by rw [hhzero t hout, hXzero t hout.le]; simp, fun j _ => ?_⟩
    rw [(e1.iteratedDeriv j).eq_of_nhds, (e2.iteratedDeriv j).eq_of_nhds, iteratedDeriv_zero_fun']
    simp only [sub_self, abs_zero]
    positivity
  · push Not at hout
    have ht : t ∈ Icc (-T) T := abs_le.1 hout
    refine ⟨fun h' => absurd h' (not_lt.2 hout), fun j hj => ?_⟩
    by_cases hin : Real.cosh t < V + 1
    · have hev : ∀ᶠ s in 𝓝 t, X (Real.cosh s) = 1 :=
        (Real.continuous_cosh.tendsto t).eventually
          (X.eventuallyEq_one_of_mem_ball (by
            rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t)]
            exact hin)) |>.mono fun s hs' => by simpa using hs'
      have e2 : (fun s => (Q 0).eval (Real.cosh s) * X (Real.cosh s)) =ᶠ[𝓝 t]
          fun s => (Q 0).eval (Real.cosh s) := hev.mono fun s hs' => by simp [hs']
      rw [(e2.iteratedDeriv j).eq_of_nhds]
      have hsub := iteratedDeriv_fun_sub (n := j) (x := t) (f := h)
        (g := fun s => (Q 0).eval (Real.cosh s)) (hh.contDiffAt.of_le (by simp))
        (((contDiff_polynomial_eval (Q 0)).comp Real.contDiff_cosh).contDiffAt.of_le (by simp))
      rw [← hsub]
      have : (fun s => h s - (Q 0).eval (Real.cosh s)) = err 0 := by
        funext s; simp only [herr, he0]
      rw [this]
      exact (hE j hj t ht).trans hC1
    · push Not at hin
      have hRt : R < |t| := by
        have : Real.cosh R < Real.cosh t := by linarith
        have h2 := Real.cosh_lt_cosh.1 this
        rwa [abs_of_nonneg hR0] at h2
      have hev : ∀ᶠ s in 𝓝 t, R < |s| := (isOpen_lt continuous_const continuous_abs).mem_nhds hRt
      have e1 : h =ᶠ[𝓝 t] fun _ => (0 : ℝ) := hev.mono fun s hs' => hsR s hs'
      rw [(e1.iteratedDeriv j).eq_of_nhds, iteratedDeriv_zero_fun', zero_sub, abs_neg]
      have ef : (fun s => (Q 0).eval (Real.cosh s)) =ᶠ[𝓝 t] fun s => -(err 0 s) :=
        hev.mono fun s hs' => by simp only [herr, he0, hsR s hs', zero_sub, neg_neg]
      have hfi : ∀ i ≤ k, ‖iteratedDeriv i (fun s => (Q 0).eval (Real.cosh s)) t‖ ≤ E1 * ε := by
        intro i hi
        rw [(ef.iteratedDeriv i).eq_of_nhds, iteratedDeriv_fun_neg, norm_neg, Real.norm_eq_abs]
        exact hE i hi t ht
      have hL := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞)
        ((contDiff_polynomial_eval (Q 0)).comp Real.contDiff_cosh) hXcc t (n := j) (by simp)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hL
      simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hL
      rw [← Real.norm_eq_abs]
      calc ‖iteratedDeriv j (fun s => (Q 0).eval (Real.cosh s) * X (Real.cosh s)) t‖
          ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              ‖iteratedDeriv i (fun s => (Q 0).eval (Real.cosh s)) t‖ * ‖iteratedDeriv (j - i) Xc t‖ := hL
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (E1 * ε) * Btot := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i ≤ j := by simp at hi; omega
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hfi i (by omega)) (by positivity))
              (hBle (j - i) (by omega) t ht) (norm_nonneg _) (by positivity)
        _ = 2 ^ j * (E1 * ε) * Btot := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            congr 2
            exact_mod_cast Nat.sum_range_choose j
        _ ≤ 2 ^ k * (E1 * ε) * Btot := by
            gcongr
            · exact one_le_two
        _ ≤ E1 * (1 + 2 ^ k * Btot) * ε := by nlinarith [pow_pos (two_pos (α := ℝ)) k, mul_nonneg hE10 hε.le]

end Lightlike.Lorentz.SL2RPlancherel
