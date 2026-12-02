import Lightlike.ODE.StableManifold.Dichotomy
import Lightlike.ODE.StableManifold.Cutoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Lyapunov–Perron integrals

For an operator `S` with an exponential dichotomy (`ExpDichotomy`: projections `P_s`, `P_u` commuting with `S`, with
`‖e^{tS} P_s‖ ≤ K e^{−αt}` and `‖e^{−tS} P_u‖ ≤ K e^{−αt}` for `t ≥ 0`) and a bounded continuous `g`, the integrals

`J_s g τ = ∫_{−∞}^τ e^{(τ−s)S} P_s g(s) ds`, `J_u g τ = ∫_τ^0 e^{(τ−s)S} P_u g(s) ds`

converge, are bounded by `K M/α` when `‖g‖ ≤ M` (`norm_Js_le`, `norm_Ju_le`), and are continuous in `τ ≤ 0`
(`continuousOn_Js`, `continuousOn_Ju`). They are the two integral terms of the Lyapunov–Perron operator.
-/

namespace Lightlike.ODE

open MeasureTheory Set Filter Topology NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **An exponential dichotomy** for the linear flow `e^{tS}`. -/
structure ExpDichotomy (S : E →L[ℝ] E) where
  /-- The stable projection. -/
  Ps : E →L[ℝ] E
  /-- The unstable projection. -/
  Pu : E →L[ℝ] E
  sum : Ps + Pu = 1
  su : Ps * Pu = 0
  us : Pu * Ps = 0
  cs : Commute S Ps
  cu : Commute S Pu
  /-- The constant of the dichotomy. -/
  K : ℝ
  /-- The rate of the dichotomy. -/
  α : ℝ
  hK : 0 ≤ K
  hα : 0 < α
  bs : ∀ t : ℝ, 0 ≤ t → ‖exp (t • S) * Ps‖ ≤ K * Real.exp (-α * t)
  bu : ∀ t : ℝ, 0 ≤ t → ‖exp ((-t) • S) * Pu‖ ≤ K * Real.exp (-α * t)

variable {S : E →L[ℝ] E}

theorem exp_add_smul (S : E →L[ℝ] E) (a b : ℝ) : exp ((a + b) • S) = exp (a • S) * exp (b • S) := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ (E →L[ℝ] E)
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl S).smul_left a).smul_right b)

theorem continuous_exp_smul (S : E →L[ℝ] E) : Continuous fun t : ℝ => exp (t • S) := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ (E →L[ℝ] E)
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

namespace ExpDichotomy

variable (D : ExpDichotomy S)

/-- The stable kernel decays forward: `‖e^{(τ−s)S} P_s v‖ ≤ K e^{−α(τ−s)} ‖v‖` for `s ≤ τ`. -/
theorem norm_kernel_s_le {τ s : ℝ} (h : s ≤ τ) (v : E) :
    ‖exp ((τ - s) • S) (D.Ps v)‖ ≤ D.K * Real.exp (-D.α * (τ - s)) * ‖v‖ := by
  calc ‖exp ((τ - s) • S) (D.Ps v)‖ = ‖(exp ((τ - s) • S) * D.Ps) v‖ := rfl
    _ ≤ ‖exp ((τ - s) • S) * D.Ps‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ D.K * Real.exp (-D.α * (τ - s)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (D.bs (τ - s) (by linarith)) (norm_nonneg _)

/-- The unstable kernel decays backward: `‖e^{(τ−s)S} P_u v‖ ≤ K e^{−α(s−τ)} ‖v‖` for `τ ≤ s`. -/
theorem norm_kernel_u_le {τ s : ℝ} (h : τ ≤ s) (v : E) :
    ‖exp ((τ - s) • S) (D.Pu v)‖ ≤ D.K * Real.exp (-D.α * (s - τ)) * ‖v‖ := by
  have e : τ - s = -(s - τ) := by ring
  calc ‖exp ((τ - s) • S) (D.Pu v)‖ = ‖(exp ((-(s - τ)) • S) * D.Pu) v‖ := by rw [e]; rfl
    _ ≤ ‖exp ((-(s - τ)) • S) * D.Pu‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ D.K * Real.exp (-D.α * (s - τ)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (D.bu (s - τ) (by linarith)) (norm_nonneg _)

/-! ### The two integrals -/

/-- The stable Lyapunov–Perron integral `∫_{−∞}^τ e^{(τ−s)S} P_s g(s) ds`. -/
noncomputable def Js (g : ℝ → E) (τ : ℝ) : E := ∫ s in Iic τ, exp ((τ - s) • S) (D.Ps (g s))

/-- The unstable Lyapunov–Perron integral `∫_τ^0 e^{(τ−s)S} P_u g(s) ds`. -/
noncomputable def Ju (g : ℝ → E) (τ : ℝ) : E := ∫ s in τ..0, exp ((τ - s) • S) (D.Pu (g s))

variable {D} {g : ℝ → E} {M : ℝ}

theorem continuous_kernel_apply (P : E →L[ℝ] E) (hg : Continuous g) (τ : ℝ) :
    Continuous fun s => exp ((τ - s) • S) (P (g s)) :=
  ((continuous_exp_smul S).comp (continuous_const.sub continuous_id)).clm_apply (P.continuous.comp hg)

theorem integrableOn_Js (hg : Continuous g) (hM : ∀ s, ‖g s‖ ≤ M) (τ : ℝ) :
    IntegrableOn (fun s => exp ((τ - s) • S) (D.Ps (g s))) (Iic τ) := by
  have hb : IntegrableOn (fun s => D.K * M * Real.exp (-D.α * τ) * Real.exp (D.α * s)) (Iic τ) :=
    (integrableOn_exp_mul_Iic D.hα τ).const_mul _
  refine hb.mono' (continuous_kernel_apply D.Ps hg τ).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iic fun s hs => ?_)
  have h1 := D.norm_kernel_s_le hs (g s)
  have h2 : D.K * Real.exp (-D.α * (τ - s)) * ‖g s‖ ≤ D.K * Real.exp (-D.α * (τ - s)) * M :=
    mul_le_mul_of_nonneg_left (hM s) (by have := D.hK; positivity)
  have h3 : D.K * Real.exp (-D.α * (τ - s)) * M = D.K * M * Real.exp (-D.α * τ) * Real.exp (D.α * s) := by
    rw [show -D.α * (τ - s) = -D.α * τ + D.α * s by ring, Real.exp_add]; ring
  linarith

/-- **The stable integral is bounded**: `‖J_s g τ‖ ≤ K M / α`. -/
theorem norm_Js_le (hg : Continuous g) (hM : ∀ s, ‖g s‖ ≤ M) (hM0 : 0 ≤ M) (τ : ℝ) :
    ‖D.Js g τ‖ ≤ D.K * M / D.α := by
  have hb : IntegrableOn (fun s => D.K * M * Real.exp (-D.α * τ) * Real.exp (D.α * s)) (Iic τ) :=
    (integrableOn_exp_mul_Iic D.hα τ).const_mul _
  refine (norm_integral_le_of_norm_le hb (ae_restrict_of_forall_mem measurableSet_Iic fun s hs => ?_)).trans
    (le_of_eq ?_)
  · have h1 := D.norm_kernel_s_le hs (g s)
    have h2 : D.K * Real.exp (-D.α * (τ - s)) * ‖g s‖ ≤ D.K * Real.exp (-D.α * (τ - s)) * M :=
      mul_le_mul_of_nonneg_left (hM s) (by have := D.hK; positivity)
    have h3 : D.K * Real.exp (-D.α * (τ - s)) * M = D.K * M * Real.exp (-D.α * τ) * Real.exp (D.α * s) := by
      rw [show -D.α * (τ - s) = -D.α * τ + D.α * s by ring, Real.exp_add]; ring
    linarith
  · rw [integral_const_mul, integral_exp_mul_Iic D.hα τ]
    have : Real.exp (-D.α * τ) * Real.exp (D.α * τ) = 1 := by rw [← Real.exp_add]; simp
    calc D.K * M * Real.exp (-D.α * τ) * (Real.exp (D.α * τ) / D.α)
        = D.K * M * (Real.exp (-D.α * τ) * Real.exp (D.α * τ)) / D.α := by ring
      _ = D.K * M / D.α := by rw [this, mul_one]

/-- **The unstable integral is bounded** for `τ ≤ 0`: `‖J_u g τ‖ ≤ K M / α`. -/
theorem norm_Ju_le (hM : ∀ s, ‖g s‖ ≤ M) (hM0 : 0 ≤ M) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖D.Ju g τ‖ ≤ D.K * M / D.α := by
  have hα := D.hα
  have hb : IntervalIntegrable (fun s => D.K * M * Real.exp (-D.α * (s - τ))) volume τ 0 :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const)))).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le hτ (Eventually.of_forall fun s hs => ?_) hb).trans ?_
  · have h1 := D.norm_kernel_u_le hs.1.le (g s)
    have h2 : D.K * Real.exp (-D.α * (s - τ)) * ‖g s‖ ≤ D.K * Real.exp (-D.α * (s - τ)) * M :=
      mul_le_mul_of_nonneg_left (hM s) (by have := D.hK; positivity)
    linarith [show D.K * Real.exp (-D.α * (s - τ)) * M = D.K * M * Real.exp (-D.α * (s - τ)) by ring]
  · have hF : ∀ x ∈ uIcc τ 0, HasDerivAt (fun s => -(D.K * M / D.α) * Real.exp (-D.α * (s - τ)))
        (D.K * M * Real.exp (-D.α * (x - τ))) x := by
      intro x _
      have h := ((((hasDerivAt_id x).sub_const τ).const_mul (-D.α)).exp).const_mul (-(D.K * M / D.α))
      refine h.congr_deriv ?_
      simp only [id]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hb]
    have he : 0 < Real.exp (-D.α * (0 - τ)) := Real.exp_pos _
    have hKM : 0 ≤ D.K * M / D.α := by have := D.hK; positivity
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    nlinarith [mul_nonneg hKM he.le]

/-! ### Continuity in the endpoint -/

theorem kernel_apply_eq (P : E →L[ℝ] E) (τ s : ℝ) (v : E) :
    exp ((τ - s) • S) (P v) = exp (τ • S) (exp ((-s) • S) (P v)) := by
  rw [show τ - s = τ + -s by ring, exp_add_smul]; rfl

theorem integrableOn_Js0 (hg : Continuous g) (hM : ∀ s, ‖g s‖ ≤ M) :
    IntegrableOn (fun s => exp ((-s) • S) (D.Ps (g s))) (Iic 0) := by
  have hb : IntegrableOn (fun s => D.K * M * Real.exp (D.α * s)) (Iic 0) :=
    (integrableOn_exp_mul_Iic D.hα 0).const_mul _
  refine hb.mono' (((continuous_exp_smul S).comp continuous_neg).clm_apply
    (D.Ps.continuous.comp hg)).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Iic fun s hs => ?_)
  have h1 := D.norm_kernel_s_le (τ := 0) (s := s) hs (g s)
  rw [zero_sub] at h1
  have h2 : D.K * Real.exp (-D.α * -s) * ‖g s‖ ≤ D.K * Real.exp (-D.α * -s) * M :=
    mul_le_mul_of_nonneg_left (hM s) (by have := D.hK; positivity)
  have h3 : D.K * Real.exp (-D.α * -s) * M = D.K * M * Real.exp (D.α * s) := by
    rw [show -D.α * -s = D.α * s by ring]; ring
  linarith

/-- **The stable integral is continuous in `τ ≤ 0`.** -/
theorem continuousOn_Js (hg : Continuous g) (hM : ∀ s, ‖g s‖ ≤ M) : ContinuousOn (D.Js g) (Iic 0) := by
  set f0 : ℝ → E := fun s => exp ((-s) • S) (D.Ps (g s))
  have hf0c : Continuous f0 :=
    ((continuous_exp_smul S).comp continuous_neg).clm_apply (D.Ps.continuous.comp hg)
  have hI0 := integrableOn_Js0 (D := D) hg hM
  have heq : ∀ τ ∈ Iic (0 : ℝ), D.Js g τ =
      exp (τ • S) ((∫ s in Iic 0, f0 s) + ∫ s in (0 : ℝ)..τ, f0 s) := by
    intro τ hτ
    have hIτ : IntegrableOn f0 (Iic τ) := hI0.mono_set (Iic_subset_Iic.mpr hτ)
    have h1 : D.Js g τ = exp (τ • S) (∫ s in Iic τ, f0 s) := by
      unfold Js
      simp_rw [kernel_apply_eq D.Ps τ]
      exact (exp (τ • S)).integral_comp_comm hIτ
    rw [h1]
    congr 1
    have h2 := intervalIntegral.integral_Iic_sub_Iic hIτ hI0
    rw [intervalIntegral.integral_symm] at h2
    calc ∫ s in Iic τ, f0 s = (∫ s in Iic 0, f0 s) - ((∫ s in Iic 0, f0 s) - ∫ s in Iic τ, f0 s) := by abel
      _ = (∫ s in Iic 0, f0 s) - -∫ s in (0 : ℝ)..τ, f0 s := by rw [h2]
      _ = (∫ s in Iic 0, f0 s) + ∫ s in (0 : ℝ)..τ, f0 s := by abel
  refine ContinuousOn.congr ?_ heq
  exact ((continuous_exp_smul S).clm_apply (continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b => hf0c.intervalIntegrable a b) 0))).continuousOn

/-- **The unstable integral is continuous.** -/
theorem continuous_Ju (hg : Continuous g) : Continuous (D.Ju g) := by
  set f1 : ℝ → E := fun s => exp ((-s) • S) (D.Pu (g s))
  have hf1c : Continuous f1 :=
    ((continuous_exp_smul S).comp continuous_neg).clm_apply (D.Pu.continuous.comp hg)
  have heq : D.Ju g = fun τ => exp (τ • S) (-∫ s in (0 : ℝ)..τ, f1 s) := by
    funext τ
    unfold Ju
    simp_rw [kernel_apply_eq D.Pu τ]
    rw [(exp (τ • S)).intervalIntegral_comp_comm (hf1c.intervalIntegrable τ 0), intervalIntegral.integral_symm]
  rw [heq]
  exact (continuous_exp_smul S).clm_apply
    (intervalIntegral.continuous_primitive (fun a b => hf1c.intervalIntegrable a b) 0).neg

end ExpDichotomy



end Lightlike.ODE
