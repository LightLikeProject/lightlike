import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddGroupCoeff
import Lightlike.Lorentz.SL2ROddPlancherel.OddPairSteps
import Lightlike.Lorentz.SL2RPlancherel.DiscreteProfileLadderForm
import Lightlike.Lorentz.SL2RPlancherel.DiscreteProfileDecay
import Lightlike.Lorentz.SL2RPlancherel.DiscreteProfileImages
import Lightlike.Lorentz.SL2RPlancherel.OddDiscreteProfile

/-!
# The odd principal-series coefficients are orthogonal to the discrete profiles

For the odd principal series `P^{1,iν}` and the profile `ψ_{j,l'}` of the antiholomorphic series `D_{2ν+1}⁻`
(`profileFun (2ν + 1) l' j κ`), `∫_{(0,∞)} Φ_{ν+j, ν+l'} conj ψ_{j,l'} sinh = 0` for every real `ν`
(`integral_mcoefO_mul_conj_profileFun_eq_zero`).  The ladders are adjoint for `sinh ξ dξ` when the product
`F conj G sinh` tends to `0` at both ends (`integral_Ioi_ladUp_mul_conj_decay`); the lowest vector `ψ_{j0}` is killed by
`ladDown`, which gives the case `l' = 0`, and the lowering equation of the profile together with the raising equation of
the coefficients give the step `l' → l' + 1`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz.SL2RPlancherel

/-- **The ladders are adjoint on `(0, ∞)`** for `sinh ξ dξ` when the boundary term `F conj(G) sinh` tends to `0` at both
ends. -/
theorem integral_Ioi_ladUp_mul_conj_decay (l r : ℝ) {F G : ℝ → ℂ}
    (hF : ContDiffOn ℝ 1 F (Ioi 0)) (hG : ContDiffOn ℝ 1 G (Ioi 0))
    (h0 : Tendsto (fun a => F a * (starRingEnd ℂ) (G a) * (Real.sinh a : ℂ)) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun a => F a * (starRingEnd ℂ) (G a) * (Real.sinh a : ℂ)) atTop (𝓝 0))
    (h1 : IntegrableOn (fun ξ => ladUp l r F ξ * (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ)) (Ioi 0))
    (h2 : IntegrableOn
      (fun ξ => F ξ * (starRingEnd ℂ) (ladDown (l + 1) r G ξ) * (Real.sinh ξ : ℂ)) (Ioi 0)) :
    ∫ ξ in Ioi 0, ladUp l r F ξ * (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ) =
      ∫ ξ in Ioi 0, F ξ * (starRingEnd ℂ) (ladDown (l + 1) r G ξ) * (Real.sinh ξ : ℂ) := by
  -- for fixed `b > 0`: `∫_{(0,b]} A - ∫_{(0,b]} B = P(b)`
  have hb : ∀ b : ℝ, 0 < b →
      (∫ ξ in (0 : ℝ)..b, ladUp l r F ξ * (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ)) =
        F b * (starRingEnd ℂ) (G b) * (Real.sinh b : ℂ) +
        ∫ ξ in (0 : ℝ)..b, F ξ * (starRingEnd ℂ) (ladDown (l + 1) r G ξ) * (Real.sinh ξ : ℂ) := by
    intro b hb0
    have hl1 := tendsto_intervalIntegral_zero_right hb0 (h1.mono_set Ioc_subset_Ioi_self)
    have hl2 := tendsto_intervalIntegral_zero_right hb0 (h2.mono_set Ioc_subset_Ioi_self)
    have heq : ∀ᶠ a in 𝓝[>] (0 : ℝ),
        (F b * (starRingEnd ℂ) (G b) * (Real.sinh b : ℂ) - F a * (starRingEnd ℂ) (G a) * (Real.sinh a : ℂ)) +
          ∫ ξ in a..b, F ξ * (starRingEnd ℂ) (ladDown (l + 1) r G ξ) * (Real.sinh ξ : ℂ) =
        ∫ ξ in a..b, ladUp l r F ξ * (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ) := by
      filter_upwards [Ioo_mem_nhdsGT hb0] with a ha
      rw [ladder_adjoint_boundary l r ha.1 ha.2.le hF hG]
    have hl3 := (((tendsto_const_nhds (x := F b * (starRingEnd ℂ) (G b) * (Real.sinh b : ℂ))).sub h0).add hl2)
    have := tendsto_nhds_unique hl1 (hl3.congr' heq)
    rw [intervalIntegral.integral_of_le hb0.le, intervalIntegral.integral_of_le hb0.le, this]
    ring
  have hA := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) h1 tendsto_id
  have hB := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) h2 tendsto_id
  have hlim := (hinf.add hB)
  have hev : ∀ᶠ b in atTop, F b * (starRingEnd ℂ) (G b) * (Real.sinh b : ℂ) +
      ∫ ξ in (0 : ℝ)..b, F ξ * (starRingEnd ℂ) (ladDown (l + 1) r G ξ) * (Real.sinh ξ : ℂ) =
      ∫ ξ in (0 : ℝ)..b, ladUp l r F ξ * (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb0
    exact (hb b hb0).symm
  have := tendsto_nhds_unique hA (hlim.congr' hev)
  rw [this]
  simp

/-- A bounded function times the conjugate of an exponentially decaying one times `sinh` is integrable on `(0, ∞)`
when the rate exceeds `1`. -/
lemma integrableOn_bdd_mul_conj_decay {Ψ G : ℝ → ℂ} (hΨ : Continuous Ψ) {B : ℝ} (hB : ∀ ξ, ‖Ψ ξ‖ ≤ B)
    (hG : Continuous G) {C c : ℝ} (hc : 1 < c) (hGb : ∀ ξ, 0 ≤ ξ → ‖G ξ‖ ≤ C * Real.exp (-(c * ξ))) :
    IntegrableOn (fun ξ => Ψ ξ * (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ)) (Ioi 0) := by
  have hexp : IntegrableOn (fun ξ : ℝ => Real.exp ((1 - c) * ξ)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hcont : Continuous fun ξ : ℝ => Ψ ξ * (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ) :=
    (hΨ.mul (Complex.continuous_conj.comp hG)).mul (Complex.continuous_ofReal.comp Real.continuous_sinh)
  refine Integrable.mono' (hexp.const_mul (B * C / 2 : ℝ)) hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  have hξ0 : (0 : ℝ) < ξ := hξ
  have hs : 0 ≤ Real.sinh ξ := (Real.sinh_pos_iff.2 hξ0).le
  have hsh : Real.sinh ξ ≤ Real.exp ξ / 2 := by
    rw [Real.sinh_eq]; have := Real.exp_pos (-ξ); linarith
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, Complex.norm_conj]
  have hΨb := hB ξ
  have hGξ := hGb ξ hξ0.le
  have hC : 0 ≤ C := by
    have := norm_nonneg (G ξ)
    have h2 : 0 < Real.exp (-(c * ξ)) := Real.exp_pos _
    by_contra h
    push Not at h
    nlinarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hΨb
  calc ‖Ψ ξ‖ * ‖G ξ‖ * Real.sinh ξ ≤ B * (C * Real.exp (-(c * ξ))) * (Real.exp ξ / 2) := by gcongr
    _ = B * C / 2 * Real.exp ((1 - c) * ξ) := by
      rw [show (1 - c) * ξ = ξ + -(c * ξ) by ring, Real.exp_add]; ring

lemma tendsto_bdd_mul_conj_decay_atTop {Ψ G : ℝ → ℂ} {B : ℝ} (hB : ∀ ξ, ‖Ψ ξ‖ ≤ B) {C c : ℝ} (hc : 1 < c)
    (hGb : ∀ ξ, 0 ≤ ξ → ‖G ξ‖ ≤ C * Real.exp (-(c * ξ))) :
    Tendsto (fun ξ => Ψ ξ * (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun ξ : ℝ => B * C / 2 * Real.exp ((1 - c) * ξ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (show 1 - c < 0 by linarith)))
    simpa using h.const_mul (B * C / 2)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ0
  have hs : 0 ≤ Real.sinh ξ := (Real.sinh_pos_iff.2 hξ0).le
  have hsh : Real.sinh ξ ≤ Real.exp ξ / 2 := by
    rw [Real.sinh_eq]; have := Real.exp_pos (-ξ); linarith
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, Complex.norm_conj]
  have hΨb := hB ξ
  have hGξ := hGb ξ hξ0.le
  have hC : 0 ≤ C := by
    have := norm_nonneg (G ξ)
    have h2 : 0 < Real.exp (-(c * ξ)) := Real.exp_pos _
    by_contra h
    push Not at h
    nlinarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hΨb
  calc ‖Ψ ξ‖ * ‖G ξ‖ * Real.sinh ξ ≤ B * (C * Real.exp (-(c * ξ))) * (Real.exp ξ / 2) := by gcongr
    _ = B * C / 2 * Real.exp ((1 - c) * ξ) := by
      rw [show (1 - c) * ξ = ξ + -(c * ξ) by ring, Real.exp_add]; ring

lemma tendsto_cont_mul_conj_zero {Ψ G : ℝ → ℂ} (hΨ : Continuous Ψ) (hG : Continuous G) :
    Tendsto (fun a => Ψ a * (starRingEnd ℂ) (G a) * (Real.sinh a : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous fun ξ : ℝ => Ψ ξ * (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ) :=
    (hΨ.mul (Complex.continuous_conj.comp hG)).mul (Complex.continuous_ofReal.comp Real.continuous_sinh)
  have := hcont.tendsto 0
  simp only [Real.sinh_zero, Complex.ofReal_zero, mul_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- **One step of the adjointness against a decaying function**:
`(s - N₀) ∫ Φ_{M,N₀+1} conj G sinh = ∫ Φ_{M,N₀} conj(ladDown (N₀ + 3/2) (-(M + 1/2)) G) sinh`. -/
theorem pair_step (t : ℝ) (M N0 : ℤ) {A B : ℝ} (hA : A = (N0 : ℝ) + 1 / 2 + 1) (hB : B = -((M : ℝ) + 1 / 2))
    {G : ℝ → ℂ} (hG1 : ContDiffOn ℝ 1 G (Ioi 0)) (hGc : Continuous G) {C c : ℝ} (hc : 1 < c)
    (hGb : ∀ ξ, 0 ≤ ξ → ‖G ξ‖ ≤ C * Real.exp (-(c * ξ)))
    (h2 : IntegrableOn (fun ξ => mcoefO 1 t M N0 ξ * (starRingEnd ℂ) (ladDown A B G ξ) * (Real.sinh ξ : ℂ))
      (Ioi 0)) :
    (weightExp 1 t - N0) * ∫ ξ in Ioi 0, mcoefO 1 t M (N0 + 1) ξ * (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ) =
      ∫ ξ in Ioi 0, mcoefO 1 t M N0 ξ * (starRingEnd ℂ) (ladDown A B G ξ) * (Real.sinh ξ : ℂ) := by
  subst hA hB
  have hrel : ∀ ξ : ℝ, 0 < ξ → ladUp ((N0 : ℝ) + 1 / 2) (-((M : ℝ) + 1 / 2)) (mcoefO 1 t M N0) ξ =
      (weightExp 1 t - N0) * mcoefO 1 t M (N0 + 1) ξ := fun ξ hξ => by
    have := ladUp_mcoefO 1 t M N0 hξ.ne'
    simpa using this
  have hΦ1 := contDiff_one_mcoefO 1 t M N0
  have hbdd : ∀ ξ, ‖mcoefO 1 t M (N0 + 1) ξ‖ ≤ ‖weightL2 1 t M‖ * ‖weightL2 1 t (N0 + 1)‖ :=
    fun ξ => norm_mcoefO_le 1 t M (N0 + 1) ξ
  have h1 : IntegrableOn (fun ξ => ladUp ((N0 : ℝ) + 1 / 2) (-((M : ℝ) + 1 / 2)) (mcoefO 1 t M N0) ξ *
      (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ)) (Ioi 0) := by
    have h := (integrableOn_bdd_mul_conj_decay (continuous_mcoefO 1 t M (N0 + 1)) hbdd hGc hc hGb).const_mul
      (weightExp 1 t - N0)
    refine IntegrableOn.congr_fun (f := fun ξ => (weightExp 1 t - N0) *
      (mcoefO 1 t M (N0 + 1) ξ * (starRingEnd ℂ) (G ξ) * (Real.sinh ξ : ℂ))) h (fun ξ hξ => ?_) measurableSet_Ioi
    simp only [hrel ξ hξ]; ring
  have hF1 : ContDiffOn ℝ 1 (mcoefO 1 t M N0) (Ioi 0) := hΦ1.contDiffOn
  have hbdd0 : ∀ ξ, ‖mcoefO 1 t M N0 ξ‖ ≤ ‖weightL2 1 t M‖ * ‖weightL2 1 t N0‖ :=
    fun ξ => norm_mcoefO_le 1 t M N0 ξ
  have key := integral_Ioi_ladUp_mul_conj_decay ((N0 : ℝ) + 1 / 2) (-((M : ℝ) + 1 / 2)) hF1 hG1
    (tendsto_cont_mul_conj_zero (continuous_mcoefO 1 t M N0) hGc)
    (tendsto_bdd_mul_conj_decay_atTop hbdd0 hc hGb) h1 h2
  rw [← key, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
  simp only [hrel ξ hξ]; ring

lemma weightExp_sub_ne (t : ℝ) (N : ℤ) (hN : 0 ≤ N) : weightExp 1 t - (N : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [weightExp_one] at this
  have hN' : (0 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

lemma norm_profileFun_le_decay (a l j : ℕ) (κ : ℂ) (ξ : ℝ) (hξ : 0 ≤ ξ) :
    ‖profileFun (2 * a + 1) l j κ ξ‖ ≤
      (‖κ‖ * (2 ^ (2 * a + 1) * (2 ^ j * ((3 / 2) ^ l * 2 ^ (2 * a + 1 + l))))) *
        Real.exp (-(((2 * a + 1 : ℕ) : ℝ) / 2 * ξ)) := by
  have := norm_profileFun_le (2 * a + 1) l j κ hξ
  rwa [show -(((2 * a + 1 : ℕ) : ℝ) / 2 * ξ) = -(((2 * a + 1 : ℕ) : ℝ) * ξ / 2) by ring]

lemma one_lt_half_two_mul_add_one (a : ℕ) (ha : 1 ≤ a) : (1 : ℝ) < ((2 * a + 1 : ℕ) : ℝ) / 2 := by
  have : (1 : ℝ) ≤ a := by exact_mod_cast ha
  push_cast
  linarith

/-- **The odd principal-series coefficients are orthogonal to the profiles of the odd discrete series**:
`∫_{(0,∞)} Φ_{a+j, a+l'} conj ψ_{j,l'} sinh = 0`, `ψ_{j,l'}` the profile of `D_{2a+1}⁻`. -/
theorem integral_mcoefO_mul_conj_profileFun_eq_zero (t : ℝ) (a j : ℕ) (ha : 1 ≤ a) (κ : ℂ) :
    ∀ l' : ℕ, ∫ ξ in Ioi 0, mcoefO 1 t ((a + j : ℕ) : ℤ) ((a + l' : ℕ) : ℤ) ξ *
      (starRingEnd ℂ) (profileFun (2 * a + 1) l' j κ ξ) * (Real.sinh ξ : ℂ) = 0 := by
  have hn : 1 ≤ 2 * a + 1 := by omega
  have hc := one_lt_half_two_mul_add_one a ha
  intro l'
  induction l' with
  | zero =>
    have hs := pair_step t ((a + j : ℕ) : ℤ) ((a : ℤ) - 1) (A := (((2 * a + 1 + 2 * 0 : ℕ) : ℝ) / 2))
      (B := -((2 * a + 1 + 2 * j : ℕ) : ℝ) / 2) (by push_cast; ring) (by push_cast; ring)
      (contDiffOn_profileFun (2 * a + 1) 0 j hn κ) (continuous_profileFun (2 * a + 1) 0 j hn κ) hc
      (norm_profileFun_le_decay a 0 j κ) ?_
    · have hz : ∫ ξ in Ioi 0, mcoefO 1 t ((a + j : ℕ) : ℤ) ((a : ℤ) - 1) ξ *
          (starRingEnd ℂ) (ladDown (((2 * a + 1 + 2 * 0 : ℕ) : ℝ) / 2) (-((2 * a + 1 + 2 * j : ℕ) : ℝ) / 2)
            (profileFun (2 * a + 1) 0 j κ) ξ) * (Real.sinh ξ : ℂ) = 0 := by
        refine (setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_).trans (integral_zero _ _)
        rw [ladDown_profileFun_zero_minus (2 * a + 1) j hn κ hξ]
        simp
      rw [hz] at hs
      have hne := weightExp_sub_ne t ((a : ℤ) - 1) (by omega)
      have e : ((a : ℤ) - 1 + 1) = ((a + 0 : ℕ) : ℤ) := by push_cast; ring
      rw [e] at hs
      exact (mul_eq_zero.1 hs).resolve_left hne
    · refine (integrableOn_zero (μ := volume) (s := Ioi (0 : ℝ))).congr_fun (fun ξ hξ => ?_) measurableSet_Ioi
      rw [ladDown_profileFun_zero_minus (2 * a + 1) j hn κ hξ]
      simp
  | succ l ih =>
    have hbdd : ∀ ξ, ‖mcoefO 1 t ((a + j : ℕ) : ℤ) ((a + l : ℕ) : ℤ) ξ‖ ≤
        ‖weightL2 1 t ((a + j : ℕ) : ℤ)‖ * ‖weightL2 1 t ((a + l : ℕ) : ℤ)‖ :=
      fun ξ => norm_mcoefO_le 1 t _ _ ξ
    have hrel : ∀ ξ : ℝ, 0 < ξ → ladDown (((2 * a + 1 + 2 * (l + 1) : ℕ) : ℝ) / 2)
        (-((2 * a + 1 + 2 * j : ℕ) : ℝ) / 2) (profileFun (2 * a + 1) (l + 1) j κ) ξ =
        -((l + 1 : ℕ) : ℂ) * profileFun (2 * a + 1) l j κ ξ := fun ξ hξ =>
      ladDown_profileFun_succ_minus (2 * a + 1) l j hn κ hξ
    have h2 : IntegrableOn (fun ξ => mcoefO 1 t ((a + j : ℕ) : ℤ) ((a + l : ℕ) : ℤ) ξ *
        (starRingEnd ℂ) (ladDown (((2 * a + 1 + 2 * (l + 1) : ℕ) : ℝ) / 2) (-((2 * a + 1 + 2 * j : ℕ) : ℝ) / 2)
          (profileFun (2 * a + 1) (l + 1) j κ) ξ) * (Real.sinh ξ : ℂ)) (Ioi 0) := by
      have h := (integrableOn_bdd_mul_conj_decay (continuous_mcoefO 1 t ((a + j : ℕ) : ℤ) ((a + l : ℕ) : ℤ)) hbdd
        (continuous_profileFun (2 * a + 1) l j hn κ) hc (norm_profileFun_le_decay a l j κ)).const_mul
        (-((l + 1 : ℕ) : ℂ))
      refine IntegrableOn.congr_fun h (fun ξ hξ => ?_) measurableSet_Ioi
      simp only [hrel ξ hξ, map_mul, map_neg, map_natCast]
      ring
    have hs := pair_step t ((a + j : ℕ) : ℤ) ((a + l : ℕ) : ℤ) (A := (((2 * a + 1 + 2 * (l + 1) : ℕ) : ℝ) / 2))
      (B := -((2 * a + 1 + 2 * j : ℕ) : ℝ) / 2) (by push_cast; ring) (by push_cast; ring)
      (contDiffOn_profileFun (2 * a + 1) (l + 1) j hn κ) (continuous_profileFun (2 * a + 1) (l + 1) j hn κ) hc
      (norm_profileFun_le_decay a (l + 1) j κ) h2
    have hz : ∫ ξ in Ioi 0, mcoefO 1 t ((a + j : ℕ) : ℤ) ((a + l : ℕ) : ℤ) ξ *
        (starRingEnd ℂ) (ladDown (((2 * a + 1 + 2 * (l + 1) : ℕ) : ℝ) / 2) (-((2 * a + 1 + 2 * j : ℕ) : ℝ) / 2)
          (profileFun (2 * a + 1) (l + 1) j κ) ξ) * (Real.sinh ξ : ℂ) = 0 := by
      have : ∫ ξ in Ioi 0, mcoefO 1 t ((a + j : ℕ) : ℤ) ((a + l : ℕ) : ℤ) ξ *
          (starRingEnd ℂ) (ladDown (((2 * a + 1 + 2 * (l + 1) : ℕ) : ℝ) / 2) (-((2 * a + 1 + 2 * j : ℕ) : ℝ) / 2)
            (profileFun (2 * a + 1) (l + 1) j κ) ξ) * (Real.sinh ξ : ℂ) =
          -((l + 1 : ℕ) : ℂ) * ∫ ξ in Ioi 0, mcoefO 1 t ((a + j : ℕ) : ℤ) ((a + l : ℕ) : ℤ) ξ *
            (starRingEnd ℂ) (profileFun (2 * a + 1) l j κ ξ) * (Real.sinh ξ : ℂ) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
        simp only [hrel ξ hξ, map_mul, map_neg, map_natCast]
        ring
      rw [this, ih, mul_zero]
    rw [hz] at hs
    have hne := weightExp_sub_ne t ((a + l : ℕ) : ℤ) (by positivity)
    have e : (((a + l : ℕ) : ℤ) + 1) = ((a + (l + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [e] at hs
    exact (mul_eq_zero.1 hs).resolve_left hne

/-- **The profile of `D_{2ν+1}⁻` in the odd block `(1/2 + s, -(1/2 + l))` is orthogonal to the principal-series
coefficient**: `∫_{(0,∞)} Φ_{l,s} conj ψ_ν sinh = 0` for every real parameter. -/
theorem integral_mcoefO_mul_conj_psiFunO_eq_zero (t : ℝ) (s l : ℕ) (ν : OppIdx l s) :
    ∫ ξ in Ioi 0, mcoefO 1 t (l : ℤ) (s : ℤ) ξ * (starRingEnd ℂ) (psiFunO l s ν ξ) * (Real.sinh ξ : ℂ) = 0 := by
  have h1 := nu_le_l ν
  have h2 := nu_le_s ν
  have key := integral_mcoefO_mul_conj_profileFun_eq_zero t (nu ν) (l - nu ν) (nu_pos ν)
    ((‖kClass (two_le_oddIdx ν) (l - nu ν)‖ ^ 2 : ℝ) : ℂ) (s - nu ν)
  have e1 : nu ν + (l - nu ν) = l := by omega
  have e2 : nu ν + (s - nu ν) = s := by omega
  rw [e1, e2] at key
  exact key

end Lightlike.Lorentz.SL2ROddPlancherel
