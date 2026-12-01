import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.BlockSameSurjective
import Lightlike.Lorentz.SL2ROddPlancherel.OddSameBlock
import Lightlike.Lorentz.SL2ROddPlancherel.OddBlockL2
import Lightlike.Lorentz.SL2ROddPlancherel.OddFForm
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelNormalized

/-!
# Surjectivity of the Plancherel isometries of the odd `K`-type blocks

The block isometries of the odd `K`-types, `sameBlockIso j k` (same-sign blocks) and `oppBlockIso s l` (the continuous
part of the opposite-sign blocks), are onto `L²(0, ∞)` (`sameBlockIso_surjective`, `oppBlockIso_surjective`), given the
`C^k` approximation by functions of `cosh t` (`CoshApproxIter`).

Both follow from one statement (`denseRange_blockF_odd`): for a continuous weight `W > 0` of polynomial growth the block
targets `√(ρ coth(πρ) W(ρ))/2 · ĥ[G](ρ)` of the generators `G` are dense in `L²(0, ∞)`.

**Proof.** The odd transform of an Abel transform is a Fourier transform (`integral_two_cosh_half`):
`ĥ[G](ρ) = ∫ e^{iρt} 2cosh(t/2) 𝒜G(t) dt`, and every `√2 P(cosh t)` with `P` smooth with compact support is an Abel
transform (`exists_abelTransform_eq`).  An even Schwartz function `k` is approximated in `H^M` by even cutoffs
(`exists_cutoff_approx_iter`); the cutoff divided by `2cosh(t/2)` is approximated by `P(cosh t)` in `C^M`
(`CoshApproxIter`), and multiplying back by `2cosh(t/2)` costs a constant on the common compact support (Leibniz,
`abs_iteratedDeriv_cosh_half`): `exists_coshAbel_approx`.  The weighted norm is controlled by Sobolev norms
(`integral_weight_ftC_le`, from Plancherel and `ρ coth(πρ) ≤ 1 + ρ²`, `rhoCothR_le`).  An element orthogonal to all
targets is then orthogonal to `√(ρ coth(πρ) W) Ψ` for every even test function `Ψ`, and vanishes by the fundamental
lemma of the calculus of variations.  This is the odd counterpart of `blockL2_surjective` (the even blocks).
-/

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff FourierTransform InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel (CoshApproxIter dS dS_sub dS_succ coe_dS exists_cutoff_approx_iter
  integral_norm_sq_le_of_support integrable_norm_sq_schwartz norm_iteratedDeriv_ofReal exists_even_schwartz_fourier
  exists_abelTransform_eq abelTransform contDiff_abelTransform hasCompactSupport_abelTransform smoothCS)

/-! ### Polynomial bounds of the weights -/

lemma rhoCothR_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < rhoCothR ρ := by
  unfold rhoCothR
  have hs : 0 < Real.sinh (Real.pi * ρ) := Real.sinh_pos_iff.2 (by positivity)
  have hc : 0 < Real.cosh (Real.pi * ρ) := Real.cosh_pos _
  positivity

/-- `ρ coth(πρ) ≤ 1 + ρ²` for `ρ > 0`. -/
lemma rhoCothR_le {ρ : ℝ} (hρ : 0 < ρ) : rhoCothR ρ ≤ 1 + ρ ^ 2 := by
  have hx : 0 < Real.pi * ρ := by positivity
  set x := Real.pi * ρ with hxdef
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx
  have hkey : x * Real.cosh x ≤ (x + 1) * Real.sinh x := by
    have hE : 0 < Real.exp x := Real.exp_pos x
    have hE'pos : 0 < Real.exp (-x) := Real.exp_pos _
    have hE' : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have h2 : 2 * x + 1 ≤ Real.exp x * Real.exp x := by
      rw [← Real.exp_add]; linarith [Real.add_one_le_exp (x + x)]
    have h4 : (2 * x + 1) * Real.exp (-x) ≤ Real.exp x := by
      calc (2 * x + 1) * Real.exp (-x) ≤ Real.exp x * Real.exp x * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right h2 hE'pos.le
        _ = Real.exp x := by rw [mul_assoc, hE', mul_one]
    rw [Real.cosh_eq, Real.sinh_eq, ← sub_nonneg]
    have : (x + 1) * ((Real.exp x - Real.exp (-x)) / 2) - x * ((Real.exp x + Real.exp (-x)) / 2) =
        (Real.exp x - (2 * x + 1) * Real.exp (-x)) / 2 := by ring
    rw [this]
    linarith
  have h5 : Real.cosh x / Real.sinh x ≤ (x + 1) / x := by
    rw [div_le_div_iff₀ hs hx]; linarith
  have hπ3 : 1 / Real.pi < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) Real.pi_gt_three
  unfold rhoCothR
  rw [← hxdef]
  calc ρ * (Real.cosh x / Real.sinh x) ≤ ρ * ((x + 1) / x) := mul_le_mul_of_nonneg_left h5 hρ.le
    _ = ρ + 1 / Real.pi := by rw [hxdef]; field_simp
    _ ≤ 1 + ρ ^ 2 := by nlinarith [sq_nonneg (ρ - 1 / 2)]

lemma Wn_le_poly (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ, Wn n ρ ≤ C * (1 + ρ ^ 2) ^ n := by
  induction n with
  | zero => exact ⟨1, zero_le_one, fun ρ => by simp [Wn]⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨C * ((n : ℝ) + 1) ^ 2, by positivity, fun ρ => ?_⟩
    rw [Wn_succ, pow_succ]
    have hn : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 2) := by positivity
    have h1 : ((n : ℝ) + 1) ^ 2 + ρ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * (1 + ρ ^ 2) := by
      nlinarith [mul_nonneg hn (sq_nonneg ρ)]
    calc Wn n ρ * (((n : ℝ) + 1) ^ 2 + ρ ^ 2) ≤ (C * (1 + ρ ^ 2) ^ n) * (((n : ℝ) + 1) ^ 2 * (1 + ρ ^ 2)) :=
          mul_le_mul (h ρ) h1 (by positivity) (by positivity)
      _ = C * ((n : ℝ) + 1) ^ 2 * ((1 + ρ ^ 2) ^ n * (1 + ρ ^ 2)) := by ring

/-! ### The Fourier transform and Sobolev norms -/

/-- `ftC k ρ = 𝓕 k (-ρ/(2π))`. -/
lemma ftC_eq_fourier (k : SchwartzMap ℝ ℂ) (ρ : ℝ) :
    ftC k ρ = SchwartzMap.fourierTransformCLM ℂ k (-ρ / (2 * Real.pi)) := by
  have e : SchwartzMap.fourierTransformCLM ℂ k (-ρ / (2 * Real.pi)) = 𝓕 (⇑k) (-ρ / (2 * Real.pi)) := rfl
  rw [e, Real.fourier_real_eq_integral_exp_smul]
  unfold ftC
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  congr 2
  push_cast
  field_simp

lemma ftC_sub (k₁ k₂ : SchwartzMap ℝ ℂ) (ρ : ℝ) : ftC (⇑(k₁ - k₂)) ρ = ftC k₁ ρ - ftC k₂ ρ := by
  rw [ftC_eq_fourier, ftC_eq_fourier, ftC_eq_fourier, map_sub]
  rfl

lemma fourier_dS (j : ℕ) (k : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    𝓕 (⇑(dS j k)) ξ = ((2 * Real.pi * Complex.I * ξ : ℂ)) ^ j * 𝓕 (⇑k) ξ := by
  induction j with
  | zero => simp [dS]
  | succ j ih =>
    have hd : (⇑(dS (j + 1) k)) = deriv ⇑(dS j k) := funext fun x => by rw [dS_succ, SchwartzMap.derivCLM_apply]
    have h := congrFun (Real.fourier_deriv (E := ℂ) (dS j k).integrable (dS j k).differentiable
      (by rw [← hd]; exact (dS (j + 1) k).integrable)) ξ
    rw [hd, h, smul_eq_mul, ih, pow_succ]
    ring

lemma norm_sq_fourier_dS (j : ℕ) (k : SchwartzMap ℝ ℂ) (ρ : ℝ) :
    ‖SchwartzMap.fourierTransformCLM ℂ (dS j k) (-ρ / (2 * Real.pi))‖ ^ 2 = (ρ ^ 2) ^ j * ‖ftC k ρ‖ ^ 2 := by
  have e : SchwartzMap.fourierTransformCLM ℂ (dS j k) (-ρ / (2 * Real.pi)) =
      𝓕 (⇑(dS j k)) (-ρ / (2 * Real.pi)) := rfl
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn : ‖(2 * (Real.pi : ℂ) * Complex.I * ((-ρ / (2 * Real.pi) : ℝ) : ℂ))‖ = |ρ| := by
    rw [show (2 * (Real.pi : ℂ) * Complex.I * ((-ρ / (2 * Real.pi) : ℝ) : ℂ)) = -((ρ : ℂ) * Complex.I) by
      push_cast; field_simp]
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [e, fourier_dS, ftC_eq_fourier, norm_mul, norm_pow, hn, mul_pow, ← pow_mul, mul_comm j 2, pow_mul, sq_abs]
  rfl

lemma integrable_fourier_comp (S : SchwartzMap ℝ ℂ) :
    Integrable (fun ρ : ℝ => ‖SchwartzMap.fourierTransformCLM ℂ S (-ρ / (2 * Real.pi))‖ ^ 2) := by
  have h := integrable_norm_sq_schwartz (SchwartzMap.fourierTransformCLM ℂ S)
  have e : (fun ρ : ℝ => ‖SchwartzMap.fourierTransformCLM ℂ S (-ρ / (2 * Real.pi))‖ ^ 2) =
      fun ρ => (fun ξ => ‖SchwartzMap.fourierTransformCLM ℂ S ξ‖ ^ 2) (ρ / (-(2 * Real.pi))) := by
    funext ρ; rw [div_neg, neg_div]
  rw [e]
  exact h.comp_div (by have := Real.pi_pos; linarith)

lemma integral_fourier_comp (S : SchwartzMap ℝ ℂ) :
    ∫ ρ : ℝ, ‖SchwartzMap.fourierTransformCLM ℂ S (-ρ / (2 * Real.pi))‖ ^ 2 = 2 * Real.pi * ∫ x, ‖S x‖ ^ 2 := by
  have e : (fun ρ : ℝ => ‖SchwartzMap.fourierTransformCLM ℂ S (-ρ / (2 * Real.pi))‖ ^ 2) =
      fun ρ => (fun ξ => ‖SchwartzMap.fourierTransformCLM ℂ S ξ‖ ^ 2) (ρ / (-(2 * Real.pi))) := by
    funext ρ; rw [div_neg, neg_div]
  rw [e, Measure.integral_comp_div (fun ξ => ‖SchwartzMap.fourierTransformCLM ℂ S ξ‖ ^ 2) (-(2 * Real.pi)),
    abs_neg, abs_of_pos (by positivity), smul_eq_mul]
  exact congrArg _ (SchwartzMap.integral_norm_sq_fourier S)

/-- **The polynomially weighted bound**
`∫_0^∞ (1 + ρ²)ᴺ |∫ e^{iρt} k(t) dt|² ≤ 2π ∑_{j ≤ N} (N choose j) ‖k⁽ʲ⁾‖²`. -/
theorem integral_weight_ftC_le (N : ℕ) (k : SchwartzMap ℝ ℂ) :
    Integrable (fun ρ : ℝ => (1 + ρ ^ 2) ^ N * ‖ftC k ρ‖ ^ 2) ∧
      ∫ ρ in Ioi (0 : ℝ), (1 + ρ ^ 2) ^ N * ‖ftC k ρ‖ ^ 2 ≤
        2 * Real.pi * ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * ∫ x, ‖dS j k x‖ ^ 2 := by
  have hexp : (fun ρ : ℝ => (1 + ρ ^ 2) ^ N * ‖ftC k ρ‖ ^ 2) = fun ρ =>
      ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) *
        ‖SchwartzMap.fourierTransformCLM ℂ (dS j k) (-ρ / (2 * Real.pi))‖ ^ 2 := by
    funext ρ
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_sq_fourier_dS]
    ring
  have hint : Integrable (fun ρ : ℝ => (1 + ρ ^ 2) ^ N * ‖ftC k ρ‖ ^ 2) := by
    rw [hexp]
    exact integrable_finsetSum _ fun j _ => (integrable_fourier_comp _).const_mul _
  refine ⟨hint, ?_⟩
  calc ∫ ρ in Ioi (0 : ℝ), (1 + ρ ^ 2) ^ N * ‖ftC k ρ‖ ^ 2
      ≤ ∫ ρ : ℝ, (1 + ρ ^ 2) ^ N * ‖ftC k ρ‖ ^ 2 :=
        setIntegral_le_integral hint (Eventually.of_forall fun ρ => by positivity)
    _ = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) *
          ∫ ρ, ‖SchwartzMap.fourierTransformCLM ℂ (dS j k) (-ρ / (2 * Real.pi))‖ ^ 2 := by
        rw [hexp, integral_finsetSum _ fun j _ => (integrable_fourier_comp _).const_mul _]
        simp_rw [integral_const_mul]
    _ = 2 * Real.pi * ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * ∫ x, ‖dS j k x‖ ^ 2 := by
        simp_rw [integral_fourier_comp]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

/-! ### The targets as Fourier transforms -/

/-- `t ↦ 2cosh(t/2) 𝒜G(t)` as a Schwartz function, for `G` smooth with compact support: the function whose Fourier
transform is the odd transform `ĥ[G]` of the generator `G`. -/
def coshAbelSchwartz (G : ℝ → ℂ) (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) : SchwartzMap ℝ ℂ :=
  HasCompactSupport.toSchwartzMap (f := fun t => ((2 * Real.cosh (t / 2) : ℝ) : ℂ) * abelTransform G t)
    (hasCompactSupport_abelTransform G hc).mul_left
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_id.div_const 2)))).mul
      (contDiff_abelTransform G hG hc))

lemma coshAbelSchwartz_apply (G : ℝ → ℂ) (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) (t : ℝ) :
    coshAbelSchwartz G hG hc t = ((2 * Real.cosh (t / 2) : ℝ) : ℂ) * abelTransform G t := rfl

/-- The target function `√(ρ coth(πρ) W(ρ))/2 · ∫ e^{iρt} k(t) dt` of a Schwartz function `k`. -/
def oddTgtFun (W : ℝ → ℝ) (k : SchwartzMap ℝ ℂ) (ρ : ℝ) : ℂ :=
  ((Real.sqrt (rhoCothR ρ * W ρ) / 2 : ℝ) : ℂ) * ftC k ρ

lemma blockTgt_eq_oddTgtFun (W : ℝ → ℝ) (G : ℝ → ℂ) (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) (ρ : ℝ) :
    blockTgt W G ρ = oddTgtFun W (coshAbelSchwartz G hG hc) ρ := by
  unfold blockTgt oddTgtFun
  rw [oddHat, ← integral_two_cosh_half (contDiff_abelTransform G hG hc).continuous
    (hasCompactSupport_abelTransform G hc) ρ]
  rfl

lemma oddTgtFun_sub (W : ℝ → ℝ) (k₁ k₂ : SchwartzMap ℝ ℂ) (ρ : ℝ) :
    oddTgtFun W (k₁ - k₂) ρ = oddTgtFun W k₁ ρ - oddTgtFun W k₂ ρ := by
  unfold oddTgtFun
  rw [ftC_sub, mul_sub]

lemma continuous_ftC (k : SchwartzMap ℝ ℂ) : Continuous fun ρ : ℝ => ftC k ρ := by
  have e : (fun ρ : ℝ => ftC k ρ) = fun ρ => SchwartzMap.fourierTransformCLM ℂ k (-ρ / (2 * Real.pi)) :=
    funext fun ρ => ftC_eq_fourier k ρ
  rw [e]
  exact (SchwartzMap.fourierTransformCLM ℂ k).continuous.comp (by fun_prop)

lemma continuousOn_weight {W : ℝ → ℝ} (hWc : Continuous W) :
    ContinuousOn (fun ρ => ((Real.sqrt (rhoCothR ρ * W ρ) / 2 : ℝ) : ℂ)) (Ioi 0) :=
  Complex.continuous_ofReal.comp_continuousOn
    (((continuousOn_rhoCothR.mul hWc.continuousOn).sqrt).div_const 2)

lemma memLp_oddTgtFun {W : ℝ → ℝ} (hWc : Continuous W) (hW0 : ∀ ρ : ℝ, 0 < ρ → 0 ≤ W ρ) {C : ℝ} {N : ℕ}
    (hpoly : ∀ ρ : ℝ, 0 < ρ → W ρ ≤ C * (1 + ρ ^ 2) ^ N) (k : SchwartzMap ℝ ℂ) :
    MemLp (oddTgtFun W k) 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      ∫ ρ in Ioi (0 : ℝ), ‖oddTgtFun W k ρ‖ ^ 2 ≤
        C / 4 * ∫ ρ in Ioi (0 : ℝ), (1 + ρ ^ 2) ^ (N + 1) * ‖ftC k ρ‖ ^ 2 := by
  have hpt : ∀ ρ : ℝ, 0 < ρ → ‖oddTgtFun W k ρ‖ ^ 2 ≤ C / 4 * ((1 + ρ ^ 2) ^ (N + 1) * ‖ftC k ρ‖ ^ 2) := by
    intro ρ hρ
    have hr := rhoCothR_pos hρ
    have hW := hW0 ρ hρ
    unfold oddTgtFun
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (mul_nonneg hr.le hW)]
    have h1 : rhoCothR ρ * W ρ ≤ (1 + ρ ^ 2) * (C * (1 + ρ ^ 2) ^ N) :=
      mul_le_mul (rhoCothR_le hρ) (hpoly ρ hρ) hW (by positivity)
    have h2 : (1 + ρ ^ 2) * (C * (1 + ρ ^ 2) ^ N) = C * (1 + ρ ^ 2) ^ (N + 1) := by ring
    rw [h2] at h1
    have h3 : 0 ≤ ‖ftC k ρ‖ ^ 2 := by positivity
    calc rhoCothR ρ * W ρ / 2 ^ 2 * ‖ftC k ρ‖ ^ 2 ≤ C * (1 + ρ ^ 2) ^ (N + 1) / 2 ^ 2 * ‖ftC k ρ‖ ^ 2 := by
          gcongr
      _ = _ := by ring
  have hI := ((integral_weight_ftC_le (N + 1) k).1.const_mul (C / 4)).integrableOn (s := Ioi (0 : ℝ))
  have hmeas : AEStronglyMeasurable (oddTgtFun W k) (volume.restrict (Ioi (0 : ℝ))) :=
    ((continuousOn_weight hWc).mul (continuous_ftC k).continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hsq : Integrable (fun ρ => ‖oddTgtFun W k ρ‖ ^ 2) (volume.restrict (Ioi (0 : ℝ))) := by
    refine hI.mono' (hmeas.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt ρ hρ
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).2 hsq, ?_⟩
  rw [← integral_const_mul]
  exact setIntegral_mono_on hsq hI measurableSet_Ioi fun ρ hρ => hpt ρ hρ

/-! ### Approximation in `H^M` by the functions `2cosh(t/2) 𝒜G(t)` -/

lemma abs_sinh_le_cosh (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  have h1 := Real.cosh_add_sinh x
  have h2 := Real.cosh_sub_sinh x
  have := Real.exp_pos x
  have := Real.exp_pos (-x)
  rw [abs_le]; constructor <;> linarith

lemma abs_iteratedDeriv_cosh_sinh_half (i : ℕ) :
    ∀ a : ℝ, (∀ t, |iteratedDeriv i (fun s => a * Real.cosh (s / 2)) t| ≤ |a| * Real.cosh (t / 2)) ∧
      ∀ t, |iteratedDeriv i (fun s => a * Real.sinh (s / 2)) t| ≤ |a| * Real.cosh (t / 2) := by
  induction i with
  | zero =>
    intro a
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [iteratedDeriv_zero, abs_mul, abs_of_pos (Real.cosh_pos _)]
    · rw [iteratedDeriv_zero, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sinh_le_cosh _) (abs_nonneg a)
  | succ i ih =>
    intro a
    have dc : deriv (fun s => a * Real.cosh (s / 2)) = fun s => a / 2 * Real.sinh (s / 2) := by
      funext s
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) s := (hasDerivAt_id' s).div_const 2
      have h2 : HasDerivAt (fun x : ℝ => Real.cosh (x / 2)) (Real.sinh (s / 2) * (1 / 2)) s :=
        h1.cosh
      rw [(h2.const_mul a).deriv]; ring
    have ds : deriv (fun s => a * Real.sinh (s / 2)) = fun s => a / 2 * Real.cosh (s / 2) := by
      funext s
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) s := (hasDerivAt_id' s).div_const 2
      have h2 : HasDerivAt (fun x : ℝ => Real.sinh (x / 2)) (Real.cosh (s / 2) * (1 / 2)) s :=
        h1.sinh
      rw [(h2.const_mul a).deriv]; ring
    have hle : |a / 2| ≤ |a| := by rw [abs_div, abs_two]; linarith [abs_nonneg a]
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [iteratedDeriv_succ', dc]
      exact ((ih (a / 2)).2 t).trans (mul_le_mul_of_nonneg_right hle (Real.cosh_pos _).le)
    · rw [iteratedDeriv_succ', ds]
      exact ((ih (a / 2)).1 t).trans (mul_le_mul_of_nonneg_right hle (Real.cosh_pos _).le)

/-- **Approximation of an even Schwartz function by `2cosh(t/2) 𝒜G(t)` in `H^M`**, given the `C^k` cosh approximation. -/
theorem exists_coshAbel_approx (hb : CoshApproxIter) (k : SchwartzMap ℝ ℂ) (he : ∀ t, k (-t) = k t) (M : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (G : ℝ → ℂ) (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G),
      ∑ j ∈ Finset.range (M + 1), ∫ x, ‖dS j (k - coshAbelSchwartz G hG hc) x‖ ^ 2 ≤ δ := by
  obtain ⟨g₁, hg₁e, hg₁c, hg₁⟩ := exists_cutoff_approx_iter k he M (show 0 < δ / 4 by positivity)
  obtain ⟨T0, hT0⟩ := hg₁c.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hsup : ∀ t : ℝ, T0 < |t| → g₁ t = 0 := by
    intro t ht
    by_contra hne
    have := hT0 (subset_tsupport _ (show t ∈ Function.support g₁ from hne))
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith
  set c : ℝ → ℝ := fun t => 2 * Real.cosh (t / 2) with hcdef
  have hcpos : ∀ t, 0 < c t := fun t => by have := Real.cosh_pos (t / 2); simp only [hcdef]; positivity
  have hcs : ContDiff ℝ ∞ c := contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_id.div_const 2))
  have hce : ∀ t, c (-t) = c t := fun t => by simp only [hcdef, neg_div, Real.cosh_neg]
  set u : ℝ → ℝ := fun t => (g₁ t).re / c t with hu
  set v : ℝ → ℝ := fun t => (g₁ t).im / c t with hv
  have hus : ContDiff ℝ ∞ u := (Complex.reCLM.contDiff.comp (g₁.smooth ⊤)).div hcs fun t => (hcpos t).ne'
  have hvs : ContDiff ℝ ∞ v := (Complex.imCLM.contDiff.comp (g₁.smooth ⊤)).div hcs fun t => (hcpos t).ne'
  obtain ⟨Tu, Cu, hTu, hCu, hU⟩ := hb u hus (fun t => by simp only [hu, hg₁e t, hce t]) T0
    (fun t ht => by simp [hu, hsup t ht]) M
  obtain ⟨Tv, Cv, hTv, hCv, hV⟩ := hb v hvs (fun t => by simp only [hv, hg₁e t, hce t]) T0
    (fun t ht => by simp [hv, hsup t ht]) M
  set T' : ℝ := max Tu Tv with hT'
  have hT'0 : 0 ≤ T' := le_max_of_le_left hTu
  set Cs : ℝ := Cu + Cv with hCs
  set Cd : ℝ := 2 ^ M * (2 * Real.cosh (T' / 2)) * Cs with hCd
  have hCd0 : 0 ≤ Cd := by have := Real.cosh_pos (T' / 2); positivity
  set K : ℝ := 8 * ((M : ℝ) + 1) * (T' + 1) * (Cd ^ 2 + 1) with hK
  have hK0 : 0 < K := by positivity
  set ε : ℝ := min 1 (δ / K) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεK : ε ≤ δ / K := min_le_right _ _
  obtain ⟨Pu, hPu, hPuc, hPU⟩ := hU ε hε0
  obtain ⟨Pv, hPv, hPvc, hPV⟩ := hV ε hε0
  set P : ℝ → ℂ := fun x => (((Pu x : ℝ) : ℂ) + Complex.I * ((Pv x : ℝ) : ℂ)) / (√2 : ℂ) with hP
  have hPs : ContDiff ℝ ∞ P := by
    have h1 : ContDiff ℝ ∞ fun x => ((Pu x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hPu
    have h2 : ContDiff ℝ ∞ fun x => ((Pv x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hPv
    exact (h1.add (contDiff_const.mul h2)).div_const _
  have hPc : HasCompactSupport P := by
    have hA : HasCompactSupport fun x => ((Pu x : ℝ) : ℂ) + Complex.I * ((Pv x : ℝ) : ℂ) :=
      (hPuc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)).add
        ((hPvc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)).mul_left (f := fun _ => Complex.I))
    have e : P = fun x => (√2 : ℂ)⁻¹ * (((Pu x : ℝ) : ℂ) + Complex.I * ((Pv x : ℝ) : ℂ)) := by
      funext x; rw [hP]; ring
    rw [e]
    exact hA.mul_left
  obtain ⟨F, hF, hFc, hFP⟩ := exists_abelTransform_eq P hPs hPc
  refine ⟨F, hF, hFc, ?_⟩
  set g : SchwartzMap ℝ ℂ := coshAbelSchwartz F hF hFc with hg
  set eu : ℝ → ℝ := fun t => u t - Pu (Real.cosh t) with heu
  set ev : ℝ → ℝ := fun t => v t - Pv (Real.cosh t) with hev
  have heus : ContDiff ℝ ∞ eu := hus.sub (hPu.comp Real.contDiff_cosh)
  have hevs : ContDiff ℝ ∞ ev := hvs.sub (hPv.comp Real.contDiff_cosh)
  set e : ℝ → ℂ := fun t => ((eu t : ℝ) : ℂ) + Complex.I * ((ev t : ℝ) : ℂ) with hedef
  have h1e : ContDiff ℝ ∞ fun s => ((eu s : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp heus
  have h2e : ContDiff ℝ ∞ fun s => ((ev s : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hevs
  have hes : ContDiff ℝ ∞ e := h1e.add (contDiff_const.mul h2e)
  have hcC : ContDiff ℝ ∞ fun t => ((c t : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hcs
  have hd : ⇑(g₁ - g) = fun t => ((c t : ℝ) : ℂ) * e t := by
    funext t
    have hgt : g t = ((c t : ℝ) : ℂ) * abelTransform F t := rfl
    rw [sub_apply, hgt, hFP t, hP]
    have hs2 : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    have hc0 : ((c t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hcpos t).ne'
    have hre : g₁ t = ((c t : ℝ) : ℂ) * (((u t : ℝ) : ℂ) + Complex.I * ((v t : ℝ) : ℂ)) := by
      have hct : c t ≠ 0 := (hcpos t).ne'
      apply Complex.ext
      · simp only [hu, hv, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_im, Complex.I_re, Complex.I_im]
        field_simp
        ring
      · simp only [hu, hv, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_im, Complex.I_re, Complex.I_im]
        field_simp
        ring
    rw [hre]
    simp only [hedef, heu, hev]
    push_cast
    field_simp
    ring
  -- pointwise bounds on the derivatives of `e`
  have hbde : ∀ j ≤ M, ∀ t, ‖iteratedDeriv j e t‖ ≤ Cs * ε := by
    intro j hj t
    rw [show e = (fun s => ((eu s : ℝ) : ℂ)) + fun s => Complex.I * ((ev s : ℝ) : ℂ) from rfl,
      iteratedDeriv_add (h1e.contDiffAt.of_le (by simp)) ((contDiff_const.mul h2e).contDiffAt.of_le (by simp)),
      iteratedDeriv_const_mul _ (h2e.contDiffAt.of_le (by simp))]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, norm_iteratedDeriv_ofReal eu heus, norm_iteratedDeriv_ofReal ev hevs,
      Real.norm_eq_abs, Real.norm_eq_abs, heu, hev,
      show (fun t => u t - Pu (Real.cosh t)) = u - Pu ∘ Real.cosh from rfl,
      show (fun t => v t - Pv (Real.cosh t)) = v - Pv ∘ Real.cosh from rfl,
      iteratedDeriv_sub (n := j) (hus.contDiffAt.of_le (by simp)) ((hPu.comp Real.contDiff_cosh).contDiffAt.of_le (by simp)),
      iteratedDeriv_sub (n := j) (hvs.contDiffAt.of_le (by simp)) ((hPv.comp Real.contDiff_cosh).contDiffAt.of_le (by simp))]
    have a1 := (hPU t).2 j hj
    have a2 := (hPV t).2 j hj
    rw [hCs, add_mul]
    exact add_le_add a1 a2
  have hzero : ∀ j, ∀ t, T' < |t| → iteratedDeriv j ⇑(g₁ - g) t = 0 := by
    intro j t ht
    have hopen : IsOpen {s : ℝ | T' < |s|} := isOpen_lt continuous_const continuous_abs
    have hev0 : ⇑(g₁ - g) =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      have e1 := (hPU s).1 (lt_of_le_of_lt (le_max_left _ _) hs)
      have e2 := (hPV s).1 (lt_of_le_of_lt (le_max_right _ _) hs)
      rw [hd]
      simp only [hedef, heu, hev, e1, e2]
      simp
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, (hev0.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds,
      iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
  -- the Leibniz bound
  have hbd : ∀ j ≤ M, ∀ t, ‖iteratedDeriv j ⇑(g₁ - g) t‖ ≤ Cd * ε := by
    intro j hj t
    by_cases ht : T' < |t|
    · rw [hzero j t ht, norm_zero]; positivity
    · have ht' : |t| ≤ T' := not_lt.1 ht
      have hct : Real.cosh (t / 2) ≤ Real.cosh (T' / 2) := by
        rw [Real.cosh_le_cosh, abs_div, abs_div, abs_two, abs_of_nonneg hT'0]
        linarith
      rw [hd, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (norm_iteratedFDeriv_mul_le hcC hes t (n := j) (by exact_mod_cast le_top)).trans ?_
      have hterm : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun t => ((c t : ℝ) : ℂ)) t‖ * ‖iteratedFDeriv ℝ (j - i) e t‖ ≤
          (j.choose i : ℝ) * ((2 * Real.cosh (T' / 2)) * (Cs * ε)) := by
        intro i hi
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          norm_iteratedDeriv_ofReal c hcs, Real.norm_eq_abs, mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hbde (j - i) (by omega) t) (norm_nonneg _)
          (by have := Real.cosh_pos (T' / 2); positivity)) (by positivity)
        have := (abs_iteratedDeriv_cosh_sinh_half i 2).1 t
        rw [abs_two] at this
        exact this.trans (by linarith)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by exact_mod_cast Nat.sum_range_choose j
      rw [hsum, hCd]
      have h2 : (2 : ℝ) ^ j ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hj
      have h3 : 0 ≤ 2 * Real.cosh (T' / 2) * (Cs * ε) := by have := Real.cosh_pos (T' / 2); positivity
      calc (2 : ℝ) ^ j * (2 * Real.cosh (T' / 2) * (Cs * ε)) ≤ 2 ^ M * (2 * Real.cosh (T' / 2) * (Cs * ε)) :=
            mul_le_mul_of_nonneg_right h2 h3
        _ = 2 ^ M * (2 * Real.cosh (T' / 2)) * Cs * ε := by ring
  have hj2 : ∀ j ∈ Finset.range (M + 1), ∫ x, ‖dS j (g₁ - g) x‖ ^ 2 ≤ 2 * T' * (Cd * ε) ^ 2 := by
    intro j hj
    have hj' : j ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [coe_dS]
    exact integral_norm_sq_le_of_support _ T' (Cd * ε) hT'0 (hzero j) (hbd j hj')
  have hsplit : ∀ j ∈ Finset.range (M + 1), ∫ x, ‖dS j (k - g) x‖ ^ 2 ≤
      2 * (∫ x, ‖dS j (k - g₁) x‖ ^ 2) + 2 * (∫ x, ‖dS j (g₁ - g) x‖ ^ 2) := by
    intro j _
    have hsum : dS j (k - g) = dS j (k - g₁) + dS j (g₁ - g) := by
      rw [show k - g = (k - g₁) + (g₁ - g) by abel, show (k - g₁) + (g₁ - g) = k - (g₁ - (g₁ - g)) by abel,
        dS_sub, dS_sub, dS_sub, dS_sub]
      abel
    calc ∫ x, ‖dS j (k - g) x‖ ^ 2 ≤ ∫ x, (2 * ‖dS j (k - g₁) x‖ ^ 2 + 2 * ‖dS j (g₁ - g) x‖ ^ 2) := by
          refine integral_mono (integrable_norm_sq_schwartz _)
            (((integrable_norm_sq_schwartz _).const_mul _).add ((integrable_norm_sq_schwartz _).const_mul _))
            fun x => ?_
          simp only
          rw [hsum, add_apply]
          have := norm_add_le (dS j (k - g₁) x) (dS j (g₁ - g) x)
          nlinarith [norm_nonneg (dS j (k - g₁) x), norm_nonneg (dS j (g₁ - g) x),
            norm_nonneg (dS j (k - g₁) x + dS j (g₁ - g) x),
            sq_nonneg (‖dS j (k - g₁) x‖ - ‖dS j (g₁ - g) x‖)]
      _ = 2 * (∫ x, ‖dS j (k - g₁) x‖ ^ 2) + 2 * (∫ x, ‖dS j (g₁ - g) x‖ ^ 2) := by
          rw [integral_add ((integrable_norm_sq_schwartz _).const_mul _) ((integrable_norm_sq_schwartz _).const_mul _),
            integral_const_mul, integral_const_mul]
  calc ∑ j ∈ Finset.range (M + 1), ∫ x, ‖dS j (k - g) x‖ ^ 2
      ≤ ∑ j ∈ Finset.range (M + 1), (2 * (∫ x, ‖dS j (k - g₁) x‖ ^ 2) + 2 * (2 * T' * (Cd * ε) ^ 2)) :=
        Finset.sum_le_sum fun j hj => (hsplit j hj).trans (by linarith [hj2 j hj])
    _ = 2 * (∑ j ∈ Finset.range (M + 1), ∫ x, ‖dS j (k - g₁) x‖ ^ 2) +
          ((M : ℝ) + 1) * (4 * T' * (Cd * ε) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
    _ ≤ 2 * (δ / 4) + δ / 2 := by
        refine add_le_add (by linarith) ?_
        have hε2 : ε ^ 2 ≤ δ / K := (pow_le_of_le_one hε0.le hε1 two_ne_zero).trans hεK
        have hb1 : ((M : ℝ) + 1) * (4 * T' * (Cd * ε) ^ 2) ≤ ((M : ℝ) + 1) * 4 * (T' + 1) * (Cd ^ 2 + 1) * ε ^ 2 := by
          have : (Cd * ε) ^ 2 = Cd ^ 2 * ε ^ 2 := by ring
          rw [this]
          have hM : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
          have : T' * (Cd ^ 2 * ε ^ 2) ≤ (T' + 1) * ((Cd ^ 2 + 1) * ε ^ 2) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
              (by positivity)
          nlinarith
        calc ((M : ℝ) + 1) * (4 * T' * (Cd * ε) ^ 2) ≤ ((M : ℝ) + 1) * 4 * (T' + 1) * (Cd ^ 2 + 1) * ε ^ 2 := hb1
          _ ≤ ((M : ℝ) + 1) * 4 * (T' + 1) * (Cd ^ 2 + 1) * (δ / K) :=
              mul_le_mul_of_nonneg_left hε2 (by positivity)
          _ = δ / 2 := by rw [hK]; field_simp; ring
    _ = δ := by ring

/-! ### Density of the block targets -/

/-- **The block targets of an odd `K`-type block are dense in `L²(0, ∞)`**, for a continuous weight `W > 0` of
polynomial growth, given the `C^k` cosh approximation. -/
theorem denseRange_blockF_odd (hb : CoshApproxIter) {P : (ℝ → ℂ) → ℝ → ℂ} {W : ℝ → ℝ} (hWc : Continuous W)
    (hW0 : ∀ ρ : ℝ, 0 < ρ → 0 ≤ W ρ) (hclaim : ClaimGen P W) (hWpos : ∀ ρ : ℝ, 0 < ρ → 0 < W ρ)
    (hpoly : ∃ (C : ℝ) (N : ℕ), ∀ ρ : ℝ, 0 < ρ → W ρ ≤ C * (1 + ρ ^ 2) ^ N) :
    DenseRange (blockF hWc hW0 hclaim) := by
  obtain ⟨C, N, hpoly⟩ := hpoly
  have hC : 0 ≤ C := by
    have h := (hW0 1 one_pos).trans (hpoly 1 one_pos)
    have hp : (0 : ℝ) < (1 + 1 ^ 2) ^ N := by positivity
    exact nonneg_of_mul_nonneg_left h hp
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ)) with hμ
  have hmem : ∀ k : SchwartzMap ℝ ℂ, MemLp (oddTgtFun W k) 2 μ := fun k =>
    (memLp_oddTgtFun hWc hW0 hpoly k).1
  set B : ℝ := C / 4 * (2 * Real.pi) * 2 ^ (N + 1) with hB
  have hB0 : 0 ≤ B := by positivity
  have hbound : ∀ k : SchwartzMap ℝ ℂ, ‖(hmem k).toLp (oddTgtFun W k)‖ ^ 2 ≤
      B * ∑ j ∈ Finset.range (N + 1 + 1), ∫ x, ‖dS j k x‖ ^ 2 := by
    intro k
    rw [norm_toLp_sq]
    refine (memLp_oddTgtFun hWc hW0 hpoly k).2.trans ?_
    have hS : ∑ j ∈ Finset.range (N + 1 + 1), ((N + 1).choose j : ℝ) * ∫ x, ‖dS j k x‖ ^ 2 ≤
        2 ^ (N + 1) * ∑ j ∈ Finset.range (N + 1 + 1), ∫ x, ‖dS j k x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow (N + 1) j)
        (integral_nonneg fun _ => by positivity)
    calc C / 4 * ∫ ρ in Ioi (0 : ℝ), (1 + ρ ^ 2) ^ (N + 1) * ‖ftC k ρ‖ ^ 2
        ≤ C / 4 * (2 * Real.pi * ∑ j ∈ Finset.range (N + 1 + 1), ((N + 1).choose j : ℝ) * ∫ x, ‖dS j k x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (integral_weight_ftC_le (N + 1) k).2 (by positivity)
      _ ≤ C / 4 * (2 * Real.pi * (2 ^ (N + 1) * ∑ j ∈ Finset.range (N + 1 + 1), ∫ x, ‖dS j k x‖ ^ 2)) := by
          gcongr
      _ = B * ∑ j ∈ Finset.range (N + 1 + 1), ∫ x, ‖dS j k x‖ ^ 2 := by rw [hB]; ring
  have hsub : ∀ k₁ k₂ : SchwartzMap ℝ ℂ, (hmem (k₁ - k₂)).toLp (oddTgtFun W (k₁ - k₂)) =
      (hmem k₁).toLp (oddTgtFun W k₁) - (hmem k₂).toLp (oddTgtFun W k₂) := by
    intro k₁ k₂
    refine Lp.ext ?_
    filter_upwards [(hmem (k₁ - k₂)).coeFn_toLp, (hmem k₁).coeFn_toLp, (hmem k₂).coeFn_toLp,
      Lp.coeFn_sub ((hmem k₁).toLp (oddTgtFun W k₁)) ((hmem k₂).toLp (oddTgtFun W k₂))] with ρ h1 h2 h3 h4
    rw [h1, h4, Pi.sub_apply, h2, h3, oddTgtFun_sub]
  have hFk : ∀ (G : ℝ → ℂ) (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G),
      blockF hWc hW0 hclaim ⟨G, hG, hc⟩ =
        (hmem (coshAbelSchwartz G hG hc)).toLp (oddTgtFun W (coshAbelSchwartz G hG hc)) := by
    intro G hG hc
    refine Lp.ext ?_
    have h1 : (blockF hWc hW0 hclaim ⟨G, hG, hc⟩ : ℝ → ℂ) =ᵐ[μ] blockTgt W G :=
      (memLp_blockTgt hWc hW0 hclaim (G := G) ⟨hG, hc⟩).coeFn_toLp
    filter_upwards [h1, (hmem (coshAbelSchwartz G hG hc)).coeFn_toLp] with ρ h1 h2
    rw [h1, h2, blockTgt_eq_oddTgtFun W G hG hc]
  set Ks := LinearMap.range (blockF hWc hW0 hclaim) with hKs
  have hcl : ∀ k : SchwartzMap ℝ ℂ, (∀ t, k (-t) = k t) → (hmem k).toLp (oddTgtFun W k) ∈ Ks.topologicalClosure := by
    intro k hk
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨G, hG, hc, happ⟩ := exists_coshAbel_approx hb k hk (N + 1)
      (δ := ε ^ 2 / (2 * (B + 1))) (by positivity)
    refine ⟨blockF hWc hW0 hclaim ⟨G, hG, hc⟩, LinearMap.mem_range_self _ _, ?_⟩
    rw [hFk G hG hc, dist_eq_norm, ← hsub]
    have h1 := hbound (k - coshAbelSchwartz G hG hc)
    have h2 : B * ∑ j ∈ Finset.range (N + 1 + 1), ∫ x, ‖dS j (k - coshAbelSchwartz G hG hc) x‖ ^ 2 ≤
        B * (ε ^ 2 / (2 * (B + 1))) := mul_le_mul_of_nonneg_left happ hB0
    have h3 : B * (ε ^ 2 / (2 * (B + 1))) < ε ^ 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_pos hε]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((h1.trans h2).trans_lt h3)
  have hbot : Ksᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hu' : u ∈ Ks.topologicalClosureᗮ := by rw [Submodule.orthogonal_closure]; exact hu
    set wt : ℝ → ℂ := fun x => ((Real.sqrt (rhoCothR x * W x) / 2 : ℝ) : ℂ) with hwt
    have hloc : LocallyIntegrableOn (fun x => wt x * u x) (Ioi (0 : ℝ)) μ :=
      (((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn _).continuousOn_mul
        (continuousOn_weight hWc) isOpen_Ioi.isLocallyClosed
    have hzero := (isOpen_Ioi (a := (0 : ℝ))).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x => wt x * u x) (μ := μ) hloc ?_
    · rw [Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [hzero, ae_restrict_mem measurableSet_Ioi] with x hx hx0
      rcases mul_eq_zero.1 (hx hx0) with h | h
      · exfalso
        have hpos : 0 < Real.sqrt (rhoCothR x * W x) / 2 :=
          div_pos (Real.sqrt_pos.2 (mul_pos (rhoCothR_pos hx0) (hWpos x hx0))) two_pos
        have : (Real.sqrt (rhoCothR x * W x) / 2 : ℝ) = 0 := by
          simp only [hwt] at h; exact_mod_cast h
        linarith
      · simpa using h
    · intro g hg hgc hgs
      set Ψ : ℝ → ℝ := fun x => g x + g (-x) with hΨ
      have hΨs : ContDiff ℝ ∞ Ψ := hg.add (hg.comp contDiff_neg)
      have hΨc : HasCompactSupport Ψ := hgc.add (hgc.comp_homeomorph (Homeomorph.neg ℝ))
      have hΨe : ∀ x, Ψ (-x) = Ψ x := fun x => by simp only [hΨ, neg_neg, add_comm]
      obtain ⟨h, hhe, hF⟩ := exists_even_schwartz_fourier Ψ hΨs hΨc hΨe
      have hftC : ∀ x : ℝ, ftC h x = ((Ψ x : ℝ) : ℂ) := by
        intro x
        rw [ftC_eq_fourier, hF, show 2 * Real.pi * (-x / (2 * Real.pi)) = -x by field_simp, hΨe]
      have h0 := Submodule.inner_right_of_mem_orthogonal (hcl h hhe) hu'
      rw [MeasureTheory.L2.inner_def] at h0
      rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [(hmem h).coeFn_toLp, ae_restrict_mem measurableSet_Ioi] with x hx hx0
      have hgx : g (-x) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        have := hgs hm
        simp only [mem_Ioi] at this hx0
        linarith
      rw [hx]
      simp only [oddTgtFun, hftC, hΨ, hgx, add_zero, hwt, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Complex.real_smul]
      ring
  rw [denseRange_iff_closure_range]
  have htop := Submodule.topologicalClosure_eq_top_iff.2 hbot
  have e : (Ks.topologicalClosure : Set (Lp ℂ 2 μ)) = closure (Set.range (blockF hWc hW0 hclaim)) := by
    rw [Submodule.topologicalClosure_coe, hKs, LinearMap.coe_range]
  rw [← e, htop, Submodule.top_coe]

/-! ### The two odd families -/

lemma sameWeight_poly (j k : ℕ) :
    ∃ (C : ℝ) (N : ℕ), ∀ ρ : ℝ, 0 < ρ → ρ ^ 2 * Wn j ρ * Wn k ρ ≤ C * (1 + ρ ^ 2) ^ N := by
  obtain ⟨Cj, hCj, hj⟩ := Wn_le_poly j
  obtain ⟨Ck, hCk, hk⟩ := Wn_le_poly k
  refine ⟨Cj * Ck, j + k + 1, fun ρ _ => ?_⟩
  have h1 : ρ ^ 2 ≤ 1 + ρ ^ 2 := by linarith
  calc ρ ^ 2 * Wn j ρ * Wn k ρ ≤ (1 + ρ ^ 2) * (Cj * (1 + ρ ^ 2) ^ j) * (Ck * (1 + ρ ^ 2) ^ k) :=
        mul_le_mul (mul_le_mul h1 (hj ρ) (Wn_pos j ρ).le (by positivity)) (hk ρ) (Wn_pos k ρ).le (by positivity)
    _ = Cj * Ck * (1 + ρ ^ 2) ^ (j + k + 1) := by ring

lemma oppWeight_poly (s l : ℕ) :
    ∃ (C : ℝ) (N : ℕ), ∀ ρ : ℝ, 0 < ρ → Wn s ρ * Wn l ρ ≤ C * (1 + ρ ^ 2) ^ N := by
  obtain ⟨Cs, hCs, hs⟩ := Wn_le_poly s
  obtain ⟨Cl, hCl, hl⟩ := Wn_le_poly l
  refine ⟨Cs * Cl, s + l, fun ρ _ => ?_⟩
  calc Wn s ρ * Wn l ρ ≤ (Cs * (1 + ρ ^ 2) ^ s) * (Cl * (1 + ρ ^ 2) ^ l) :=
        mul_le_mul (hs ρ) (hl ρ) (Wn_pos l ρ).le (by positivity)
    _ = Cs * Cl * (1 + ρ ^ 2) ^ (s + l) := by ring

/-- **The Plancherel isometry of the same-sign odd block `(1/2 + j, 1/2 + k)` is onto `L²(0, ∞)`**, given the `C^k`
cosh approximation. -/
theorem sameBlockIso_surjective (hb : CoshApproxIter) (j k : ℕ) : Function.Surjective (sameBlockIso j k) := by
  have hdense := denseRange_blockF_odd hb (continuous_sameWeight j k)
    (fun ρ _ => by have := Wn_pos j ρ; have := Wn_pos k ρ; positivity) (sameClaim_all j k)
    (fun ρ hρ => by have := Wn_pos j ρ; have := Wn_pos k ρ; positivity) (sameWeight_poly j k)
  have hcl : IsClosed (Set.range (sameBlockIso j k)) := (sameBlockIso j k).isometry.isClosedEmbedding.isClosed_range
  have hsub : Set.range (blockF (continuous_sameWeight j k)
      (fun ρ _ => by have := Wn_pos j ρ; have := Wn_pos k ρ; positivity) (sameClaim_all j k)) ⊆
      Set.range (sameBlockIso j k) := by
    rintro _ ⟨G, rfl⟩
    exact ⟨blockE (good_sameProf k j) G, blockL2_apply _ _ _ _ (denseRange_sameBlockE j k) G⟩
  have huniv : Set.range (sameBlockIso j k) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hdense.closure_range]
    exact hcl.closure_subset_iff.2 hsub
  intro u
  have : u ∈ Set.range (sameBlockIso j k) := by rw [huniv]; trivial
  exact this

/-- **The Plancherel isometry of the continuous part of the opposite-sign odd block `(1/2 + s, -(1/2 + l))` is onto
`L²(0, ∞)`**, given the `C^k` cosh approximation. -/
theorem oppBlockIso_surjective (hb : CoshApproxIter) (s l : ℕ) : Function.Surjective (oppBlockIso s l) := by
  have hdense := denseRange_blockF_odd hb (continuous_oppWeight s l)
    (fun ρ _ => by have := Wn_pos s ρ; have := Wn_pos l ρ; positivity) (oppClaim_all s l)
    (fun ρ _ => by have := Wn_pos s ρ; have := Wn_pos l ρ; positivity) (oppWeight_poly s l)
  have hcl : IsClosed (Set.range (oppBlockIso s l)) := (oppBlockIso s l).isometry.isClosedEmbedding.isClosed_range
  have hsub : Set.range (blockF (continuous_oppWeight s l)
      (fun ρ _ => by have := Wn_pos s ρ; have := Wn_pos l ρ; positivity) (oppClaim_all s l)) ⊆
      Set.range (oppBlockIso s l) := by
    rintro _ ⟨G, rfl⟩
    exact ⟨blockEcl (good_oppProf l s) G, blockL2Cl_apply _ _ _ _ G⟩
  have huniv : Set.range (oppBlockIso s l) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hdense.closure_range]
    exact hcl.closure_subset_iff.2 hsub
  intro u
  have : u ∈ Set.range (oppBlockIso s l) := by rw [huniv]; trivial
  exact this

end Lightlike.Lorentz.SL2ROddPlancherel
