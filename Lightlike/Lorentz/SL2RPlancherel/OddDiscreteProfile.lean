import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.DiscreteBlock

/-!
# The radial profiles of the odd discrete series `D_{2ν+1}⁻` as vectors of `L²(0, ∞)`

For `s, l ∈ ℕ` and `1 ≤ ν ≤ min(l, s)` the radial profile
`ψ_ν = ⟨e_{s-ν}, D_{2ν+1}(a(ξ)) e_{l-ν}⟩` of the antiholomorphic series `D_{2ν+1}⁻` of `K`-type `(l + 1/2, -(s + 1/2))`
times `√(sinh ξ)` is a vector `psiVecO s l ν` of `L²(0, ∞)`. The `min(l, s)` vectors are mutually orthogonal
(`inner_psiVecO_psiVecO_ne`) and nonzero (`psiVecO_ne_zero`), with `‖ψ_ν‖² = 2 ‖e_{s-ν}‖² ‖e_{l-ν}‖² / 2ν`
(`norm_sq_psiVecO`).
-/

open MeasureTheory Set Filter Topology Real Lightlike.Lorentz.SL2R Lightlike.Lorentz
open scoped ContDiff InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

lemma two_le_oddIdx {s l : ℕ} (ν : OppIdx s l) : 2 ≤ 2 * nu ν + 1 := by have := nu_pos ν; omega

/-- **The radial profile of `D_{2ν+1}⁻`** in the odd block `(l + 1/2, -(s + 1/2))`: `ξ ↦ ⟨e_{s-ν}, D_{2ν+1}(a(ξ)) e_{l-ν}⟩`. -/
def psiFunO (s l : ℕ) (ν : OppIdx s l) (ξ : ℝ) : ℂ :=
  profileFun (2 * nu ν + 1) (l - nu ν) (s - nu ν) ((‖kClass (two_le_oddIdx ν) (s - nu ν)‖ ^ 2 : ℝ) : ℂ) ξ

lemma psiFunO_eq_mcoef (s l : ℕ) (ν : OppIdx s l) (ξ : ℝ) :
    psiFunO s l ν ξ = mcoef (2 * nu ν + 1) (kClass (two_le_oddIdx ν) (s - nu ν))
      (kClass (two_le_oddIdx ν) (l - nu ν)) (aR ξ) :=
  profile_eq_mcoef _ _ _ ξ

lemma continuous_psiFunO (s l : ℕ) (ν : OppIdx s l) : Continuous (psiFunO s l ν) :=
  continuous_profileFun _ _ _ (by have := nu_pos ν; omega) _

/-- The profile of `D_{2ν+1}⁻` times `√(sinh ξ)`, as a function. -/
def psiSrcO (s l : ℕ) (ν : OppIdx s l) (ξ : ℝ) : ℂ := ((Real.sqrt (Real.sinh ξ) : ℝ) : ℂ) * psiFunO s l ν ξ

theorem memLp_psiSrcO (s l : ℕ) (ν : OppIdx s l) :
    MemLp (psiSrcO s l ν) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hcont : Continuous (psiSrcO s l ν) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp Real.continuous_sinh)).mul (continuous_psiFunO s l ν)
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hdec : ∀ ξ : ℝ, 0 ≤ ξ → ‖psiFunO s l ν ξ‖ ≤
      profConst (2 * nu ν + 1) (l - nu ν) (s - nu ν)
        ((‖kClass (two_le_oddIdx ν) (s - nu ν)‖ ^ 2 : ℝ) : ℂ) *
        Real.exp (-(((2 * nu ν + 1 : ℕ) : ℝ) * ξ / 2)) :=
    fun ξ hξ => norm_profileFun_le _ _ _ _ hξ
  have hprod : IntegrableOn (fun ξ : ℝ => ((Real.sinh ξ : ℝ) : ℂ) *
      (psiFunO s l ν ξ * (starRingEnd ℂ) (psiFunO s l ν ξ))) (Ioi 0) := by
    have hf : Continuous fun ξ : ℝ => psiFunO s l ν ξ * (starRingEnd ℂ) (psiFunO s l ν ξ) * ((Real.sinh ξ : ℝ) : ℂ) :=
      ((continuous_psiFunO s l ν).mul (Complex.continuous_conj.comp (continuous_psiFunO s l ν))).mul
        (Complex.continuous_ofReal.comp Real.continuous_sinh)
    have := integrableOn_of_decay hf _
      (fun ξ hξ => decay_prod (a := 2 * nu ν + 1) (b := 2 * nu ν + 1) (by have := nu_pos ν; omega) hdec hdec hξ)
    exact this.congr_fun (fun ξ _ => by ring) measurableSet_Ioi
  have h2 := integrableOn_sinh_norm_sq hprod
  refine h2.congr_fun (fun ξ hξ => ?_) measurableSet_Ioi
  have hs : 0 ≤ Real.sinh ξ := (Real.sinh_pos_iff.2 hξ).le
  simp only [psiSrcO, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hs]

/-- **The radial profile of `D_{2ν+1}⁻` as a vector of `L²(0, ∞)`**. -/
def psiVecO (s l : ℕ) (ν : OppIdx s l) : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (memLp_psiSrcO s l ν).toLp (psiSrcO s l ν)

/-- The profiles of two distinct odd series occurring in the block are orthogonal in `L²(0, ∞)`. -/
theorem inner_psiVecO_psiVecO_ne (s l : ℕ) {i i' : OppIdx s l} (h : i ≠ i') :
    inner ℂ (psiVecO s l i) (psiVecO s l i') = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have h1 : (psiVecO s l i : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] psiSrcO s l i :=
    MemLp.coeFn_toLp (memLp_psiSrcO s l i)
  have h2 : (psiVecO s l i' : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] psiSrcO s l i' :=
    MemLp.coeFn_toLp (memLp_psiSrcO s l i')
  have hνl := nu_le_l i
  have hνl' := nu_le_l i'
  have hνs := nu_le_s i
  have hνs' := nu_le_s i'
  have hp1 := nu_pos i
  have hp2 := nu_pos i'
  have hne : 2 * (nu i) + 1 ≠ 2 * (nu i') + 1 := by
    intro he
    apply h
    have : nu i = nu i' := by omega
    exact Fin.ext (by simp only [nu] at this; omega)
  have hpair := profPair_eq_zero_of_ne (2 * (nu i) + 1) (l - (nu i)) (s - (nu i))
    ((‖kClass (two_le_oddIdx i) (s - (nu i))‖ ^ 2 : ℝ) : ℂ)
    (2 * (nu i') + 1) (l - (nu i')) (s - (nu i'))
    ((‖kClass (two_le_oddIdx i') (s - (nu i'))‖ ^ 2 : ℝ) : ℂ) (by omega) (by omega) (by omega)
    hne (by omega) (by omega)
  unfold profPair at hpair
  have hconj := congrArg (starRingEnd ℂ) hpair
  rw [← integral_conj, map_zero] at hconj
  rw [← hconj]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioi] with ξ e1 e2 hξ
  have hs : 0 ≤ Real.sinh ξ := (Real.sinh_pos_iff.2 hξ).le
  have hss : ((Real.sqrt (Real.sinh ξ) : ℝ) : ℂ) * ((Real.sqrt (Real.sinh ξ) : ℝ) : ℂ) =
      ((Real.sinh ξ : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt hs
  rw [e1, e2, psiSrcO, psiSrcO, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
  unfold psiFunO
  linear_combination ((starRingEnd ℂ) (profileFun (2 * nu i + 1) (l - nu i) (s - nu i)
    ((‖kClass (two_le_oddIdx i) (s - nu i)‖ ^ 2 : ℝ) : ℂ) ξ) *
    profileFun (2 * nu i' + 1) (l - nu i') (s - nu i')
      ((‖kClass (two_le_oddIdx i') (s - nu i')‖ ^ 2 : ℝ) : ℂ) ξ) * hss

/-- **The norm of the profile**: `‖ψ_ν‖² = 2 ‖e_{s-ν}‖² ‖e_{l-ν}‖² / 2ν` in `L²(0, ∞)`. -/
theorem norm_sq_psiVecO (s l : ℕ) (i : OppIdx s l) :
    ‖psiVecO s l i‖ ^ 2 =
      2 * ‖kClass (two_le_oddIdx i) (s - (nu i))‖ ^ 2 * ‖kClass (two_le_oddIdx i) (l - (nu i))‖ ^ 2 /
        (((2 * (nu i) + 1 : ℕ) : ℝ) - 1) := by
  have hp := nu_pos i
  have hn2 := two_le_oddIdx i
  have h1 : (psiVecO s l i : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] psiSrcO s l i :=
    MemLp.coeFn_toLp (memLp_psiSrcO s l i)
  have hnorm : inner ℂ (psiVecO s l i) (psiVecO s l i) = ((‖psiVecO s l i‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [MeasureTheory.L2.inner_def] at hnorm
  have hint : ∫ a in Ioi (0 : ℝ), inner ℂ ((psiVecO s l i : ℝ → ℂ) a) ((psiVecO s l i : ℝ → ℂ) a) =
      ((∫ ξ in Ioi (0 : ℝ), Real.sinh ξ * ‖mcoef (2 * (nu i) + 1) (kClass hn2 (s - (nu i)))
        (kClass hn2 (l - (nu i))) (aR ξ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioi] with ξ e1 hξ
    have hs' : 0 ≤ Real.sinh ξ := (Real.sinh_pos_iff.2 hξ).le
    rw [e1, inner_self_eq_norm_sq_to_K, psiSrcO, norm_mul, Complex.norm_real, Real.norm_eq_abs, psiFunO_eq_mcoef]
    norm_cast
    rw [mul_pow, sq_abs, Real.sq_sqrt hs']
    rfl
  rw [hint] at hnorm
  have hpos := integral_sinh_norm_sq_mcoef_aR hn2 (s - (nu i)) (l - (nu i))
  have : ‖psiVecO s l i‖ ^ 2 = ∫ ξ in Ioi (0 : ℝ), Real.sinh ξ * ‖mcoef (2 * (nu i) + 1) (kClass hn2 (s - (nu i)))
        (kClass hn2 (l - (nu i))) (aR ξ)‖ ^ 2 := by exact_mod_cast hnorm.symm
  rw [this, hpos]

/-- **The profiles are nonzero**. -/
theorem psiVecO_ne_zero (s l : ℕ) (i : OppIdx s l) : psiVecO s l i ≠ 0 := by
  intro h0
  have hz : ‖psiVecO s l i‖ ^ 2 = 0 := by rw [h0]; simp
  rw [norm_sq_psiVecO] at hz
  have hp := nu_pos i
  have hn2 := two_le_oddIdx i
  have hej := norm_kClass_pos hn2 (s - (nu i))
  have hel := norm_kClass_pos hn2 (l - (nu i))
  have h2n : (1 : ℝ) < ((2 * (nu i) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * (nu i) + 1)
  have : (0 : ℝ) < 2 * ‖kClass hn2 (s - (nu i))‖ ^ 2 * ‖kClass hn2 (l - (nu i))‖ ^ 2 /
      (((2 * (nu i) + 1 : ℕ) : ℝ) - 1) := by
    have : (0 : ℝ) < ((2 * (nu i) + 1 : ℕ) : ℝ) - 1 := by linarith
    positivity
  linarith

/-- The unit vectors `ψ_ν / ‖ψ_ν‖` of the odd discrete part of the block `(l + 1/2, -(s + 1/2))`. -/
def psiUnitO (s l : ℕ) (ν : OppIdx s l) : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (((‖psiVecO s l ν‖⁻¹ : ℝ)) : ℂ) • psiVecO s l ν

theorem psiUnitO_orthonormal (s l : ℕ) : Orthonormal ℂ (psiUnitO s l) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have hne : ‖psiVecO s l i‖ ≠ 0 := norm_ne_zero_iff.2 (psiVecO_ne_zero s l i)
    simp only [psiUnitO, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_inv, abs_norm]
    field_simp
  · simp only [psiUnitO, inner_smul_left, inner_smul_right, inner_psiVecO_psiVecO_ne s l hij, mul_zero]

end Lightlike.Lorentz.SL2RPlancherel
