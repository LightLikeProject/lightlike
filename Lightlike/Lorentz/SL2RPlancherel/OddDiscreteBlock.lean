import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.OddDiscreteSpan

/-!
# The `K × K` components of the coefficients of `D_{2ν+1}⁻`

For `s, l ∈ ℕ` and `1 ≤ ν ≤ min(l, s)` the `K × K` components of `conj u_p`, `p = (s - ν, l - ν)`, the coefficient of the odd
antiholomorphic series `D_{2ν+1}⁻`, are concentrated at the weight `(2s + 1, 2l + 1)` and equal there to `u_const √sinh ψ_ν`
(`kkL2_uLpBar_eq_odd`); the pairing with `conj u_p` is `(2π)² u_const ⟨ψ_ν, F_{(2s+1, 2l+1)}⟩` (`inner_uLpBar_eq_odd`).
-/

open MeasureTheory Set Filter Topology Real Lightlike.Lorentz.SL2R Lightlike.Lorentz
open scoped ContDiff InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

lemma conj_psiFunO (s l : ℕ) (ν : OppIdx s l) (ξ : ℝ) :
    (starRingEnd ℂ) (psiFunO s l ν ξ) = psiFunO s l ν ξ :=
  conj_profileFun _ _ _ (by simp [Complex.conj_ofReal]) ξ

lemma kkWeight_two_nu_add_one (s l : ℕ) (ν : OppIdx s l) :
    kkWeight (2 * nu ν + 1) (s - nu ν) (l - nu ν) = ![(2 * s + 1 : ℤ), (2 * l + 1 : ℤ)] := by
  have h1 := nu_le_l ν
  have h2 := nu_le_s ν
  unfold kkWeight
  have e1 : ((2 * nu ν + 1 + 2 * (s - nu ν) : ℕ) : ℤ) = 2 * s + 1 := by omega
  have e2 : ((2 * nu ν + 1 + 2 * (l - nu ν) : ℕ) : ℤ) = 2 * l + 1 := by omega
  rw [e1, e2]

/-- **The `K × K` components of `conj u_p`, as vectors of `L²(0, ∞)`**: zero away from the weight, and
`u_const · √sinh ψ_ν` at the weight (the profile of `D_{2ν+1}⁻` is real). -/
theorem kkL2_uLpBar_eq_odd (s l : ℕ) (ν : OppIdx s l) (m : Fin 2 → ℤ) :
    kkL2 (uLpBar (two_le_oddIdx ν) (s - nu ν, l - nu ν)) m =
      if m = ![(2 * s + 1 : ℤ), (2 * l + 1 : ℤ)] then
        ((uConst (two_le_oddIdx ν) (s - nu ν, l - nu ν) : ℝ) : ℂ) • psiVecO s l ν
      else 0 := by
  have hn2 := two_le_oddIdx ν
  set p : ℕ × ℕ := (s - nu ν, l - nu ν) with hp
  have hw : kkWeight (2 * nu ν + 1) p.1 p.2 = ![(2 * s + 1 : ℤ), (2 * l + 1 : ℤ)] := kkWeight_two_nu_add_one s l ν
  have hfc : Continuous (star (uFun hn2 p)) := continuous_star.comp (continuous_uFun hn2 p)
  have hf : MemLp (star (uFun hn2 p)) 2 haarR := (memLp_uFun hn2 p).star
  have hsame : (star (uFun hn2 p)) = fun g => (starRingEnd ℂ) (uFun hn2 p g) := rfl
  have hK := kkL2_toLp hfc hf m
  have hbar : uLpBar hn2 p = hf.toLp (star (uFun hn2 p)) := rfl
  rw [hbar, hK]
  have hcoeff : ∀ ξ, kkCoeff (star (uFun hn2 p)) m ξ =
      if m = kkWeight (2 * nu ν + 1) p.1 p.2 then (starRingEnd ℂ) (phiRad hn2 p ξ) else 0 := by
    intro ξ; rw [hsame]; exact kkCoeff_uBar hn2 p m ξ
  by_cases hm : m = ![(2 * s + 1 : ℤ), (2 * l + 1 : ℤ)]
  · rw [if_pos hm]
    refine Lp.ext ?_
    have h1 : ((memLp_kkSrc hfc hf m).toLp (kkSrc (star (uFun hn2 p)) m) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        kkSrc (star (uFun hn2 p)) m := MemLp.coeFn_toLp _
    have h2 := Lp.coeFn_smul ((uConst hn2 p : ℝ) : ℂ) (psiVecO s l ν)
    have h3 : (psiVecO s l ν : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] psiSrcO s l ν :=
      MemLp.coeFn_toLp (memLp_psiSrcO s l ν)
    filter_upwards [h1, h2, h3] with ξ e1 e2 e3
    rw [e1, e2, Pi.smul_apply, e3, smul_eq_mul, kkSrc, hcoeff ξ, if_pos (hm.trans hw.symm), psiSrcO]
    have hphi : phiRad hn2 p ξ = (uConst hn2 p : ℂ) * psiFunO s l ν ξ := by
      rw [psiFunO_eq_mcoef]; rfl
    rw [hphi, map_mul, Complex.conj_ofReal, conj_psiFunO]
    ring
  · rw [if_neg hm]
    refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    have h1 : ((memLp_kkSrc hfc hf m).toLp (kkSrc (star (uFun hn2 p)) m) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        kkSrc (star (uFun hn2 p)) m := MemLp.coeFn_toLp _
    filter_upwards [h1] with ξ e1
    rw [e1, kkSrc, hcoeff ξ, if_neg (fun h => hm (h.trans hw))]
    simp

/-- **The pairing with `conj u_p` in the odd block**: for `F ∈ L²(SL(2,ℝ))`,
`⟨conj u_p, F⟩ = (2π)² u_const ⟨ψ_ν, F_{(2s+1, 2l+1)}⟩`. -/
theorem inner_uLpBar_eq_odd (s l : ℕ) (ν : OppIdx s l) (F : Lp ℂ 2 haarR) :
    inner ℂ (uLpBar (two_le_oddIdx ν) (s - nu ν, l - nu ν)) F =
      ((2 * π : ℝ) : ℂ) ^ 2 *
        (((uConst (two_le_oddIdx ν) (s - nu ν, l - nu ν) : ℝ) : ℂ) *
          inner ℂ (psiVecO s l ν) (kkL2 F ![(2 * s + 1 : ℤ), (2 * l + 1 : ℤ)])) := by
  rw [inner_eq_tsum_kkL2, tsum_eq_single ![(2 * s + 1 : ℤ), (2 * l + 1 : ℤ)]]
  · rw [kkL2_uLpBar_eq_odd, if_pos rfl, inner_smul_left, Complex.conj_ofReal]
  · intro m hm
    rw [kkL2_uLpBar_eq_odd, if_neg hm, inner_zero_left]

end Lightlike.Lorentz.SL2RPlancherel
