import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.OddDiscreteBlock
import Lightlike.Lorentz.SL2RPlancherel.DiscreteBlock

/-!
# The odd discrete part of `L²(SL(2,ℝ))`, block by block

For `F ∈ L²(SL(2,ℝ))` the squared norm of the projection onto the isotypic subspace of the odd antiholomorphic series `D_{2ν+1}⁻`
is `(2π)²` times the squared norm of the discrete part of the block `(2s+1, 2l+1)` (`discSpanO`), summed over the blocks
(`tsum_norm_sq_discreteBar_odd`); conjugation exchanges `D⁺` and `D⁻` (`tsum_norm_sq_discrete_odd`).
-/

open MeasureTheory Set Filter Topology Real Lightlike.Lorentz.SL2R Lightlike.Lorentz
open scoped ContDiff InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

/-- The normalisation identity `(2π)² u_const² ‖ψ_ν‖² = 1` (odd). -/
lemma two_pi_sq_mul_uConst_sq_mul_norm_sq_odd (s l : ℕ) (ν : OppIdx s l) :
    (2 * π) ^ 2 * (uConst (two_le_oddIdx ν) (s - (nu ν), l - (nu ν))) ^ 2 * ‖psiVecO s l ν‖ ^ 2 = 1 := by
  have hp := nu_pos ν
  have hn2 := two_le_oddIdx ν
  rw [norm_sq_psiVecO]
  have hej := norm_kClass_pos hn2 (s - (nu ν))
  have hel := norm_kClass_pos hn2 (l - (nu ν))
  have hsr := schurRatio_eq hn2
  have hsq : (uConst hn2 (s - (nu ν), l - (nu ν))) ^ 2 =
      (schurRatio hn2 * ‖kClass hn2 (s - (nu ν))‖ ^ 2 * ‖kClass hn2 (l - (nu ν))‖ ^ 2)⁻¹ := by
    unfold uConst
    simp only
    rw [inv_pow, mul_pow, mul_pow, Real.sq_sqrt (schurRatio_pos hn2).le]
  rw [hsq, hsr]
  have h2n : (0 : ℝ) < ((2 * (nu ν) + 1 : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) < ((2 * (nu ν) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * (nu ν) + 1)
    linarith
  have hpi : 0 < π := Real.pi_pos
  field_simp
  norm_num

/-- **The odd discrete coefficient squared**:
`|⟨conj u_p, F⟩|² = (2π)² |⟨ψ_ν, F_{(2s+1, 2l+1)}⟩|² / ‖ψ_ν‖²`. -/
theorem norm_sq_inner_uLpBar_odd (s l : ℕ) (ν : OppIdx s l) (F : Lp ℂ 2 haarR) :
    ‖inner ℂ (uLpBar (two_le_oddIdx ν) (s - (nu ν), l - (nu ν))) F‖ ^ 2 =
      (2 * π) ^ 2 * (‖inner ℂ (psiVecO s l ν) (kkL2 F ![(2 * s + 1 : ℤ), (2 * l + 1 : ℤ)])‖ ^ 2 /
        ‖psiVecO s l ν‖ ^ 2) := by
  have hp := nu_pos ν
  have hn2 := two_le_oddIdx ν
  have hkey := two_pi_sq_mul_uConst_sq_mul_norm_sq_odd s l ν
  have hne : ‖psiVecO s l ν‖ ^ 2 ≠ 0 := by
    have := norm_pos_iff.2 (psiVecO_ne_zero s l ν)
    positivity
  rw [inner_uLpBar_eq_odd]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (uConst_pos hn2 _), abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  generalize ‖psiVecO s l ν‖ = P at hne hkey ⊢
  generalize ‖inner ℂ (psiVecO s l ν) (kkL2 F ![(2 * s + 1 : ℤ), (2 * l + 1 : ℤ)])‖ = a
  generalize uConst hn2 (s - (nu ν), l - (nu ν)) = u at hkey ⊢
  have hP : P ≠ 0 := by rintro rfl; simp at hne
  have e : ((2 * π) ^ 2 * (u * a)) ^ 2 = ((2 * π) ^ 2 * u ^ 2 * P ^ 2) * ((2 * π) ^ 2 * (a ^ 2 / P ^ 2)) := by
    field_simp
  rw [e, hkey, one_mul]

/-- **The odd discrete series part of the block `(2s+1, 2l+1)`**: for `F ∈ L²(SL(2,ℝ))`,
`Σ_ν |⟨conj u_ν, F⟩|² = (2π)² ‖P_{disc}(F_{(2s+1, 2l+1)})‖²`, the sum over the antiholomorphic series `D_{2ν+1}⁻`,
`1 ≤ ν ≤ min(l, s)`. -/
theorem sum_norm_sq_inner_uLpBar_odd (s l : ℕ) (F : Lp ℂ 2 haarR) :
    ∑ ν : OppIdx s l, ‖inner ℂ (uLpBar (two_le_oddIdx ν) (s - (nu ν), l - (nu ν))) F‖ ^ 2 =
      (2 * π) ^ 2 *
        ‖(discSpanO s l).starProjection (kkL2 F ![(2 * s + 1 : ℤ), (2 * l + 1 : ℤ)])‖ ^ 2 := by
  rw [norm_sq_starProjection_discSpanO, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun ν _ => norm_sq_inner_uLpBar_odd s l ν F)

/-- The squared coefficient of `conj u^{2ν+1}_{jk}`, `ν = t₁ + 1`. -/
def coefBarSqO (F : Lp ℂ 2 haarR) (t : ℕ × ℕ × ℕ) : ℝ :=
  ‖inner ℂ (uLpBar (show 2 ≤ 2 * (t.1 + 1) + 1 by omega) (t.2.1, t.2.2)) F‖ ^ 2

lemma summable_coefBarSqO (F : Lp ℂ 2 haarR) : Summable (coefBarSqO F) := by
  have hsum : Summable fun i : Bool × ℕ × (ℕ × ℕ) => ‖inner ℂ (discFam i) F‖ ^ 2 :=
    discFam_orthonormal.inner_products_summable F
  have hinj : Function.Injective
      (fun t : ℕ × ℕ × ℕ => ((false, 2 * t.1 + 1, (t.2.1, t.2.2)) : Bool × ℕ × (ℕ × ℕ))) := by
    intro a b h
    simp only [Prod.mk.injEq, true_and] at h
    obtain ⟨h1, h2, h3⟩ := h
    ext <;> simp_all
  have h := hsum.comp_injective hinj
  refine h.congr (fun t => ?_)
  simp only [Function.comp, discFam, uMinus, coefBarSqO]

/-- **The odd antiholomorphic discrete part, block by block**: for `F ∈ L²(SL(2,ℝ))`,
`Σ_{ν ≥ 1} ‖P_{2ν+1}⁻ F‖² = (2π)² Σ_{s, l} ‖P_{disc}(F_{(2s+1, 2l+1)})‖²`. -/
theorem tsum_norm_sq_discreteBar_odd (F : Lp ℂ 2 haarR) :
    ∑' ν : ℕ, ‖(discreteSpaceBar (show 2 ≤ 2 * (ν + 1) + 1 by omega)).starProjection F‖ ^ 2 =
      (2 * π) ^ 2 * ∑' q : ℕ × ℕ,
        ‖(discSpanO q.1 q.2).starProjection
          (kkL2 F ![(2 * q.1 + 1 : ℤ), (2 * q.2 + 1 : ℤ)])‖ ^ 2 := by
  have hsum := summable_coefBarSqO F
  have hL : ∑' ν : ℕ, ‖(discreteSpaceBar (show 2 ≤ 2 * (ν + 1) + 1 by omega)).starProjection F‖ ^ 2 =
      ∑' t : ℕ × ℕ × ℕ, coefBarSqO F t := by
    rw [hsum.tsum_prod' (fun ν => hsum.prod_factor ν)]
    refine tsum_congr (fun ν => ?_)
    rw [norm_sq_starProjection_discreteBar]
    refine tsum_congr (fun p => ?_)
    rfl
  have h1 : ∑' t : ℕ × ℕ × ℕ, coefBarSqO F t =
      ∑' x : Σ q : ℕ × ℕ, OppIdx q.1 q.2, coefBarSqO F (blockEquiv.symm x) :=
    (blockEquiv.symm.tsum_eq (coefBarSqO F)).symm
  have hsum' : Summable (fun x : Σ q : ℕ × ℕ, OppIdx q.1 q.2 => coefBarSqO F (blockEquiv.symm x)) :=
    (blockEquiv.symm.summable_iff (f := coefBarSqO F)).2 hsum
  rw [hL, h1, hsum'.tsum_sigma' (fun q => Summable.of_finite), ← tsum_mul_left]
  refine tsum_congr (fun q => ?_)
  rw [tsum_fintype, ← sum_norm_sq_inner_uLpBar_odd q.1 q.2 F]
  exact Finset.sum_congr rfl (fun i _ => rfl)

/-- **The odd holomorphic discrete part, block by block**:
`Σ_{ν ≥ 1} ‖P_{2ν+1}⁺ F‖² = (2π)² Σ_{s, l} ‖P_{disc}((conj F)_{(2s+1, 2l+1)})‖²`. -/
theorem tsum_norm_sq_discrete_odd (F : Lp ℂ 2 haarR) :
    ∑' ν : ℕ, ‖(discreteSpace (show 2 ≤ 2 * (ν + 1) + 1 by omega)).starProjection F‖ ^ 2 =
      (2 * π) ^ 2 * ∑' q : ℕ × ℕ,
        ‖(discSpanO q.1 q.2).starProjection
          (kkL2 (star F) ![(2 * q.1 + 1 : ℤ), (2 * q.2 + 1 : ℤ)])‖ ^ 2 := by
  rw [← tsum_norm_sq_discreteBar_odd (star F)]
  exact tsum_congr (fun ν => norm_sq_starProjection_discrete_eq_bar _ F)

end Lightlike.Lorentz.SL2RPlancherel
