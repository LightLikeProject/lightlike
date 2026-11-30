import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddSum

/-!
# The continuous part of the odd `K`-types as one integral

`∑_{a,b} contOdd f a b = ∫_{(0,∞)} ρ coth(πρ) / (π² (2π)⁴) ∑_{a,b} |piCoeffO (2ρ) f a b|² dρ`
(`tsum_contOdd_eq_integral`): each integrand is the square of the modulus of a vector of `L²(0, ∞)` (the image of the component
by the block isometry), hence integrable (`integrableOn_contOddFun`), and the sum of the integrals converges
(`tsum_norm_sq_kkL2_odd`'s summands are summable).
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The integrand of `contOdd`. -/
def contOddFun (f : SL2R → ℂ) (a b : ℤ) (ρ : ℝ) : ℝ :=
  rhoCothR ρ / (Real.pi ^ 2 * (2 * Real.pi) ^ 4) * ‖piCoeffO (2 * ρ) f a b‖ ^ 2

lemma sq_norm_transO (c : ℝ → ℂ) (W : ℝ → ℝ) (m n : ℤ) (χ : ℝ → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ‖c (2 * ρ)‖ ^ 2 = W ρ) (hW : 0 < W ρ) :
    ‖transO c W m n χ ρ‖ ^ 2 = rhoCothR ρ * ‖pairO 1 (2 * ρ) m n χ‖ ^ 2 := by
  rw [norm_transO c W m n χ hρ hc hW, mul_pow, Real.sq_sqrt (rhoCothR_nonneg hρ)]

lemma contOddFun_eq (f : SL2R → ℂ) (a b m n : ℤ) (g : ℝ → ℂ)
    (h : ∀ ρ : ℝ, 0 < ρ → ‖piCoeffO (2 * ρ) f a b‖ = (2 * π) ^ 2 * ‖pairO 1 (2 * ρ) m n g‖) {ρ : ℝ}
    (hρ : 0 < ρ) :
    contOddFun f a b ρ = (π ^ 2)⁻¹ * (rhoCothR ρ * ‖pairO 1 (2 * ρ) m n g‖ ^ 2) := by
  unfold contOddFun
  rw [h ρ hρ]
  have : (0 : ℝ) < π := Real.pi_pos
  field_simp

lemma exists_L2_of_block (B : L2Ioi →L[ℂ] L2Ioi) (S : L2Ioi) (T : ℝ → ℂ)
    (hT : (B S : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] T) (f : SL2R → ℂ) (a b m n : ℤ) (g : ℝ → ℂ)
    (hpair : ∀ ρ : ℝ, 0 < ρ → ‖piCoeffO (2 * ρ) f a b‖ = (2 * π) ^ 2 * ‖pairO 1 (2 * ρ) m n g‖)
    (hnorm : ∀ ρ : ℝ, 0 < ρ → ‖T ρ‖ ^ 2 = rhoCothR ρ * ‖pairO 1 (2 * ρ) m n g‖ ^ 2) :
    ∃ H : L2Ioi, ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))), ‖(H : ℝ → ℂ) ρ‖ ^ 2 = contOddFun f a b ρ := by
  refine ⟨((Real.pi : ℂ))⁻¹ • B S, ?_⟩
  filter_upwards [Lp.coeFn_smul ((Real.pi : ℂ))⁻¹ (B S), hT, ae_restrict_mem measurableSet_Ioi] with ρ h1 h2 hρ
  have hρ0 : (0 : ℝ) < ρ := hρ
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_pow, hnorm ρ hρ0, contOddFun_eq f a b m n g hpair hρ0, inv_pow]

/-- **Every odd integrand is the square of a block transform.** -/
theorem exists_L2_contOdd {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR)
    (a b : ℤ) :
    ∃ H : L2Ioi, ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))), ‖(H : ℝ → ℂ) ρ‖ ^ 2 = contOddFun f a b ρ := by
  obtain ⟨g, hg, hgc, hkk, hpi⟩ := kType_core hF hfF hc hf a b
  set S := (memLp_srcFun_of_continuous hg.continuous hgc).toLp (srcFun g) with hS
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    exact exists_L2_of_block (oppCLM s l) S (transOppO s l g) (oppBlock_srcFun s l hg hgc) f (l : ℤ) (s : ℤ)
      (l : ℤ) (s : ℤ) g (fun ρ _ => by rw [hpi, norm_pairO_neg_opp_smooth s l hg hgc])
      (fun ρ hρ => sq_norm_transO _ _ _ _ _ hρ (norm_sq_oppConstO s l ρ)
        (by have := Wn_pos s ρ; have := Wn_pos l ρ; positivity))
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = -1 - (k : ℤ) := ⟨(-1 - b).toNat, by omega⟩
    exact exists_L2_of_block (sameBlockIso j k).toContinuousLinearMap S (transSameO j k g)
      (sameBlockIso_srcFun j k hg hgc) f (j : ℤ) (-1 - (k : ℤ)) (-1 - (k : ℤ)) (j : ℤ) g
      (fun ρ _ => by rw [hpi, norm_pairO_swap (-(2 * ρ)) (j : ℤ) (-1 - (k : ℤ)) g, neg_neg])
      (fun ρ hρ => sq_norm_transO _ _ _ _ _ hρ (norm_sq_sameConstO j k ρ)
        (by have := Wn_pos j ρ; have := Wn_pos k ρ; positivity))
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = -1 - (k : ℤ) := ⟨(-1 - a).toNat, by omega⟩
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    exact exists_L2_of_block (sameBlockIso j k).toContinuousLinearMap S (transSameO j k g)
      (sameBlockIso_srcFun j k hg hgc) f (-1 - (k : ℤ)) (j : ℤ) (-1 - (k : ℤ)) (j : ℤ) g
      (fun ρ _ => by rw [hpi, norm_pairO_neg_same_smooth j k hg hgc])
      (fun ρ hρ => sq_norm_transO _ _ _ _ _ hρ (norm_sq_sameConstO j k ρ)
        (by have := Wn_pos j ρ; have := Wn_pos k ρ; positivity))
  · obtain ⟨l, rfl⟩ : ∃ l : ℕ, a = -1 - (l : ℤ) := ⟨(-1 - a).toNat, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s : ℕ, b = -1 - (s : ℤ) := ⟨(-1 - b).toNat, by omega⟩
    exact exists_L2_of_block (oppCLM s l) S (transOppO s l g) (oppBlock_srcFun s l hg hgc) f
      (-1 - (l : ℤ)) (-1 - (s : ℤ)) (l : ℤ) (s : ℤ) g
      (fun ρ _ => by
        rw [hpi, pairO_reflect (-(2 * ρ)) (l : ℤ) (s : ℤ) g, norm_pairO_neg_opp_smooth s l hg hgc])
      (fun ρ hρ => sq_norm_transO _ _ _ _ _ hρ (norm_sq_oppConstO s l ρ)
        (by have := Wn_pos s ρ; have := Wn_pos l ρ; positivity))

theorem integrableOn_contOddFun {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR)
    (a b : ℤ) : IntegrableOn (contOddFun f a b) (Ioi 0) := by
  obtain ⟨H, hH⟩ := exists_L2_contOdd hF hfF hc hf a b
  exact ((Lp.memLp H).integrable_norm_pow two_ne_zero).congr hH

lemma contOddFun_nonneg (f : SL2R → ℂ) (a b : ℤ) {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ contOddFun f a b ρ := by
  have := rhoCothR_nonneg hρ
  unfold contOddFun
  positivity

/-- **The continuous part of the odd `K`-types as one integral.** -/
theorem tsum_contOdd_eq_integral {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR) :
    ∑' p : ℤ × ℤ, contOdd f p.1 p.2 =
      ∫ ρ in Ioi (0 : ℝ), rhoCothR ρ / (Real.pi ^ 2 * (2 * Real.pi) ^ 4) *
        ∑' p : ℤ × ℤ, ‖piCoeffO (2 * ρ) f p.1 p.2‖ ^ 2 := by
  have hS : Summable fun p : ℤ × ℤ => ‖kkL2 (hf.toLp f) (oddIdx p)‖ ^ 2 :=
    (summable_norm_sq_kkL2 _).comp_injective oddIdx_injective
  have hSc : Summable fun p : ℤ × ℤ => contOdd f p.1 p.2 :=
    hS.of_nonneg_of_le (fun p => contOdd_nonneg f _ _) (fun p => by
      rw [show oddIdx p = ![2 * p.1 + 1, 2 * p.2 + 1] from rfl, norm_sq_kkL2_odd hF hfF hc hf p.1 p.2]
      linarith [discOdd_nonneg (hf.toLp f) p.1 p.2])
  have hnorm : ∀ p : ℤ × ℤ, ∫ ρ in Ioi (0 : ℝ), ‖contOddFun f p.1 p.2 ρ‖ = contOdd f p.1 p.2 :=
    fun p => by
      rw [contOdd]
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
      rw [Real.norm_of_nonneg (contOddFun_nonneg f _ _ hρ)]
      rfl
  have h := integral_tsum_of_summable_integral_norm
    (fun p : ℤ × ℤ => integrableOn_contOddFun hF hfF hc hf p.1 p.2)
    (hSc.congr fun p => (hnorm p).symm)
  have e : ∀ p : ℤ × ℤ, ∫ ρ in Ioi (0 : ℝ), contOddFun f p.1 p.2 ρ = contOdd f p.1 p.2 :=
    fun p => rfl
  rw [tsum_congr e] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
  simp only [contOddFun]
  rw [tsum_mul_left]

end Lightlike.Lorentz.SL2ROddPlancherel
