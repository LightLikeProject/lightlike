import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.PlancherelEvenTsum

/-!
# The continuous part of the even `K`-types as one integral

For a smooth compactly supported `f` on `SL(2,ℝ)`, the continuous contributions of the even
`K`-types add up under the integral (`tsum_contEven_eq_integral`):
`∑_{a,b} contEven f a b = ∫_{(0,∞)} ρ tanh(πρ) / (π² (2π)⁴) · ∑_{a,b} |piCoeff (2ρ) f a b|² dρ`.
Each integrand is `|H(ρ)|²` for a block transform `H ∈ L²(0, ∞)` (`exists_L2_contEven`), hence
integrable, and the integrals are summable by `tsum_norm_sq_kkL2_even`.
Layer 2c-v of the Plancherel formula on `SL(2,ℝ)`, milestone HA3.
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

/-- The integrand of `contEven`. -/
def contEvenFun (f : SL2R → ℂ) (a b : ℤ) (ρ : ℝ) : ℝ :=
  ρ * Real.tanh (Real.pi * ρ) / (Real.pi ^ 2 * (2 * Real.pi) ^ 4) * ‖piCoeff (2 * ρ) f a b‖ ^ 2

/-- Every even integrand is the square of a block transform. -/
theorem exists_L2_contEven {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ}
    (hF : ContDiff ℝ ∞ F) (hfF : ∀ g : SL2R, f g = F fun i j => g i j)
    (hc : HasCompactSupport f) (hf : MemLp f 2 haarR) (a b : ℤ) :
    ∃ H : L2Ioi, ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖(H : ℝ → ℂ) ρ‖ ^ 2 = contEvenFun f a b ρ := by
  by_cases h1 : 0 ≤ a ∧ b ≤ 0
  · set r := a.toNat
    set l := (-b).toNat
    have ha : a = (r : ℤ) := by omega
    have hb : b = -(l : ℤ) := by omega
    have key := norm_sq_blockL2_kkL2_of_contDiff hF hfF hc hf r l
    rw [← ha, ← hb] at key
    exact ⟨_, key⟩
  by_cases h2 : a ≤ 0 ∧ 0 ≤ b
  · set r := (-a).toNat
    set l := b.toNat
    have ha : a = -(r : ℤ) := by omega
    have hb : b = (l : ℤ) := by omega
    have key := norm_sq_blockL2_kkL2_refl_of_contDiff hF hfF hc hf r l
    rw [← ha, ← hb] at key
    exact ⟨_, key⟩
  by_cases h3 : 0 < a ∧ 0 < b
  · set s := a.toNat
    set l := b.toNat
    have ha : a = (s : ℤ) := by omega
    have hb : b = (l : ℤ) := by omega
    have key := norm_sq_blockL2N_kkL2_of_smooth hF hfF hc hf s l
    rw [← ha, ← hb] at key
    exact ⟨_, key⟩
  · set s := (-a).toNat
    set l := (-b).toNat
    have ha : a = -(s : ℤ) := by omega
    have hb : b = -(l : ℤ) := by omega
    have key := norm_sq_blockL2N_kkL2_neg_of_contDiff hF hfF hc hf s l
    rw [← ha, ← hb] at key
    exact ⟨_, key⟩

theorem integrableOn_contEvenFun {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ}
    (hF : ContDiff ℝ ∞ F) (hfF : ∀ g : SL2R, f g = F fun i j => g i j)
    (hc : HasCompactSupport f) (hf : MemLp f 2 haarR) (a b : ℤ) :
    IntegrableOn (contEvenFun f a b) (Ioi 0) := by
  obtain ⟨H, hH⟩ := exists_L2_contEven hF hfF hc hf a b
  exact ((Lp.memLp H).integrable_norm_pow two_ne_zero).congr hH

lemma contEvenFun_nonneg (f : SL2R → ℂ) (a b : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ contEvenFun f a b ρ := by
  have := tanh_nonneg_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi * ρ)
  unfold contEvenFun
  positivity

/-- **The continuous part of the even `K`-types as one integral.** -/
theorem tsum_contEven_eq_integral {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ}
    (hF : ContDiff ℝ ∞ F) (hfF : ∀ g : SL2R, f g = F fun i j => g i j)
    (hc : HasCompactSupport f) (hf : MemLp f 2 haarR) :
    ∑' p : ℤ × ℤ, contEven f p.1 p.2 =
      ∫ ρ in Ioi (0 : ℝ), ρ * Real.tanh (Real.pi * ρ) / (Real.pi ^ 2 * (2 * Real.pi) ^ 4) *
        ∑' p : ℤ × ℤ, ‖piCoeff (2 * ρ) f p.1 p.2‖ ^ 2 := by
  have hS : Summable fun p : ℤ × ℤ => ‖kkL2 (hf.toLp f) (evenIdx p)‖ ^ 2 :=
    (summable_norm_sq_kkL2 _).comp_injective evenIdx_injective
  have hSc : Summable fun p : ℤ × ℤ => contEven f p.1 p.2 :=
    hS.of_nonneg_of_le (fun p => contEven_nonneg f _ _) (fun p => by
      rw [show evenIdx p = ![2 * p.1, 2 * p.2] from rfl, norm_sq_kkL2_even hF hfF hc hf p.1 p.2]
      linarith [discEven_nonneg (hf.toLp f) p.1 p.2])
  have hnorm : ∀ p : ℤ × ℤ, ∫ ρ in Ioi (0 : ℝ), ‖contEvenFun f p.1 p.2 ρ‖ = contEven f p.1 p.2 :=
    fun p => by
      rw [contEven]
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
      rw [Real.norm_of_nonneg (contEvenFun_nonneg f _ _ hρ)]
      rfl
  have h := integral_tsum_of_summable_integral_norm
    (fun p : ℤ × ℤ => integrableOn_contEvenFun hF hfF hc hf p.1 p.2)
    (hSc.congr fun p => (hnorm p).symm)
  have e : ∀ p : ℤ × ℤ, ∫ ρ in Ioi (0 : ℝ), contEvenFun f p.1 p.2 ρ = contEven f p.1 p.2 :=
    fun p => rfl
  rw [tsum_congr e] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
  simp only [contEvenFun]
  rw [tsum_mul_left]

end Lightlike.Lorentz.SL2RPlancherel
