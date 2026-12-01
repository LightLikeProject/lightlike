import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddPairSym

/-!
# The Plancherel identity of every odd `K`-type

For a smooth compactly supported `f` on `SL(2,ℝ)` and integers `a, b` the `K × K` component `(2a+1, 2b+1)` satisfies
`‖kkL2 f (2a+1, 2b+1)‖² = contOdd f a b + discOdd f a b` (`norm_sq_kkL2_odd`): the continuous part
`∫_{(0,∞)} ρ coth(πρ) / (π² (2π)⁴) |piCoeffO (2ρ) f a b|² dρ` plus, for `a, b ≥ 0` and `a, b ≤ -1`, the norm of the
discrete part of the block, zero for the same-sign blocks.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate Real

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz.SL2RPlancherel

/-- The component `(2a+1, 2b+1)` of `f`, as a vector of `L²(0, ∞)`, is `π⁻¹` times the source of `kkCoeff f`. -/
theorem kkL2_eq_srcFun {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR)
    (m : Fin 2 → ℤ) :
    kkL2 (hf.toLp f) m = ((Real.pi : ℂ))⁻¹ •
      (memLp_srcFun_of_continuous (contDiff_kkCoeff hF hfF m).continuous
        (hasCompactSupport_kkCoeff hc m)).toLp (srcFun (kkCoeff f m)) := by
  have hfc : Continuous f := continuous_of_entries hF.continuous hfF
  have hmem := memLp_srcFun_of_continuous (contDiff_kkCoeff hF hfF m).continuous (hasCompactSupport_kkCoeff hc m)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine Lp.ext ?_
  filter_upwards [kkL2_toLp_ae hfc hf m, Lp.coeFn_smul ((Real.pi : ℂ))⁻¹ (hmem.toLp (srcFun (kkCoeff f m))),
    MemLp.coeFn_toLp hmem] with ξ e1 e2 e3
  rw [e1, e2, Pi.smul_apply, e3, kkSrc, srcFun, smul_eq_mul, Complex.ofReal_mul]
  field_simp

/-- `piCoeffO t f a b = (2π)² ⟪g, Φ^{-t}_{a,b}⟫` for `g = kkCoeff f (2a+1, 2b+1)`. -/
theorem piCoeffO_eq_pairO_neg (t : ℝ) {f : SL2R → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (a b : ℤ) :
    piCoeffO t f a b = ((2 * π : ℝ) : ℂ) ^ 2 * pairO 1 (-t) a b (kkCoeff f ![2 * a + 1, 2 * b + 1]) := by
  rw [piCoeffO_eq_kkCoeff t hf hc]
  congr 1
  unfold pairO
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
  rw [conj_mcoefO 1 (-t) a b ξ, neg_neg]
  ring

/-- The pairing only changes by the reflection of the indices. -/
lemma pairO_reflect (ν : ℝ) (m n : ℤ) (g : ℝ → ℂ) :
    pairO 1 ν (-1 - m) (-1 - n) g = pairO 1 ν m n g := by
  unfold pairO
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
  rw [show (-1 - m : ℤ) = -m - 1 by ring, show (-1 - n : ℤ) = -n - 1 by ring,
    mcoefO_reflect 1 ν m n ξ]

/-- Swapping the indices flips the parameter, in modulus. -/
lemma norm_pairO_swap (ν : ℝ) (m n : ℤ) (g : ℝ → ℂ) :
    ‖pairO 1 ν m n g‖ = ‖pairO 1 (-ν) n m g‖ := by
  have hpt : ∀ ξ : ℝ, (starRingEnd ℂ) (mcoefO 1 ν m n ξ) =
      (-1 : ℂ) ^ (n - m) * (starRingEnd ℂ) (mcoefO 1 (-ν) n m ξ) := by
    intro ξ
    have h1 := mcoefO_eq_conj 1 ν ξ m n
    have h2 : (starRingEnd ℂ) (mcoefO 1 (-ν) n m ξ) = mcoefO 1 ν n m ξ := by
      rw [conj_mcoefO, neg_neg]
    have h3 := congrArg (starRingEnd ℂ) h1
    rw [map_mul, conj_neg_one_zpow, Complex.conj_conj] at h3
    rw [h3, h2]
  have e : pairO 1 ν m n g = (-1 : ℂ) ^ (n - m) * pairO 1 (-ν) n m g := by
    unfold pairO
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
    rw [hpt ξ]
    ring
  rw [e, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

/-- The continuous contribution of the odd `K`-type `(2a+1, 2b+1)`. -/
def contOdd (f : SL2R → ℂ) (a b : ℤ) : ℝ :=
  ∫ ρ in Ioi (0 : ℝ), rhoCothR ρ / (Real.pi ^ 2 * (2 * Real.pi) ^ 4) * ‖piCoeffO (2 * ρ) f a b‖ ^ 2

/-- The discrete contribution of the odd `K`-type `(2a+1, 2b+1)`: the discrete part of the opposite-sign blocks
`a, b ≥ 0` and `a, b ≤ -1`, zero for the same-sign blocks. -/
def discOdd (F : Lp ℂ 2 haarR) (a b : ℤ) : ℝ :=
  if 0 ≤ a ∧ 0 ≤ b then
    ‖(discSpanO a.toNat b.toNat).orthogonalProjectionOnto (kkL2 F ![2 * a + 1, 2 * b + 1])‖ ^ 2
  else if a ≤ -1 ∧ b ≤ -1 then
    ‖(discSpanO (-1 - a).toNat (-1 - b).toNat).orthogonalProjectionOnto (kkL2 F ![2 * a + 1, 2 * b + 1])‖ ^ 2
  else 0

lemma contOdd_eq_integral (f : SL2R → ℂ) (a b m n : ℤ) (g : ℝ → ℂ)
    (h : ∀ ρ : ℝ, 0 < ρ → ‖piCoeffO (2 * ρ) f a b‖ = (2 * π) ^ 2 * ‖pairO 1 (2 * ρ) m n g‖) :
    contOdd f a b = (π ^ 2)⁻¹ * ∫ ρ in Ioi (0 : ℝ), rhoCothR ρ * ‖pairO 1 (2 * ρ) m n g‖ ^ 2 := by
  unfold contOdd
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have hρ0 : (0 : ℝ) < ρ := hρ
  rw [h ρ hρ0]
  have : (0 : ℝ) < π := Real.pi_pos
  field_simp

lemma norm_sq_smul_inv_pi (v : L2Ioi) : ‖((Real.pi : ℂ))⁻¹ • v‖ ^ 2 = (π ^ 2)⁻¹ * ‖v‖ ^ 2 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_pow, inv_pow]

lemma norm_sq_proj_smul_inv_pi (K : Submodule ℂ L2Ioi) [K.HasOrthogonalProjection] (v : L2Ioi) :
    ‖K.orthogonalProjectionOnto (((Real.pi : ℂ))⁻¹ • v)‖ ^ 2 = (π ^ 2)⁻¹ * ‖K.orthogonalProjectionOnto v‖ ^ 2 := by
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_pow,
    inv_pow]

lemma norm_proj_discSpanO_congr {l l' s s' : ℕ} (h : l = l') (h' : s = s') (v : L2Ioi) :
    ‖(discSpanO l s).orthogonalProjectionOnto v‖ = ‖(discSpanO l' s').orthogonalProjectionOnto v‖ := by
  subst h h'; rfl

/-- The `K × K` component `(2a+1, 2b+1)` of `f` is `π⁻¹` times the source of a smooth compactly supported `g`, and the matrix
coefficient of `π_t(f)` is `(2π)²` times the pairing of `g` at `-t`. -/
theorem kType_core {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR) (a b : ℤ) :
    ∃ (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g),
      kkL2 (hf.toLp f) ![2 * a + 1, 2 * b + 1] = ((Real.pi : ℂ))⁻¹ •
        (memLp_srcFun_of_continuous hg.continuous hgc).toLp (srcFun g) ∧
      ∀ t : ℝ, ‖piCoeffO t f a b‖ = (2 * π) ^ 2 * ‖pairO 1 (-t) a b g‖ := by
  have hfc : Continuous f := continuous_of_entries hF.continuous hfF
  refine ⟨kkCoeff f ![2 * a + 1, 2 * b + 1], contDiff_kkCoeff hF hfF _, hasCompactSupport_kkCoeff hc _,
    kkL2_eq_srcFun hF hfF hc hf _, fun t => ?_⟩
  rw [piCoeffO_eq_pairO_neg t hfc hc, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]

/-- **The Plancherel identity of every odd `K`-type** of a smooth compactly supported `f`:
`‖kkL2 f (2a+1, 2b+1)‖² = contOdd f a b + discOdd f a b`. -/
theorem norm_sq_kkL2_odd {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR) (a b : ℤ) :
    ‖kkL2 (hf.toLp f) ![2 * a + 1, 2 * b + 1]‖ ^ 2 = contOdd f a b + discOdd (hf.toLp f) a b := by
  obtain ⟨g, hg, hgc, hkk, hpi⟩ := kType_core hF hfF hc hf a b
  set S := (memLp_srcFun_of_continuous hg.continuous hgc).toLp (srcFun g) with hS
  have hnorm : ‖kkL2 (hf.toLp f) ![2 * a + 1, 2 * b + 1]‖ ^ 2 = (π ^ 2)⁻¹ * ‖S‖ ^ 2 := by
    rw [hkk, norm_sq_smul_inv_pi]
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · -- opposite sign, both non-negative
    obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    have hpair : ∀ ρ : ℝ, 0 < ρ → ‖piCoeffO (2 * ρ) f (l : ℤ) (s : ℤ)‖ =
        (2 * π) ^ 2 * ‖pairO 1 (2 * ρ) (l : ℤ) (s : ℤ) g‖ := fun ρ _ => by
      rw [hpi, norm_pairO_neg_opp_smooth s l hg hgc]
    have hint := contOdd_eq_integral f (l : ℤ) (s : ℤ) (l : ℤ) (s : ℤ) g hpair
    have key := norm_sq_srcFun_eq_oddOpp s l hg hgc
    have hd : discOdd (hf.toLp f) (l : ℤ) (s : ℤ) = (π ^ 2)⁻¹ * ‖(discSpanO l s).orthogonalProjectionOnto S‖ ^ 2 := by
      have : discOdd (hf.toLp f) (l : ℤ) (s : ℤ) = ‖(discSpanO l s).orthogonalProjectionOnto
          (kkL2 (hf.toLp f) ![2 * (l : ℤ) + 1, 2 * (s : ℤ) + 1])‖ ^ 2 := by simp [discOdd]
      rw [this, hkk, norm_sq_proj_smul_inv_pi]
    rw [hnorm, hint, hd, key]
    ring
  · -- both indices: `a ≥ 0`, `b ≤ -1`: the same-sign block `(1/2 + j, 1/2 + k)` with `j = a`, `-1-k = b`
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = -1 - (k : ℤ) := ⟨(-1 - b).toNat, by omega⟩
    have hpair : ∀ ρ : ℝ, 0 < ρ → ‖piCoeffO (2 * ρ) f (j : ℤ) (-1 - (k : ℤ))‖ =
        (2 * π) ^ 2 * ‖pairO 1 (2 * ρ) (-1 - (k : ℤ)) (j : ℤ) g‖ := fun ρ _ => by
      rw [hpi, norm_pairO_swap (-(2 * ρ)) (j : ℤ) (-1 - (k : ℤ)) g, neg_neg]
    have hint := contOdd_eq_integral f (j : ℤ) (-1 - (k : ℤ)) (-1 - (k : ℤ)) (j : ℤ) g hpair
    have key := norm_sq_sameBlockIso_srcFun j k hg hgc
    have hiso : ‖sameBlockIso j k S‖ = ‖S‖ := (sameBlockIso j k).norm_map S
    have hd : discOdd (hf.toLp f) (j : ℤ) (-1 - (k : ℤ)) = 0 := by
      have h1 : ¬ (0 ≤ (j : ℤ) ∧ 0 ≤ -1 - (k : ℤ)) := by omega
      have h2 : ¬ ((j : ℤ) ≤ -1 ∧ -1 - (k : ℤ) ≤ -1) := by omega
      simp only [discOdd, h1, h2, ↓reduceIte]
    rw [hnorm, hint, hd, ← hiso, key]
    ring
  · -- `a ≤ -1`, `b ≥ 0`: the same-sign block
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = -1 - (k : ℤ) := ⟨(-1 - a).toNat, by omega⟩
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    have hpair : ∀ ρ : ℝ, 0 < ρ → ‖piCoeffO (2 * ρ) f (-1 - (k : ℤ)) (j : ℤ)‖ =
        (2 * π) ^ 2 * ‖pairO 1 (2 * ρ) (-1 - (k : ℤ)) (j : ℤ) g‖ := fun ρ _ => by
      rw [hpi, norm_pairO_neg_same_smooth j k hg hgc]
    have hint := contOdd_eq_integral f (-1 - (k : ℤ)) (j : ℤ) (-1 - (k : ℤ)) (j : ℤ) g hpair
    have key := norm_sq_sameBlockIso_srcFun j k hg hgc
    have hiso : ‖sameBlockIso j k S‖ = ‖S‖ := (sameBlockIso j k).norm_map S
    have hd : discOdd (hf.toLp f) (-1 - (k : ℤ)) (j : ℤ) = 0 := by
      have h1 : ¬ (0 ≤ -1 - (k : ℤ) ∧ 0 ≤ (j : ℤ)) := by omega
      have h2 : ¬ (-1 - (k : ℤ) ≤ -1 ∧ (j : ℤ) ≤ -1) := by omega
      simp only [discOdd, h1, h2, ↓reduceIte]
    rw [hnorm, hint, hd, ← hiso, key]
    ring
  · -- both negative: the opposite-sign block `(l, s) = (-1-a, -1-b)`
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, a = -1 - (l : ℤ) := ⟨(-1 - a).toNat, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s : ℕ, b = -1 - (s : ℤ) := ⟨(-1 - b).toNat, by omega⟩
    have hpair : ∀ ρ : ℝ, 0 < ρ → ‖piCoeffO (2 * ρ) f (-1 - (l : ℤ)) (-1 - (s : ℤ))‖ =
        (2 * π) ^ 2 * ‖pairO 1 (2 * ρ) (l : ℤ) (s : ℤ) g‖ := fun ρ _ => by
      rw [hpi, pairO_reflect (-(2 * ρ)) (l : ℤ) (s : ℤ) g, norm_pairO_neg_opp_smooth s l hg hgc]
    have hint := contOdd_eq_integral f (-1 - (l : ℤ)) (-1 - (s : ℤ)) (l : ℤ) (s : ℤ) g hpair
    have key := norm_sq_srcFun_eq_oddOpp s l hg hgc
    have hd : discOdd (hf.toLp f) (-1 - (l : ℤ)) (-1 - (s : ℤ)) =
        (π ^ 2)⁻¹ * ‖(discSpanO l s).orthogonalProjectionOnto S‖ ^ 2 := by
      have e1 : (-1 - (-1 - (l : ℤ))).toNat = l := by omega
      have e2 : (-1 - (-1 - (s : ℤ))).toNat = s := by omega
      have : discOdd (hf.toLp f) (-1 - (l : ℤ)) (-1 - (s : ℤ)) = ‖(discSpanO l s).orthogonalProjectionOnto
          (kkL2 (hf.toLp f) ![2 * (-1 - (l : ℤ)) + 1, 2 * (-1 - (s : ℤ)) + 1])‖ ^ 2 := by
        have h1 : ¬ (0 ≤ -1 - (l : ℤ) ∧ 0 ≤ -1 - (s : ℤ)) := by omega
        have h2 : (-1 - (l : ℤ) ≤ -1 ∧ -1 - (s : ℤ) ≤ -1) := by omega
        simp only [discOdd, h1, h2, ↓reduceIte]
        exact congrArg (· ^ 2) (norm_proj_discSpanO_congr e1 e2 _)
      rw [this, hkk, norm_sq_proj_smul_inv_pi]
    rw [hnorm, hint, hd, key]
    ring

end Lightlike.Lorentz.SL2ROddPlancherel
