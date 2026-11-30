import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelAll
import Lightlike.Lorentz.SL2RPlancherel.L2Dense

/-!
# The Plancherel formula for every `F ∈ L²(SL(2,ℝ))`

Every `K × K` component `kkL2 F m` of `F ∈ L²(SL(2,ℝ))` is mapped by the block isometry of its block to a vector of
`L²(0, ∞)`: `evenOut F (a, b)` for the even `K`-type `(2a, 2b)` and `oddOut F (a, b)` for the odd `K`-type `(2a+1, 2b+1)`
(the same-sign blocks by the whole isometry, the opposite-sign blocks by the isometry of the continuous part).  They are continuous
in `F`; Parseval for the components, the vanishing of mixed parity and the decomposition of each block into continuous and discrete
part give, for every `F`, the Plancherel identity `plancherel_L2`.  For `F` in the smooth class (dense in `L²`,
`exists_smoothClass_approx`) the moduli of the outputs are the explicit principal-series expressions
`ρ tanh(πρ) / (π² (2π)⁴) |piCoeff (2ρ) f a b|²` and `ρ coth(πρ) / (π² (2π)⁴) |piCoeffO (2ρ) f a b|²` (`norm_sq_evenOut_ae`,
`norm_sq_oddOut_ae`), so the outputs are the unique continuous extensions of the transform of the smooth class to `L²`.
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

lemma continuous_star_L2Ioi : Continuous fun F : L2Ioi => star F := by
  refine (Isometry.of_dist_eq fun F G => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← star_sub_Lp2, norm_star_Lp2]

/-- **Conjugation reverses the `K`-types, for every `F ∈ L²`**: `kkL2 (star F) (-m) = star (kkL2 F m)`. -/
theorem kkL2_star (F : Lp ℂ 2 haarR) (m : Fin 2 → ℤ) : kkL2 (star F) (-m) = star (kkL2 F m) := by
  refine denseRange_kkE.induction_on F (isClosed_eq
    ((continuous_kkL2_apply _).comp continuous_star_Lp)
    (continuous_star_L2Ioi.comp (continuous_kkL2_apply m))) ?_
  intro f
  rw [kkE_apply]
  exact kkL2_star_toLp f.2.1 f.2.2 m

/-- The block output of the even `K`-type `(2a, 2b)` of `F ∈ L²`: the same-sign blocks `ab ≤ 0` by the whole isometry, the
opposite-sign blocks `ab > 0` by the isometry of the continuous part. -/
def evenOut (F : Lp ℂ 2 haarR) (p : ℤ × ℤ) : L2Ioi :=
  if 0 ≤ p.1 ∧ p.2 ≤ 0 then Lightlike.Lorentz.SL2RPlancherel.blockL2 p.1.toNat (-p.2).toNat (kkL2 F ![2 * p.1, 2 * p.2])
  else if p.1 ≤ 0 ∧ 0 ≤ p.2 then Lightlike.Lorentz.SL2RPlancherel.blockL2 (-p.1).toNat p.2.toNat (kkL2 F ![2 * p.1, 2 * p.2])
  else if 0 < p.1 ∧ 0 < p.2 then
    blockL2N p.1.toNat p.2.toNat ((contPartN p.1.toNat p.2.toNat).orthogonalProjectionOnto
      (kkL2 F ![2 * p.1, 2 * p.2]))
  else blockL2N (-p.1).toNat (-p.2).toNat ((contPartN (-p.1).toNat (-p.2).toNat).orthogonalProjectionOnto
      (kkL2 F ![2 * p.1, 2 * p.2]))

/-- The block output of the odd `K`-type `(2a+1, 2b+1)` of `F ∈ L²`: the same-sign blocks (`a ≥ 0 > b` and `b ≥ 0 > a`) by the
whole isometry, the opposite-sign blocks (`a, b ≥ 0` and `a, b ≤ -1`) by the isometry of the continuous part. -/
def oddOut (F : Lp ℂ 2 haarR) (p : ℤ × ℤ) : L2Ioi :=
  if 0 ≤ p.1 ∧ 0 ≤ p.2 then oppCLM p.2.toNat p.1.toNat (kkL2 F ![2 * p.1 + 1, 2 * p.2 + 1])
  else if p.1 ≤ -1 ∧ p.2 ≤ -1 then
    oppCLM (-1 - p.2).toNat (-1 - p.1).toNat (kkL2 F ![2 * p.1 + 1, 2 * p.2 + 1])
  else if p.1 ≤ -1 then sameBlockIso p.2.toNat (-1 - p.1).toNat (kkL2 F ![2 * p.1 + 1, 2 * p.2 + 1])
  else sameBlockIso p.1.toNat (-1 - p.2).toNat (kkL2 F ![2 * p.1 + 1, 2 * p.2 + 1])

/-- **The Plancherel identity of every even `K`-type, for every `F ∈ L²`.** -/
theorem norm_sq_kkL2_even_L2 (F : Lp ℂ 2 haarR) (a b : ℤ) :
    ‖kkL2 F ![2 * a, 2 * b]‖ ^ 2 = ‖evenOut F (a, b)‖ ^ 2 + discEven F a b := by
  by_cases h1 : 0 ≤ a ∧ b ≤ 0
  · have hd : discEven F a b = 0 := by
      have e1 : ¬ (1 ≤ a ∧ 1 ≤ b) := by omega
      have e2 : ¬ (a ≤ -1 ∧ b ≤ -1) := by omega
      simp only [discEven, e1, e2, ↓reduceIte]
    simp only [evenOut, h1, and_self, ↓reduceIte, hd, add_zero]
    rw [LinearIsometry.norm_map]
  by_cases h2 : a ≤ 0 ∧ 0 ≤ b
  · have hd : discEven F a b = 0 := by
      have e1 : ¬ (1 ≤ a ∧ 1 ≤ b) := by omega
      have e2 : ¬ (a ≤ -1 ∧ b ≤ -1) := by omega
      simp only [discEven, e1, e2, ↓reduceIte]
    simp only [evenOut, h1, h2, and_self, ↓reduceIte, hd, add_zero]
    rw [LinearIsometry.norm_map]
  by_cases h3 : 0 < a ∧ 0 < b
  · set s := a.toNat with hs
    set l := b.toNat with hl
    have ha : a = (s : ℤ) := by omega
    have hb : b = (l : ℤ) := by omega
    have e : discEven F a b = ‖(discSpan s l).orthogonalProjectionOnto (kkL2 F ![2 * a, 2 * b])‖ ^ 2 := by
      have h' : 1 ≤ a ∧ 1 ≤ b := by omega
      simp only [discEven, h', and_self, ↓reduceIte]
      rfl
    rw [e]
    simp only [evenOut, h1, h2, h3, and_self, ↓reduceIte]
    exact norm_sq_eq_cont_add_disc s l _
  · set s := (-a).toNat with hs
    set l := (-b).toNat with hl
    have ha : a = -(s : ℤ) := by omega
    have hb : b = -(l : ℤ) := by omega
    have e : discEven F a b = ‖(discSpan s l).orthogonalProjectionOnto (kkL2 F ![2 * a, 2 * b])‖ ^ 2 := by
      have h' : a ≤ -1 ∧ b ≤ -1 := by omega
      have h'' : ¬ (1 ≤ a ∧ 1 ≤ b) := by omega
      simp only [discEven, h', h'', and_self, ↓reduceIte]
      rfl
    rw [e]
    simp only [evenOut, h1, h2, h3, ↓reduceIte]
    exact norm_sq_eq_cont_add_disc s l _

/-- **The Plancherel identity of every odd `K`-type, for every `F ∈ L²`.** -/
theorem norm_sq_kkL2_odd_L2 (F : Lp ℂ 2 haarR) (a b : ℤ) :
    ‖kkL2 F ![2 * a + 1, 2 * b + 1]‖ ^ 2 = ‖oddOut F (a, b)‖ ^ 2 + discOdd F a b := by
  by_cases h1 : 0 ≤ a ∧ 0 ≤ b
  · have e : discOdd F a b =
        ‖(discSpanO a.toNat b.toNat).orthogonalProjectionOnto (kkL2 F ![2 * a + 1, 2 * b + 1])‖ ^ 2 := by
      simp only [discOdd, h1, and_self, ↓reduceIte]
    rw [e]
    simp only [oddOut, h1, and_self, ↓reduceIte]
    exact norm_sq_eq_cont_add_disc_odd b.toNat a.toNat _
  by_cases h2 : a ≤ -1 ∧ b ≤ -1
  · have e : discOdd F a b = ‖(discSpanO (-1 - a).toNat (-1 - b).toNat).orthogonalProjectionOnto
        (kkL2 F ![2 * a + 1, 2 * b + 1])‖ ^ 2 := by
      simp only [discOdd, h1, h2, and_self, ↓reduceIte]
    rw [e]
    simp only [oddOut, h1, h2, and_self, ↓reduceIte]
    exact norm_sq_eq_cont_add_disc_odd (-1 - b).toNat (-1 - a).toNat _
  · have hd : discOdd F a b = 0 := by
      simp only [discOdd, h1, h2, ↓reduceIte]
    rw [hd, add_zero]
    unfold oddOut
    split_ifs with c1 c2 <;> first
      | (exfalso; omega)
      | exact congrArg (· ^ 2) (LinearIsometry.norm_map _ _).symm

/-- **The Plancherel identity for every `F ∈ L²(SL(2,ℝ))`, block by block**: the norm is `(2π)²` times the sum of the squared
norms of the block outputs of the even and odd `K`-types plus the squared norms of their discrete parts. -/
theorem plancherel_L2_blocks (F : Lp ℂ 2 haarR) :
    ‖F‖ ^ 2 =
      (2 * π) ^ 2 * (∑' p : ℤ × ℤ, ‖evenOut F p‖ ^ 2 + ∑' p : ℤ × ℤ, discEven F p.1 p.2) +
      (2 * π) ^ 2 * (∑' p : ℤ × ℤ, ‖oddOut F p‖ ^ 2 + ∑' p : ℤ × ℤ, discOdd F p.1 p.2) := by
  have hS := summable_norm_sq_kkL2 F
  have hSe : Summable fun p : ℤ × ℤ => ‖kkL2 F (evenIdx p)‖ ^ 2 := hS.comp_injective evenIdx_injective
  have hSo : Summable fun p : ℤ × ℤ => ‖kkL2 F (oddIdx p)‖ ^ 2 := hS.comp_injective oddIdx_injective
  have he : ∀ p : ℤ × ℤ, ‖kkL2 F (evenIdx p)‖ ^ 2 = ‖evenOut F p‖ ^ 2 + discEven F p.1 p.2 :=
    fun p => norm_sq_kkL2_even_L2 F p.1 p.2
  have ho : ∀ p : ℤ × ℤ, ‖kkL2 F (oddIdx p)‖ ^ 2 = ‖oddOut F p‖ ^ 2 + discOdd F p.1 p.2 :=
    fun p => norm_sq_kkL2_odd_L2 F p.1 p.2
  have hSe1 : Summable fun p : ℤ × ℤ => ‖evenOut F p‖ ^ 2 :=
    hSe.of_nonneg_of_le (fun p => by positivity)
      (fun p => by rw [he]; linarith [discEven_nonneg F p.1 p.2])
  have hSe2 : Summable fun p : ℤ × ℤ => discEven F p.1 p.2 :=
    hSe.of_nonneg_of_le (fun p => discEven_nonneg F _ _)
      (fun p => by rw [he]; linarith [sq_nonneg ‖evenOut F p‖])
  have hSo1 : Summable fun p : ℤ × ℤ => ‖oddOut F p‖ ^ 2 :=
    hSo.of_nonneg_of_le (fun p => by positivity)
      (fun p => by rw [ho]; linarith [discOdd_nonneg F p.1 p.2])
  have hSo2 : Summable fun p : ℤ × ℤ => discOdd F p.1 p.2 :=
    hSo.of_nonneg_of_le (fun p => discOdd_nonneg F _ _)
      (fun p => by rw [ho]; linarith [sq_nonneg ‖oddOut F p‖])
  rw [norm_sq_eq_tsum_kkL2 F, tsum_kkL2_parity, tsum_congr he, tsum_congr ho, hSe1.tsum_add hSe2,
    hSo1.tsum_add hSo2, mul_add]

/-- **On the smooth class the even block outputs are the principal-series expressions** (in modulus, almost everywhere). -/
theorem norm_sq_evenOut_ae {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR) (a b : ℤ) :
    ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))), ‖(evenOut (hf.toLp f) (a, b) : ℝ → ℂ) ρ‖ ^ 2 =
      contEvenFun f a b ρ := by
  by_cases h1 : 0 ≤ a ∧ b ≤ 0
  · set r := a.toNat
    set l := (-b).toNat
    have ha : a = (r : ℤ) := by omega
    have hb : b = -(l : ℤ) := by omega
    have key := norm_sq_blockL2_kkL2_of_contDiff hF hfF hc hf r l
    rw [← ha, ← hb] at key
    simp only [evenOut, h1, and_self, ↓reduceIte]
    exact key
  by_cases h2 : a ≤ 0 ∧ 0 ≤ b
  · set r := (-a).toNat
    set l := b.toNat
    have ha : a = -(r : ℤ) := by omega
    have hb : b = (l : ℤ) := by omega
    have key := norm_sq_blockL2_kkL2_refl_of_contDiff hF hfF hc hf r l
    rw [← ha, ← hb] at key
    simp only [evenOut, h1, h2, and_self, ↓reduceIte]
    exact key
  by_cases h3 : 0 < a ∧ 0 < b
  · set s := a.toNat
    set l := b.toNat
    have ha : a = (s : ℤ) := by omega
    have hb : b = (l : ℤ) := by omega
    have key := norm_sq_blockL2N_kkL2_of_smooth hF hfF hc hf s l
    rw [← ha, ← hb] at key
    simp only [evenOut, h1, h2, h3, and_self, ↓reduceIte]
    exact key
  · set s := (-a).toNat
    set l := (-b).toNat
    have ha : a = -(s : ℤ) := by omega
    have hb : b = -(l : ℤ) := by omega
    have key := norm_sq_blockL2N_kkL2_neg_of_contDiff hF hfF hc hf s l
    rw [← ha, ← hb] at key
    simp only [evenOut, h1, h2, h3, ↓reduceIte]
    exact key

lemma ae_norm_sq_block_of_kk (B : L2Ioi →L[ℂ] L2Ioi) (K S : L2Ioi) (hkk : K = ((Real.pi : ℂ))⁻¹ • S)
    (T : ℝ → ℂ) (hT : (B S : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] T) (f : SL2R → ℂ) (a b m n : ℤ)
    (g : ℝ → ℂ)
    (hpair : ∀ ρ : ℝ, 0 < ρ → ‖piCoeffO (2 * ρ) f a b‖ = (2 * π) ^ 2 * ‖pairO 1 (2 * ρ) m n g‖)
    (hnorm : ∀ ρ : ℝ, 0 < ρ → ‖T ρ‖ ^ 2 = rhoCothR ρ * ‖pairO 1 (2 * ρ) m n g‖ ^ 2) :
    ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))), ‖(B K : ℝ → ℂ) ρ‖ ^ 2 = contOddFun f a b ρ := by
  rw [hkk, map_smul]
  filter_upwards [Lp.coeFn_smul ((Real.pi : ℂ))⁻¹ (B S), hT, ae_restrict_mem measurableSet_Ioi] with ρ h1 h2 hρ
  have hρ0 : (0 : ℝ) < ρ := hρ
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_pow, hnorm ρ hρ0, contOddFun_eq f a b m n g hpair hρ0, inv_pow]

/-- **On the smooth class the odd block outputs are the principal-series expressions** (in modulus, almost everywhere). -/
theorem norm_sq_oddOut_ae {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR) (a b : ℤ) :
    ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))), ‖(oddOut (hf.toLp f) (a, b) : ℝ → ℂ) ρ‖ ^ 2 =
      contOddFun f a b ρ := by
  obtain ⟨g, hg, hgc, hkk, hpi⟩ := kType_core hF hfF hc hf a b
  set S := (memLp_srcFun_of_continuous hg.continuous hgc).toLp (srcFun g) with hS
  by_cases h1 : 0 ≤ a ∧ 0 ≤ b
  · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le h1.1
    obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le h1.2
    simp only [oddOut, h1, and_self, ↓reduceIte, Int.toNat_natCast]
    exact ae_norm_sq_block_of_kk (oppCLM s l) _ S hkk (transOppO s l g) (oppBlock_srcFun s l hg hgc) f
      (l : ℤ) (s : ℤ) (l : ℤ) (s : ℤ) g (fun ρ _ => by rw [hpi, norm_pairO_neg_opp_smooth s l hg hgc])
      (fun ρ hρ => sq_norm_transO _ _ _ _ _ hρ (norm_sq_oppConstO s l ρ)
        (by have := Wn_pos s ρ; have := Wn_pos l ρ; positivity))
  by_cases h2 : a ≤ -1 ∧ b ≤ -1
  · obtain ⟨l, rfl⟩ : ∃ l : ℕ, a = -1 - (l : ℤ) := ⟨(-1 - a).toNat, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s : ℕ, b = -1 - (s : ℤ) := ⟨(-1 - b).toNat, by omega⟩
    have e1 : (-1 - (-1 - (l : ℤ))).toNat = l := by omega
    have e2 : (-1 - (-1 - (s : ℤ))).toNat = s := by omega
    simp only [oddOut, h1, h2, and_self, ↓reduceIte, e1, e2]
    exact ae_norm_sq_block_of_kk (oppCLM s l) _ S hkk (transOppO s l g) (oppBlock_srcFun s l hg hgc) f
      (-1 - (l : ℤ)) (-1 - (s : ℤ)) (l : ℤ) (s : ℤ) g
      (fun ρ _ => by
        rw [hpi, pairO_reflect (-(2 * ρ)) (l : ℤ) (s : ℤ) g, norm_pairO_neg_opp_smooth s l hg hgc])
      (fun ρ hρ => sq_norm_transO _ _ _ _ _ hρ (norm_sq_oppConstO s l ρ)
        (by have := Wn_pos s ρ; have := Wn_pos l ρ; positivity))
  by_cases h3 : a ≤ -1
  · have hb : 0 ≤ b := by omega
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = -1 - (k : ℤ) := ⟨(-1 - a).toNat, by omega⟩
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    have e1 : (-1 - (-1 - (k : ℤ))).toNat = k := by omega
    have hj : ¬ ((j : ℤ) ≤ -1) := by omega
    have hk : (-1 - (k : ℤ) ≤ -1) := by omega
    simp only [oddOut, h1, hk, hj, and_false, ↓reduceIte, Int.toNat_natCast, e1]
    exact ae_norm_sq_block_of_kk (sameBlockIso j k).toContinuousLinearMap _ S hkk (transSameO j k g)
      (sameBlockIso_srcFun j k hg hgc) f (-1 - (k : ℤ)) (j : ℤ) (-1 - (k : ℤ)) (j : ℤ) g
      (fun ρ _ => by rw [hpi, norm_pairO_neg_same_smooth j k hg hgc])
      (fun ρ hρ => sq_norm_transO _ _ _ _ _ hρ (norm_sq_sameConstO j k ρ)
        (by have := Wn_pos j ρ; have := Wn_pos k ρ; positivity))
  · have ha : 0 ≤ a := by omega
    have hb : b ≤ -1 := by omega
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = -1 - (k : ℤ) := ⟨(-1 - b).toNat, by omega⟩
    have e1 : (-1 - (-1 - (k : ℤ))).toNat = k := by omega
    have hj : ¬ ((j : ℤ) ≤ -1) := by omega
    have hk : ¬ (0 ≤ (j : ℤ) ∧ 0 ≤ -1 - (k : ℤ)) := by omega
    simp only [oddOut, hk, hj, false_and, ↓reduceIte, Int.toNat_natCast, e1]
    exact ae_norm_sq_block_of_kk (sameBlockIso j k).toContinuousLinearMap _ S hkk (transSameO j k g)
      (sameBlockIso_srcFun j k hg hgc) f (j : ℤ) (-1 - (k : ℤ)) (-1 - (k : ℤ)) (j : ℤ) g
      (fun ρ _ => by rw [hpi, norm_pairO_swap (-(2 * ρ)) (j : ℤ) (-1 - (k : ℤ)) g, neg_neg])
      (fun ρ hρ => sq_norm_transO _ _ _ _ _ hρ (norm_sq_sameConstO j k ρ)
        (by have := Wn_pos j ρ; have := Wn_pos k ρ; positivity))

/-! ### The discrete parts, for every `F ∈ L²` -/

/-- The discrete part of the even component `(-2s, -2l)` of `F` has the norm of that of the component `(2s, 2l)` of `star F`. -/
theorem norm_projection_discSpan_kkL2_neg_L2 (F : Lp ℂ 2 haarR) (s l : ℕ) :
    ‖(discSpan s l).orthogonalProjectionOnto (kkL2 F ![2 * -(s : ℤ), 2 * -(l : ℤ)])‖ =
      ‖(discSpan s l).orthogonalProjectionOnto (kkL2 (star F) ![(2 * s : ℤ), (2 * l : ℤ)])‖ := by
  have hm : (![(2 * s : ℤ), (2 * l : ℤ)] : Fin 2 → ℤ) = -![2 * -(s : ℤ), 2 * -(l : ℤ)] := by
    ext i; fin_cases i <;> simp
  rw [hm, kkL2_star, norm_projection_discSpan_star]

/-- The same for the odd components. -/
theorem norm_projection_discSpanO_kkL2_neg_L2 (F : Lp ℂ 2 haarR) (s l : ℕ) :
    ‖(discSpanO s l).orthogonalProjectionOnto (kkL2 F ![2 * (-1 - (s : ℤ)) + 1, 2 * (-1 - (l : ℤ)) + 1])‖ =
      ‖(discSpanO s l).orthogonalProjectionOnto (kkL2 (star F) ![2 * (s : ℤ) + 1, 2 * (l : ℤ) + 1])‖ := by
  have hm : (![2 * (s : ℤ) + 1, 2 * (l : ℤ) + 1] : Fin 2 → ℤ) =
      -![2 * (-1 - (s : ℤ)) + 1, 2 * (-1 - (l : ℤ)) + 1] := by
    ext i; fin_cases i <;> simp <;> ring
  rw [hm, kkL2_star, norm_projection_discSpanO_star]

/-- **The even discrete parts, for every `F ∈ L²`:** `(2π)² ∑ discEven` is the sum of the antiholomorphic and holomorphic
even discrete series. -/
theorem tsum_discEven_L2 (F : Lp ℂ 2 haarR) :
    (2 * π) ^ 2 * ∑' p : ℤ × ℤ, discEven F p.1 p.2 =
      ∑' ν : ℕ, ‖(discreteSpaceBar (show 2 ≤ 2 * (ν + 1) by omega)).starProjection F‖ ^ 2 +
        ∑' ν : ℕ, ‖(discreteSpace (show 2 ≤ 2 * (ν + 1) by omega)).starProjection F‖ ^ 2 := by
  have hS : Summable fun p : ℤ × ℤ => ‖kkL2 F (evenIdx p)‖ ^ 2 :=
    (summable_norm_sq_kkL2 F).comp_injective evenIdx_injective
  have hSd : Summable fun p : ℤ × ℤ => discEven F p.1 p.2 :=
    hS.of_nonneg_of_le (fun p => discEven_nonneg F _ _) (fun p => by
      rw [show evenIdx p = ![2 * p.1, 2 * p.2] from rfl, norm_sq_kkL2_even_L2 F p.1 p.2]
      linarith [sq_nonneg ‖evenOut F p‖])
  set dP : ℕ × ℕ → ℝ := fun q =>
    ‖(discSpan q.1 q.2).starProjection (kkL2 F ![(2 * q.1 : ℤ), (2 * q.2 : ℤ)])‖ ^ 2 with hdP
  set dM : ℕ × ℕ → ℝ := fun q =>
    ‖(discSpan q.1 q.2).starProjection (kkL2 (star F) ![(2 * q.1 : ℤ), (2 * q.2 : ℤ)])‖ ^ 2 with hdM
  have hsp : ∀ (s l : ℕ) (v : L2Ioi), ‖(discSpan s l).starProjection v‖ =
      ‖(discSpan s l).orthogonalProjectionOnto v‖ := fun s l v => by
    rw [Submodule.starProjection_apply, Submodule.norm_coe]
  set eP : ℤ × ℤ → ℝ := fun p => if 1 ≤ p.1 ∧ 1 ≤ p.2 then discEven F p.1 p.2 else 0 with heP
  set eM : ℤ × ℤ → ℝ := fun p => if p.1 ≤ -1 ∧ p.2 ≤ -1 then discEven F p.1 p.2 else 0 with heM
  have hsplit : ∀ p : ℤ × ℤ, discEven F p.1 p.2 = eP p + eM p := fun p => by
    by_cases h1 : 1 ≤ p.1 ∧ 1 ≤ p.2
    · have h2 : ¬ (p.1 ≤ -1 ∧ p.2 ≤ -1) := by omega
      simp only [heP, heM, h1, h2, and_self, ↓reduceIte, add_zero]
    · by_cases h2 : p.1 ≤ -1 ∧ p.2 ≤ -1
      · simp only [heP, heM, h1, h2, and_self, ↓reduceIte, zero_add]
      · simp only [heP, heM, h1, h2, ↓reduceIte, add_zero, discEven]
  set ιP : ℕ × ℕ → ℤ × ℤ := fun q => ((q.1 : ℤ), (q.2 : ℤ)) with hιP
  set ιM : ℕ × ℕ → ℤ × ℤ := fun q => (-(q.1 : ℤ), -(q.2 : ℤ)) with hιM
  have hιP_inj : Function.Injective ιP := fun q q' h => by
    simp only [hιP, Prod.mk.injEq, Nat.cast_inj] at h; exact Prod.ext h.1 h.2
  have hιM_inj : Function.Injective ιM := fun q q' h => by
    simp only [hιM, Prod.mk.injEq, neg_inj, Nat.cast_inj] at h; exact Prod.ext h.1 h.2
  have hPq : ∀ q, eP (ιP q) = dP q := fun q => by
    simp only [heP, hιP, hdP]
    by_cases h : 1 ≤ (q.1 : ℤ) ∧ 1 ≤ (q.2 : ℤ)
    · simp only [h, and_self, ↓reduceIte]
      simp only [discEven, h, and_self, ↓reduceIte, Int.toNat_natCast]
      rw [hsp]
    · simp only [h, ↓reduceIte]; rw [hsp, norm_projection_discSpan_of_zero (by omega), zero_pow two_ne_zero]
  have hMq : ∀ q, eM (ιM q) = dM q := fun q => by
    simp only [heM, hιM, hdM]
    by_cases h : -(q.1 : ℤ) ≤ -1 ∧ -(q.2 : ℤ) ≤ -1
    · simp only [h, and_self, ↓reduceIte]
      have h' : ¬ (1 ≤ -(q.1 : ℤ) ∧ 1 ≤ -(q.2 : ℤ)) := by omega
      simp only [discEven, h, h', and_self, ↓reduceIte]
      have hn := norm_projection_discSpan_kkL2_neg_L2 F q.1 q.2
      rw [hsp, ← hn, norm_projection_discSpan_congr (s' := q.1) (l' := q.2) (by simp) (by simp)]
    · simp only [h, ↓reduceIte]; rw [hsp, norm_projection_discSpan_of_zero (by omega), zero_pow two_ne_zero]
  have hsuppP : Function.support eP ⊆ Set.range ιP := fun p hp => by
    simp only [Function.mem_support, heP] at hp
    split_ifs at hp with h
    · exact ⟨(p.1.toNat, p.2.toNat), Prod.ext (by simp [hιP]; omega) (by simp [hιP]; omega)⟩
    · exact absurd rfl hp
  have hsuppM : Function.support eM ⊆ Set.range ιM := fun p hp => by
    simp only [Function.mem_support, heM] at hp
    split_ifs at hp with h
    · exact ⟨((-p.1).toNat, (-p.2).toNat), Prod.ext (by simp [hιM]; omega) (by simp [hιM]; omega)⟩
    · exact absurd rfl hp
  have hSP : Summable eP := hSd.of_nonneg_of_le
    (fun p => by simp only [heP]; split_ifs <;> simp [discEven_nonneg])
    (fun p => by rw [hsplit p]; have : 0 ≤ eM p := by simp only [heM]; split_ifs <;> simp [discEven_nonneg]
                 linarith)
  have hSM : Summable eM := hSd.of_nonneg_of_le
    (fun p => by simp only [heM]; split_ifs <;> simp [discEven_nonneg])
    (fun p => by rw [hsplit p]; have : 0 ≤ eP p := by simp only [heP]; split_ifs <;> simp [discEven_nonneg]
                 linarith)
  have hdisc : ∑' p : ℤ × ℤ, discEven F p.1 p.2 = ∑' q, dP q + ∑' q, dM q := by
    rw [tsum_congr hsplit, hSP.tsum_add hSM, ← hιP_inj.tsum_eq hsuppP, ← hιM_inj.tsum_eq hsuppM,
      tsum_congr hPq, tsum_congr hMq]
  rw [hdisc, mul_add, tsum_norm_sq_discreteBar_even F, tsum_norm_sq_discrete_even F]

/-- **The odd discrete parts, for every `F ∈ L²`.** -/
theorem tsum_discOdd_L2 (F : Lp ℂ 2 haarR) :
    (2 * π) ^ 2 * ∑' p : ℤ × ℤ, discOdd F p.1 p.2 =
      ∑' ν : ℕ, ‖(discreteSpaceBar (show 2 ≤ 2 * (ν + 1) + 1 by omega)).starProjection F‖ ^ 2 +
        ∑' ν : ℕ, ‖(discreteSpace (show 2 ≤ 2 * (ν + 1) + 1 by omega)).starProjection F‖ ^ 2 := by
  have hS : Summable fun p : ℤ × ℤ => ‖kkL2 F (oddIdx p)‖ ^ 2 :=
    (summable_norm_sq_kkL2 F).comp_injective oddIdx_injective
  have hSd : Summable fun p : ℤ × ℤ => discOdd F p.1 p.2 :=
    hS.of_nonneg_of_le (fun p => discOdd_nonneg F _ _) (fun p => by
      rw [show oddIdx p = ![2 * p.1 + 1, 2 * p.2 + 1] from rfl, norm_sq_kkL2_odd_L2 F p.1 p.2]
      linarith [sq_nonneg ‖oddOut F p‖])
  set dP : ℕ × ℕ → ℝ := fun q =>
    ‖(discSpanO q.1 q.2).starProjection (kkL2 F ![2 * (q.1 : ℤ) + 1, 2 * (q.2 : ℤ) + 1])‖ ^ 2 with hdP
  set dM : ℕ × ℕ → ℝ := fun q =>
    ‖(discSpanO q.1 q.2).starProjection (kkL2 (star F) ![2 * (q.1 : ℤ) + 1, 2 * (q.2 : ℤ) + 1])‖ ^ 2
    with hdM
  have hsp : ∀ (s l : ℕ) (v : L2Ioi), ‖(discSpanO s l).starProjection v‖ =
      ‖(discSpanO s l).orthogonalProjectionOnto v‖ := fun s l v => by
    rw [Submodule.starProjection_apply, Submodule.norm_coe]
  set eP : ℤ × ℤ → ℝ := fun p => if 0 ≤ p.1 ∧ 0 ≤ p.2 then discOdd F p.1 p.2 else 0 with heP
  set eM : ℤ × ℤ → ℝ := fun p => if p.1 ≤ -1 ∧ p.2 ≤ -1 then discOdd F p.1 p.2 else 0 with heM
  have hsplit : ∀ p : ℤ × ℤ, discOdd F p.1 p.2 = eP p + eM p := fun p => by
    by_cases h1 : 0 ≤ p.1 ∧ 0 ≤ p.2
    · have h2 : ¬ (p.1 ≤ -1 ∧ p.2 ≤ -1) := by omega
      simp only [heP, heM, h1, h2, and_self, ↓reduceIte, add_zero]
    · by_cases h2 : p.1 ≤ -1 ∧ p.2 ≤ -1
      · simp only [heP, heM, h1, h2, and_self, ↓reduceIte, zero_add]
      · simp only [heP, heM, h1, h2, ↓reduceIte, add_zero, discOdd]
  set ιP : ℕ × ℕ → ℤ × ℤ := fun q => ((q.1 : ℤ), (q.2 : ℤ)) with hιP
  set ιM : ℕ × ℕ → ℤ × ℤ := fun q => (-1 - (q.1 : ℤ), -1 - (q.2 : ℤ)) with hιM
  have hιP_inj : Function.Injective ιP := fun q q' h => by
    simp only [hιP, Prod.mk.injEq, Nat.cast_inj] at h; exact Prod.ext h.1 h.2
  have hιM_inj : Function.Injective ιM := fun q q' h => by
    simp only [hιM, Prod.mk.injEq, sub_right_inj, Nat.cast_inj] at h; exact Prod.ext h.1 h.2
  have hPq : ∀ q, eP (ιP q) = dP q := fun q => by
    simp only [heP, hιP, hdP]
    have h : 0 ≤ (q.1 : ℤ) ∧ 0 ≤ (q.2 : ℤ) := ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩
    simp only [h, and_self, ↓reduceIte, discOdd, Int.toNat_natCast]
    rw [hsp]
  have hMq : ∀ q, eM (ιM q) = dM q := fun q => by
    simp only [heM, hιM, hdM]
    have h : -1 - (q.1 : ℤ) ≤ -1 ∧ -1 - (q.2 : ℤ) ≤ -1 := by omega
    have h' : ¬ (0 ≤ -1 - (q.1 : ℤ) ∧ 0 ≤ -1 - (q.2 : ℤ)) := by omega
    simp only [h, h', and_self, ↓reduceIte, discOdd]
    have hn := norm_projection_discSpanO_kkL2_neg_L2 F q.1 q.2
    have e1 : (-1 - (-1 - (q.1 : ℤ))).toNat = q.1 := by omega
    have e2 : (-1 - (-1 - (q.2 : ℤ))).toNat = q.2 := by omega
    rw [hsp, norm_proj_discSpanO_congr e1 e2, ← hn]
  have hsuppP : Function.support eP ⊆ Set.range ιP := fun p hp => by
    simp only [Function.mem_support, heP] at hp
    split_ifs at hp with h
    · exact ⟨(p.1.toNat, p.2.toNat), Prod.ext (by simp [hιP]; omega) (by simp [hιP]; omega)⟩
    · exact absurd rfl hp
  have hsuppM : Function.support eM ⊆ Set.range ιM := fun p hp => by
    simp only [Function.mem_support, heM] at hp
    split_ifs at hp with h
    · exact ⟨((-1 - p.1).toNat, (-1 - p.2).toNat), Prod.ext (by simp [hιM]; omega) (by simp [hιM]; omega)⟩
    · exact absurd rfl hp
  have hSP : Summable eP := hSd.of_nonneg_of_le
    (fun p => by simp only [heP]; split_ifs <;> simp [discOdd_nonneg])
    (fun p => by rw [hsplit p]; have : 0 ≤ eM p := by simp only [heM]; split_ifs <;> simp [discOdd_nonneg]
                 linarith)
  have hSM : Summable eM := hSd.of_nonneg_of_le
    (fun p => by simp only [heM]; split_ifs <;> simp [discOdd_nonneg])
    (fun p => by rw [hsplit p]; have : 0 ≤ eP p := by simp only [heP]; split_ifs <;> simp [discOdd_nonneg]
                 linarith)
  have hdisc : ∑' p : ℤ × ℤ, discOdd F p.1 p.2 = ∑' q, dP q + ∑' q, dM q := by
    rw [tsum_congr hsplit, hSP.tsum_add hSM, ← hιP_inj.tsum_eq hsuppP, ← hιM_inj.tsum_eq hsuppM,
      tsum_congr hPq, tsum_congr hMq]
  rw [hdisc, mul_add, tsum_norm_sq_discreteBar_odd F, tsum_norm_sq_discrete_odd F]

/-- **The Plancherel formula for every `F ∈ L²(SL(2,ℝ))`.** -/
theorem plancherel_L2 (F : Lp ℂ 2 haarR) :
    ‖F‖ ^ 2 =
      (2 * π) ^ 2 * ∑' p : ℤ × ℤ, ‖evenOut F p‖ ^ 2 + (2 * π) ^ 2 * ∑' p : ℤ × ℤ, ‖oddOut F p‖ ^ 2 +
      ((∑' ν : ℕ, ‖(discreteSpaceBar (show 2 ≤ 2 * (ν + 1) by omega)).starProjection F‖ ^ 2 +
          ∑' ν : ℕ, ‖(discreteSpace (show 2 ≤ 2 * (ν + 1) by omega)).starProjection F‖ ^ 2) +
        (∑' ν : ℕ, ‖(discreteSpaceBar (show 2 ≤ 2 * (ν + 1) + 1 by omega)).starProjection F‖ ^ 2 +
          ∑' ν : ℕ, ‖(discreteSpace (show 2 ≤ 2 * (ν + 1) + 1 by omega)).starProjection F‖ ^ 2)) := by
  rw [plancherel_L2_blocks F, mul_add, mul_add, ← tsum_discEven_L2 F, ← tsum_discOdd_L2 F]
  ring

/-- The even block outputs are continuous in `F`. -/
theorem continuous_evenOut (p : ℤ × ℤ) : Continuous fun F : Lp ℂ 2 haarR => evenOut F p := by
  by_cases h1 : 0 ≤ p.1 ∧ p.2 ≤ 0
  · simp only [evenOut, h1, and_self, ↓reduceIte]
    exact (Lightlike.Lorentz.SL2RPlancherel.blockL2 _ _).continuous.comp (continuous_kkL2_apply _)
  by_cases h2 : p.1 ≤ 0 ∧ 0 ≤ p.2
  · simp only [evenOut, h1, h2, ↓reduceIte]
    exact (Lightlike.Lorentz.SL2RPlancherel.blockL2 _ _).continuous.comp (continuous_kkL2_apply _)
  by_cases h3 : 0 < p.1 ∧ 0 < p.2
  · simp only [evenOut, h1, h2, h3, ↓reduceIte]
    exact (blockL2N _ _).continuous.comp
      ((contPartN _ _).orthogonalProjectionOnto.continuous.comp (continuous_kkL2_apply _))
  · simp only [evenOut, h1, h2, h3, ↓reduceIte]
    exact (blockL2N _ _).continuous.comp
      ((contPartN _ _).orthogonalProjectionOnto.continuous.comp (continuous_kkL2_apply _))

/-- The odd block outputs are continuous in `F`. -/
theorem continuous_oddOut (p : ℤ × ℤ) : Continuous fun F : Lp ℂ 2 haarR => oddOut F p := by
  unfold oddOut
  split_ifs
  · exact (oppCLM _ _).continuous.comp (continuous_kkL2_apply _)
  · exact (oppCLM _ _).continuous.comp (continuous_kkL2_apply _)
  · exact (sameBlockIso _ _).continuous.comp (continuous_kkL2_apply _)
  · exact (sameBlockIso _ _).continuous.comp (continuous_kkL2_apply _)

end Lightlike.Lorentz.SL2ROddPlancherel
