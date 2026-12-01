import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddKType
import Lightlike.Lorentz.SL2RPlancherel.PlancherelEvenTsum
import Lightlike.Lorentz.SL2RPlancherel.OddDiscreteTotal

/-!
# The odd `K`-types of `L²(SL(2,ℝ))`: continuous plus discrete

For a smooth compactly supported `f` on `SL(2,ℝ)`, summing the Plancherel identities of the odd `K`-types
(`norm_sq_kkL2_odd`) gives (`tsum_norm_sq_kkL2_odd`)
`(2π)² ∑_{a,b} ‖kkL2 f (2a+1, 2b+1)‖² = (2π)² ∑_{a,b} contOdd f a b + ∑_ν ‖P_{D̄_{2ν+3}} f‖² + ∑_ν ‖P_{D_{2ν+3}} f‖²`: the discrete
parts of the opposite-sign blocks `a, b ≥ 0` add up to the antiholomorphic odd series (`tsum_norm_sq_discreteBar_odd`) and those of
`a, b ≤ -1`, by conjugation (`norm_projection_discSpanO_kkL2_neg`), to the holomorphic odd series (`tsum_norm_sq_discrete_odd`).
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The odd `K`-types. -/
def oddIdx (p : ℤ × ℤ) : Fin 2 → ℤ := ![2 * p.1 + 1, 2 * p.2 + 1]

lemma oddIdx_injective : Function.Injective oddIdx := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [oddIdx, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (by omega) (by omega)

lemma contOdd_nonneg (f : SL2R → ℂ) (a b : ℤ) : 0 ≤ contOdd f a b := by
  refine setIntegral_nonneg measurableSet_Ioi fun ρ hρ => ?_
  have hρ0 : (0 : ℝ) < ρ := hρ
  have := rhoCothR_nonneg hρ0
  positivity

lemma discOdd_nonneg (F : Lp ℂ 2 haarR) (a b : ℤ) : 0 ≤ discOdd F a b := by
  unfold discOdd
  split_ifs <;> positivity

lemma star_psiVecO (s l : ℕ) (ν : OppIdx s l) : star (psiVecO s l ν) = psiVecO s l ν := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (psiVecO s l ν), MemLp.coeFn_toLp (memLp_psiSrcO s l ν)] with x h1 h2
  rw [h1, Pi.star_apply, show (psiVecO s l ν : ℝ → ℂ) x = psiSrcO s l ν x from h2, psiSrcO, RCLike.star_def,
    map_mul, Complex.conj_ofReal, conj_psiFunO]

lemma star_mem_discSpanO (s l : ℕ) {v : L2Ioi} (hv : v ∈ discSpanO s l) : star v ∈ discSpanO s l := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [star_psiVecO]
    exact Submodule.subset_span (Set.mem_range_self i)
  | zero => rw [star_zero_Lp2]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [star_add_Lp2]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [star_smul_Lp2]; exact Submodule.smul_mem _ _ hx

/-- **The odd discrete part commutes with conjugation.** -/
theorem starProjection_discSpanO_star (s l : ℕ) (H : L2Ioi) :
    (discSpanO s l).starProjection (star H) = star ((discSpanO s l).starProjection H) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (star_mem_discSpanO s l ((discSpanO s l).starProjection_apply_mem H)) fun w hw => ?_
  have hw' : star w ∈ discSpanO s l := star_mem_discSpanO s l hw
  have horth := Submodule.sub_starProjection_mem_orthogonal (K := discSpanO s l) H
  have h0 : inner ℂ (H - (discSpanO s l).starProjection H) (star w) = 0 :=
    Submodule.inner_left_of_mem_orthogonal hw' horth
  have hww : star (star w) = w := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (star w), Lp.coeFn_star w] with x h1 h2
    rw [h1, Pi.star_apply, h2, Pi.star_apply, star_star]
  rw [← star_sub_Lp2, ← hww, inner_star_star, h0, map_zero]

lemma norm_projection_discSpanO_star (s l : ℕ) (H : L2Ioi) :
    ‖(discSpanO s l).orthogonalProjectionOnto (star H)‖ = ‖(discSpanO s l).orthogonalProjectionOnto H‖ := by
  have e : ∀ v : L2Ioi, ‖(discSpanO s l).orthogonalProjectionOnto v‖ =
      ‖(discSpanO s l).starProjection v‖ := fun v => by
    rw [Submodule.starProjection_apply, Submodule.norm_coe]
  rw [e, e, starProjection_discSpanO_star, norm_star_Lp2]

/-- The discrete part of the component `(2(-1-s)+1, 2(-1-l)+1)` of `F` has the norm of the discrete part of the component
`(2s+1, 2l+1)` of `star F`. -/
theorem norm_projection_discSpanO_kkL2_neg {f : SL2R → ℂ} (hfc : Continuous f) (hf : MemLp f 2 haarR) (s l : ℕ) :
    ‖(discSpanO s l).orthogonalProjectionOnto
        (kkL2 (hf.toLp f) ![2 * (-1 - (s : ℤ)) + 1, 2 * (-1 - (l : ℤ)) + 1])‖ =
      ‖(discSpanO s l).orthogonalProjectionOnto
        (kkL2 (star (hf.toLp f)) ![2 * (s : ℤ) + 1, 2 * (l : ℤ) + 1])‖ := by
  have hm : (![2 * (s : ℤ) + 1, 2 * (l : ℤ) + 1] : Fin 2 → ℤ) =
      -![2 * (-1 - (s : ℤ)) + 1, 2 * (-1 - (l : ℤ)) + 1] := by
    ext i; fin_cases i <;> simp <;> ring
  rw [hm, kkL2_star_toLp hfc hf, norm_projection_discSpanO_star]

/-- **The odd `K`-types: continuous plus discrete.** -/
theorem tsum_norm_sq_kkL2_odd {f : SL2R → ℂ} {F : (Fin 2 → Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hfF : ∀ g : SL2R, f g = F fun i j => g i j) (hc : HasCompactSupport f) (hf : MemLp f 2 haarR) :
    (2 * π) ^ 2 * ∑' p : ℤ × ℤ, ‖kkL2 (hf.toLp f) (oddIdx p)‖ ^ 2 =
      (2 * π) ^ 2 * ∑' p : ℤ × ℤ, contOdd f p.1 p.2 +
        (∑' ν : ℕ, ‖(discreteSpaceBar (show 2 ≤ 2 * (ν + 1) + 1 by omega)).starProjection
            (hf.toLp f)‖ ^ 2 +
          ∑' ν : ℕ, ‖(discreteSpace (show 2 ≤ 2 * (ν + 1) + 1 by omega)).starProjection
            (hf.toLp f)‖ ^ 2) := by
  have hfc : Continuous f := continuous_of_entries hF.continuous hfF
  set Fl := hf.toLp f with hFl
  have hS : Summable fun p : ℤ × ℤ => ‖kkL2 Fl (oddIdx p)‖ ^ 2 :=
    (summable_norm_sq_kkL2 Fl).comp_injective oddIdx_injective
  have he : ∀ p : ℤ × ℤ, ‖kkL2 Fl (oddIdx p)‖ ^ 2 = contOdd f p.1 p.2 + discOdd Fl p.1 p.2 :=
    fun p => norm_sq_kkL2_odd hF hfF hc hf p.1 p.2
  have hSc : Summable fun p : ℤ × ℤ => contOdd f p.1 p.2 :=
    hS.of_nonneg_of_le (fun p => contOdd_nonneg f _ _)
      (fun p => by rw [he]; linarith [discOdd_nonneg Fl p.1 p.2])
  have hSd : Summable fun p : ℤ × ℤ => discOdd Fl p.1 p.2 :=
    hS.of_nonneg_of_le (fun p => discOdd_nonneg Fl _ _)
      (fun p => by rw [he]; linarith [contOdd_nonneg f p.1 p.2])
  set dP : ℕ × ℕ → ℝ := fun q =>
    ‖(discSpanO q.1 q.2).starProjection (kkL2 Fl ![2 * (q.1 : ℤ) + 1, 2 * (q.2 : ℤ) + 1])‖ ^ 2 with hdP
  set dM : ℕ × ℕ → ℝ := fun q =>
    ‖(discSpanO q.1 q.2).starProjection (kkL2 (star Fl) ![2 * (q.1 : ℤ) + 1, 2 * (q.2 : ℤ) + 1])‖ ^ 2
    with hdM
  have hsp : ∀ (s l : ℕ) (v : L2Ioi), ‖(discSpanO s l).starProjection v‖ =
      ‖(discSpanO s l).orthogonalProjectionOnto v‖ := fun s l v => by
    rw [Submodule.starProjection_apply, Submodule.norm_coe]
  set eP : ℤ × ℤ → ℝ := fun p => if 0 ≤ p.1 ∧ 0 ≤ p.2 then discOdd Fl p.1 p.2 else 0 with heP
  set eM : ℤ × ℤ → ℝ := fun p => if p.1 ≤ -1 ∧ p.2 ≤ -1 then discOdd Fl p.1 p.2 else 0 with heM
  have hsplit : ∀ p : ℤ × ℤ, discOdd Fl p.1 p.2 = eP p + eM p := fun p => by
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
    have hn := norm_projection_discSpanO_kkL2_neg hfc hf q.1 q.2
    rw [← hFl] at hn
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
  have hdisc : ∑' p : ℤ × ℤ, discOdd Fl p.1 p.2 = ∑' q, dP q + ∑' q, dM q := by
    rw [tsum_congr hsplit, hSP.tsum_add hSM, ← hιP_inj.tsum_eq hsuppP, ← hιM_inj.tsum_eq hsuppM,
      tsum_congr hPq, tsum_congr hMq]
  rw [tsum_congr he, hSc.tsum_add hSd, mul_add, hdisc, mul_add, tsum_norm_sq_discreteBar_odd Fl,
    tsum_norm_sq_discrete_odd Fl]

end Lightlike.Lorentz.SL2ROddPlancherel
