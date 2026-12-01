import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddPairBlocks
import Lightlike.Lorentz.SL2ROddPlancherel.OddOppSurj
import Lightlike.Lorentz.SL2ROddPlancherel.OddSameBlock

/-!
# The principal-series transform of the odd blocks, with explicit constants

For the odd principal series the pairing of the profile of a block with its matrix coefficient is an explicit constant times
half the radial transform of the generator (`pairO_oppProf_explicit`, `pairO_sameProf_explicit`).  The constant of squared
modulus `W_s W_l` (opposite sign) resp. `ρ² W_j W_k` (same sign) at `ν = 2ρ` fixes the transform
`transO c W m n χ (ρ) = √(ρ coth(πρ) W(ρ)) / c(2ρ) · ⟪χ, Φ^{2ρ}_{m,n}⟫`, which on the profiles of the generators is the block
transform `blockTgt W G` (`transO_eq_blockTgt`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz.SL2RPlancherel

/-- The pairing constant of the odd opposite-sign block `(1/2 + s, -(1/2 + l))`. -/
def oppConstO (s l : ℕ) (ν : ℝ) : ℂ :=
  (∏ i ∈ Finset.range s, (-(starRingEnd ℂ) (weightExp 1 ν + (((i : ℤ) + 1 : ℤ) : ℂ) + 1))) *
    ∏ i ∈ Finset.range l, (-(weightExp 1 ν + (((i : ℤ) + 1 : ℤ) : ℂ) + 1))

/-- The pairing constant of the odd same-sign block `(1/2 + j, 1/2 + k)`. -/
def sameConstO (j k : ℕ) (ν : ℝ) : ℂ :=
  (∏ i ∈ Finset.range j, (-(starRingEnd ℂ) (weightExp 1 ν + (((i : ℤ) + 1 : ℤ) : ℂ) + 1))) *
    ∏ i ∈ Finset.range (k + 1), (weightExp 1 ν + ((i : ℤ) : ℂ) + 1)

lemma norm_sq_oppConstO (s l : ℕ) (ρ : ℝ) :
    ‖oppConstO s l (2 * ρ)‖ ^ 2 = Wn s ρ * Wn l ρ := by
  unfold oppConstO
  rw [norm_mul, mul_pow, norm_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow]
  congr 1
  · unfold Wn
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_neg, Complex.norm_conj, normSq_weightExp_add]
    push_cast; rw [show 2 * ρ / 2 = ρ by ring]; ring
  · unfold Wn
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_neg, normSq_weightExp_add]
    push_cast; rw [show 2 * ρ / 2 = ρ by ring]; ring

lemma norm_sq_sameConstO (j k : ℕ) (ρ : ℝ) :
    ‖sameConstO j k (2 * ρ)‖ ^ 2 = ρ ^ 2 * Wn j ρ * Wn k ρ := by
  unfold sameConstO
  rw [norm_mul, mul_pow, norm_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow]
  have h1 : ∏ i ∈ Finset.range j, ‖-(starRingEnd ℂ) (weightExp 1 (2 * ρ) + (((i : ℤ) + 1 : ℤ) : ℂ) + 1)‖ ^ 2 =
      Wn j ρ := by
    unfold Wn
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_neg, Complex.norm_conj, normSq_weightExp_add]
    push_cast; rw [show 2 * ρ / 2 = ρ by ring]; ring
  have h2 : ∏ i ∈ Finset.range (k + 1), ‖weightExp 1 (2 * ρ) + ((i : ℤ) : ℂ) + 1‖ ^ 2 =
      ρ ^ 2 * Wn k ρ := by
    rw [Finset.prod_range_succ']
    have hq : ∀ i ∈ Finset.range k, ‖weightExp 1 (2 * ρ) + (((i + 1 : ℕ) : ℤ) : ℂ) + 1‖ ^ 2 =
        (((i : ℝ) + 1) ^ 2 + ρ ^ 2) := by
      intro i _
      rw [normSq_weightExp_add]
      push_cast; rw [show 2 * ρ / 2 = ρ by ring]; ring
    rw [Finset.prod_congr rfl hq, normSq_weightExp_add]
    unfold Wn
    push_cast
    rw [show 2 * ρ / 2 = ρ by ring]
    ring
  rw [h1, h2]; ring

/-! ### The pairings with explicit constants -/

lemma pairO_oppLow_explicit {G : ℝ → ℂ} (hG : IsGen G) (ν : ℝ) (l : ℕ) :
    pairO 1 ν (l : ℤ) 0 (oppLow G l) =
      (∏ i ∈ Finset.range l, (-(weightExp 1 ν + (((i : ℤ) + 1 : ℤ) : ℂ) + 1))) * pairO 1 ν 0 0 (prof0 G) := by
  induction l with
  | zero => simp [oppLow]
  | succ l ih =>
    have hs := pairO1_ladDown_m ν (l : ℤ) 0 (a := 1 / 2) (b := -(1 / 2 : ℝ) - l) (by simp)
      (by simp; ring) (closed_oppLow hG l) (by simpa [oppLow] using closed_oppLow hG (l + 1))
    simp only [oppLow]
    push_cast at hs ih ⊢
    rw [hs, ih, Finset.prod_range_succ]
    ring

lemma pairO_oppProf_explicit_aux {G : ℝ → ℂ} (hG : IsGen G) (ν : ℝ) (l s : ℕ) :
    pairO 1 ν (l : ℤ) (s : ℤ) (oppProf G s l) =
      (∏ i ∈ Finset.range s, (-(starRingEnd ℂ) (weightExp 1 ν + (((i : ℤ) + 1 : ℤ) : ℂ) + 1))) *
        pairO 1 ν (l : ℤ) 0 (oppLow G l) := by
  induction s with
  | zero => simp [oppProf]
  | succ s ih =>
    have hs := pairO1_ladUp_n ν (l : ℤ) (s : ℤ) (a := 1 / 2 + s) (b := -(1 / 2 : ℝ) - l)
      (by push_cast; ring) (by push_cast; ring) (closed_oppProf hG s l)
      (by simpa [oppProf] using closed_oppProf hG (s + 1) l)
    simp only [oppProf]
    push_cast at hs ih ⊢
    rw [hs, ih, Finset.prod_range_succ]
    ring

/-- **The pairing of the profile of an odd opposite-sign block with its coefficient, with the explicit constant.** -/
theorem pairO_oppProf_explicit {G : ℝ → ℂ} (hG : IsGen G) (s l : ℕ) (ν : ℝ) :
    pairO 1 ν (l : ℤ) (s : ℤ) (oppProf G s l) =
      oppConstO s l ν * ((1 / 2 : ℂ) * oddHat (abelTransform G) (ν / 2)) := by
  rw [pairO_oppProf_explicit_aux hG ν l s, pairO_oppLow_explicit hG ν l, pairO_base hG ν, oppConstO]
  ring

lemma pairO_sameLow_explicit {G : ℝ → ℂ} (hG : IsGen G) (ν : ℝ) (k : ℕ) :
    pairO 1 ν (-1 - (k : ℤ)) 0 (sameLow G k) =
      (∏ i ∈ Finset.range (k + 1), (weightExp 1 ν + ((i : ℤ) : ℂ) + 1)) * pairO 1 ν 0 0 (prof0 G) := by
  induction k with
  | zero =>
    have hs := pairO1_ladUp_m ν 0 0 (a := 1 / 2) (b := -(1 / 2 : ℝ)) (by simp) (by simp)
      (closed_prof0 hG) (by simpa [sameLow] using closed_sameLow hG 0)
    simp only [sameLow]
    simpa [Finset.prod_range_one] using hs
  | succ k ih =>
    have hs := pairO1_ladUp_m ν (-1 - (k : ℤ)) 0 (a := 1 / 2) (b := 1 / 2 + k) (by simp)
      (by push_cast; ring) (by simpa [sameLow] using closed_sameLow hG k)
      (by simpa [sameLow] using closed_sameLow hG (k + 1))
    simp only [sameLow]
    have e : (-1 - (k : ℤ)) - 1 = -1 - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [← e, hs, ih, Finset.prod_range_succ _ (k + 1)]
    push_cast
    ring

lemma pairO_sameProf_explicit_aux {G : ℝ → ℂ} (hG : IsGen G) (ν : ℝ) (k j : ℕ) :
    pairO 1 ν (-1 - (k : ℤ)) (j : ℤ) (sameProf G j k) =
      (∏ i ∈ Finset.range j, (-(starRingEnd ℂ) (weightExp 1 ν + (((i : ℤ) + 1 : ℤ) : ℂ) + 1))) *
        pairO 1 ν (-1 - (k : ℤ)) 0 (sameLow G k) := by
  induction j with
  | zero => simp [sameProf]
  | succ j ih =>
    have hs := pairO1_ladUp_n ν (-1 - (k : ℤ)) (j : ℤ) (a := 1 / 2 + j) (b := 1 / 2 + k)
      (by push_cast; ring) (by push_cast; ring) (closed_sameProf hG j k)
      (by simpa [sameProf] using closed_sameProf hG (j + 1) k)
    simp only [sameProf]
    push_cast at hs ih ⊢
    rw [hs, ih, Finset.prod_range_succ]
    ring

/-- **The pairing of the profile of an odd same-sign block with its coefficient, with the explicit constant.** -/
theorem pairO_sameProf_explicit {G : ℝ → ℂ} (hG : IsGen G) (j k : ℕ) (ν : ℝ) :
    pairO 1 ν (-1 - (k : ℤ)) (j : ℤ) (sameProf G j k) =
      sameConstO j k ν * ((1 / 2 : ℂ) * oddHat (abelTransform G) (ν / 2)) := by
  rw [pairO_sameProf_explicit_aux hG ν k j, pairO_sameLow_explicit hG ν k, pairO_base hG ν, sameConstO]
  ring

/-! ### The transform -/

/-- **The principal-series transform of an odd block**: `√(ρ coth(πρ) W(ρ)) / c(2ρ) · ⟪χ, Φ^{2ρ}_{m,n}⟫`. -/
def transO (c : ℝ → ℂ) (W : ℝ → ℝ) (m n : ℤ) (χ : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ((Real.sqrt (rhoCothR ρ * W ρ) : ℝ) : ℂ) / c (2 * ρ) * pairO 1 (2 * ρ) m n χ

/-- **On the profile of a generator the transform is the block transform.** -/
theorem transO_eq_blockTgt {P : (ℝ → ℂ) → ℝ → ℂ} {c : ℝ → ℂ} {W : ℝ → ℝ} {m n : ℤ} {G : ℝ → ℂ}
    (hP : ∀ ν : ℝ, pairO 1 ν m n (P G) = c ν * ((1 / 2 : ℂ) * oddHat (abelTransform G) (ν / 2)))
    {ρ : ℝ} (hc : c (2 * ρ) ≠ 0) : transO c W m n (P G) ρ = blockTgt W G ρ := by
  rw [transO, hP (2 * ρ), show 2 * ρ / 2 = ρ by ring, blockTgt]
  generalize c (2 * ρ) = C at hc ⊢
  push_cast
  field_simp

/-- The transform only sees `χ` on `(0, ∞)`. -/
lemma transO_congr (c : ℝ → ℂ) (W : ℝ → ℝ) (m n : ℤ) {χ ψ : ℝ → ℂ} (h : ∀ x, 0 < x → χ x = ψ x) (ρ : ℝ) :
    transO c W m n χ ρ = transO c W m n ψ ρ := by
  unfold transO pairO
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [h x hx]

lemma oppConstO_ne_zero (s l : ℕ) {ρ : ℝ} : oppConstO s l (2 * ρ) ≠ 0 := by
  intro h
  have := norm_sq_oppConstO s l ρ
  rw [h, norm_zero, zero_pow two_ne_zero] at this
  exact (mul_pos (Wn_pos s ρ) (Wn_pos l ρ)).ne this

lemma sameConstO_ne_zero (j k : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) : sameConstO j k (2 * ρ) ≠ 0 := by
  intro h
  have := norm_sq_sameConstO j k ρ
  rw [h, norm_zero, zero_pow two_ne_zero] at this
  exact (mul_pos (mul_pos (by positivity : 0 < ρ ^ 2) (Wn_pos j ρ)) (Wn_pos k ρ)).ne this

end Lightlike.Lorentz.SL2ROddPlancherel
