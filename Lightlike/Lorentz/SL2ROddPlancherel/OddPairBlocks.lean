import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddPairBase
import Lightlike.Lorentz.SL2ROddPlancherel.OddClosed

/-!
# The pairing of every odd block profile with its matrix coefficient

For the odd principal series (`ε = 1`, `ρ = ν/2`) and a generator `G`, the pairing of the block profile with the matrix
coefficient of the block is a constant `c` times the pairing `(1/2) ĥ[G](ρ)` of the base block, with
`|c|² = W_s(ρ) W_l(ρ)` for the opposite-sign block `(1/2 + s, -(1/2 + l))` (`pairO_oppProf`) and
`|c|² = ρ² W_j(ρ) W_k(ρ)` for the same-sign block `(1/2 + j, 1/2 + k)` (`pairO_sameProf`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz.SL2RPlancherel

variable (ν : ℝ)

lemma normSq_weightExp_add (k : ℤ) :
    ‖weightExp 1 ν + (k : ℂ) + 1‖ ^ 2 = (ν / 2) ^ 2 + (k : ℝ) ^ 2 := by
  have : weightExp 1 ν + (k : ℂ) + 1 = ⟨(k : ℝ), ν / 2⟩ := by
    apply Complex.ext <;> simp [weightExp_one]
  rw [this, Complex.sq_norm, Complex.normSq_apply]; ring

lemma normSq_weightExp_sub (m : ℤ) :
    ‖weightExp 1 ν - (m : ℂ) + 1‖ ^ 2 = (ν / 2) ^ 2 + (m : ℝ) ^ 2 := by
  have : weightExp 1 ν - (m : ℂ) + 1 = ⟨-(m : ℝ), ν / 2⟩ := by
    apply Complex.ext
    · simp [weightExp_one]; ring
    · simp [weightExp_one]
  rw [this, Complex.sq_norm, Complex.normSq_apply]; ring

/-! ### The four ladder steps for `ε = 1` -/

lemma pairO1_ladUp_n (m n : ℤ) {a b : ℝ} (ha : a = (n : ℝ) + 1 / 2) (hb : b = -((m : ℝ) + 1 / 2))
    {p p' : ℕ} {F : ℝ → ℂ} (hF : Closed p F) (hF' : Closed p' (ladUp a b F)) :
    pairO 1 ν m (n + 1) (ladUp a b F) =
      -(starRingEnd ℂ) (weightExp 1 ν + ((n + 1 : ℤ) : ℂ) + 1) * pairO 1 ν m n F := by
  subst ha hb
  have := pairO_ladUp_n 1 ν m n hF (by simpa using hF')
  simpa using this

lemma pairO1_ladDown_m (m n : ℤ) {a b : ℝ} (ha : a = (n : ℝ) + 1 / 2) (hb : b = -((m : ℝ) + 1 / 2))
    {p p' : ℕ} {F : ℝ → ℂ} (hF : Closed p F) (hF' : Closed p' (ladDown b a F)) :
    pairO 1 ν (m + 1) n (ladDown b a F) =
      -(weightExp 1 ν + ((m + 1 : ℤ) : ℂ) + 1) * pairO 1 ν m n F := by
  subst ha hb
  have := pairO_ladDown_m 1 ν m n hF (by simpa using hF')
  simpa using this

lemma pairO1_ladUp_m (m n : ℤ) {a b : ℝ} (ha : a = (n : ℝ) + 1 / 2) (hb : b = -((m : ℝ) + 1 / 2))
    {p p' : ℕ} {F : ℝ → ℂ} (hF : Closed p F) (hF' : Closed p' (ladUp b a F)) :
    pairO 1 ν (m - 1) n (ladUp b a F) = (weightExp 1 ν - (m : ℂ) + 1) * pairO 1 ν m n F := by
  subst ha hb
  have := pairO_ladUp_m 1 ν m n hF (by simpa using hF')
  simpa using this

/-! ### The opposite-sign blocks -/

lemma pairO_oppLow {G : ℝ → ℂ} (hG : IsGen G) (l : ℕ) :
    ∃ c : ℂ, ‖c‖ ^ 2 = Wn l (ν / 2) ∧
      pairO 1 ν (l : ℤ) 0 (oppLow G l) = c * pairO 1 ν 0 0 (prof0 G) := by
  induction l with
  | zero => exact ⟨1, by simp [Wn_zero], by simp [oppLow]⟩
  | succ l ih =>
    obtain ⟨c, hc, he⟩ := ih
    have hs := pairO1_ladDown_m ν (l : ℤ) 0 (a := 1 / 2) (b := -(1 / 2 : ℝ) - l) (by simp)
      (by simp; ring) (closed_oppLow hG l) (by simpa [oppLow] using closed_oppLow hG (l + 1))
    refine ⟨-(weightExp 1 ν + (((l : ℤ) + 1 : ℤ) : ℂ) + 1) * c, ?_, ?_⟩
    · rw [norm_mul, mul_pow, norm_neg, normSq_weightExp_add, hc, Wn_succ]
      push_cast; ring
    · simp only [oppLow]
      push_cast at hs ⊢
      rw [hs, he]; ring

lemma pairO_oppProf_aux {G : ℝ → ℂ} (hG : IsGen G) (l s : ℕ) :
    ∃ c : ℂ, ‖c‖ ^ 2 = Wn s (ν / 2) ∧
      pairO 1 ν (l : ℤ) (s : ℤ) (oppProf G s l) = c * pairO 1 ν (l : ℤ) 0 (oppLow G l) := by
  induction s with
  | zero => exact ⟨1, by simp [Wn_zero], by simp [oppProf]⟩
  | succ s ih =>
    obtain ⟨c, hc, he⟩ := ih
    have hs := pairO1_ladUp_n ν (l : ℤ) (s : ℤ) (a := 1 / 2 + s) (b := -(1 / 2 : ℝ) - l)
      (by push_cast; ring) (by push_cast; ring) (closed_oppProf hG s l) (by simpa [oppProf] using closed_oppProf hG (s + 1) l)
    refine ⟨-(starRingEnd ℂ) (weightExp 1 ν + (((s : ℤ) + 1 : ℤ) : ℂ) + 1) * c, ?_, ?_⟩
    · rw [norm_mul, mul_pow, norm_neg, Complex.norm_conj, normSq_weightExp_add, hc, Wn_succ]
      push_cast; ring
    · simp only [oppProf]
      push_cast at hs ⊢
      rw [hs, he]; ring

/-- **The pairing of the profile of the opposite-sign block `(1/2 + s, -(1/2 + l))` with its matrix coefficient.** -/
theorem pairO_oppProf {G : ℝ → ℂ} (hG : IsGen G) (s l : ℕ) :
    ∃ c : ℂ, ‖c‖ ^ 2 = Wn s (ν / 2) * Wn l (ν / 2) ∧
      pairO 1 ν (l : ℤ) (s : ℤ) (oppProf G s l) = c * ((1 / 2 : ℂ) * oddHat (abelTransform G) (ν / 2)) := by
  obtain ⟨c1, hc1, he1⟩ := pairO_oppLow ν hG l
  obtain ⟨c2, hc2, he2⟩ := pairO_oppProf_aux ν hG l s
  refine ⟨c2 * c1, ?_, ?_⟩
  · rw [norm_mul, mul_pow, hc1, hc2]
  · rw [he2, he1, pairO_base hG ν]; ring

/-! ### The same-sign blocks -/

lemma pairO_sameLow {G : ℝ → ℂ} (hG : IsGen G) (k : ℕ) :
    ∃ c : ℂ, ‖c‖ ^ 2 = (ν / 2) ^ 2 * Wn k (ν / 2) ∧
      pairO 1 ν (-1 - (k : ℤ)) 0 (sameLow G k) = c * pairO 1 ν 0 0 (prof0 G) := by
  induction k with
  | zero =>
    have hs := pairO1_ladUp_m ν 0 0 (a := 1 / 2) (b := -(1 / 2 : ℝ)) (by simp) (by simp)
      (closed_prof0 hG) (by simpa [sameLow] using closed_sameLow hG 0)
    refine ⟨weightExp 1 ν - ((0 : ℤ) : ℂ) + 1, ?_, ?_⟩
    · rw [normSq_weightExp_sub]; simp [Wn_zero]
    · simp only [sameLow]
      simpa using hs
  | succ k ih =>
    obtain ⟨c, hc, he⟩ := ih
    have hs := pairO1_ladUp_m ν (-1 - (k : ℤ)) 0 (a := 1 / 2) (b := 1 / 2 + k) (by simp)
      (by push_cast; ring) (by simpa [sameLow] using closed_sameLow hG k)
      (by simpa [sameLow] using closed_sameLow hG (k + 1))
    refine ⟨(weightExp 1 ν - ((-1 - (k : ℤ) : ℤ) : ℂ) + 1) * c, ?_, ?_⟩
    · rw [norm_mul, mul_pow, normSq_weightExp_sub, hc, Wn_succ]
      push_cast; ring
    · simp only [sameLow]
      have e : (-1 - (k : ℤ)) - 1 = -1 - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [← e, hs, he]; ring

lemma pairO_sameProf_aux {G : ℝ → ℂ} (hG : IsGen G) (k j : ℕ) :
    ∃ c : ℂ, ‖c‖ ^ 2 = Wn j (ν / 2) ∧
      pairO 1 ν (-1 - (k : ℤ)) (j : ℤ) (sameProf G j k) =
        c * pairO 1 ν (-1 - (k : ℤ)) 0 (sameLow G k) := by
  induction j with
  | zero => exact ⟨1, by simp [Wn_zero], by simp [sameProf]⟩
  | succ j ih =>
    obtain ⟨c, hc, he⟩ := ih
    have hs := pairO1_ladUp_n ν (-1 - (k : ℤ)) (j : ℤ) (a := 1 / 2 + j) (b := 1 / 2 + k)
      (by push_cast; ring) (by push_cast; ring) (closed_sameProf hG j k)
      (by simpa [sameProf] using closed_sameProf hG (j + 1) k)
    refine ⟨-(starRingEnd ℂ) (weightExp 1 ν + (((j : ℤ) + 1 : ℤ) : ℂ) + 1) * c, ?_, ?_⟩
    · rw [norm_mul, mul_pow, norm_neg, Complex.norm_conj, normSq_weightExp_add, hc, Wn_succ]
      push_cast; ring
    · simp only [sameProf]
      push_cast at hs ⊢
      rw [hs, he]; ring

/-- **The pairing of the profile of the same-sign block `(1/2 + j, 1/2 + k)` with its matrix coefficient.** -/
theorem pairO_sameProf {G : ℝ → ℂ} (hG : IsGen G) (j k : ℕ) :
    ∃ c : ℂ, ‖c‖ ^ 2 = (ν / 2) ^ 2 * Wn j (ν / 2) * Wn k (ν / 2) ∧
      pairO 1 ν (-1 - (k : ℤ)) (j : ℤ) (sameProf G j k) =
        c * ((1 / 2 : ℂ) * oddHat (abelTransform G) (ν / 2)) := by
  obtain ⟨c1, hc1, he1⟩ := pairO_sameLow ν hG k
  obtain ⟨c2, hc2, he2⟩ := pairO_sameProf_aux ν hG k j
  refine ⟨c2 * c1, ?_, ?_⟩
  · rw [norm_mul, mul_pow, hc1, hc2]; ring
  · rw [he2, he1, pairO_base hG ν]; ring

end Lightlike.Lorentz.SL2ROddPlancherel
