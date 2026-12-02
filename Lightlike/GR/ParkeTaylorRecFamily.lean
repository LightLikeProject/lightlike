import Lightlike.GR.ParkeTaylorAll

/-!
# Non-vacuity of the BCFW characterisation of the Parke-Taylor amplitudes

`eq_parkeTaylor_of_bcfw_mhv'` says that every family of MHV amplitudes satisfying `IsBCFWFamilyMHV` (the
three-point seeds and the single-diagram BCFW recursions, for all kinematics) is the Parke-Taylor family on generic
kinematics. The Parke-Taylor family itself does not satisfy the recursions at every degenerate kinematic point (for
`⟨02⟩ = 0` its right side vanishes), so the hypothesis needs a witness. The right sides of the recursions do not
depend on the square spinors: with `c = ⟨01⟩/⟨02⟩` the three-point factors divided by `⟨12⟩[12]` are `c³/⟨12⟩`
(`antiMHV3_one_all`) and `1/(c ⟨12⟩)` (`antiMHV3_two_all`, `antiMHV3_far_all`). The family defined by these recursions from
the seeds (`recFamily`) therefore satisfies every field (`isBCFWFamilyMHV_recFamily`).
-/

open Matrix

noncomputable section

namespace Lightlike.SpinorHelicity

/-- The ratio `c = ⟨01⟩/⟨02⟩` of the `[1, 2⟩` shift. -/
def bcfwRatio {k : ℕ} (lt : Fin (k + 3) → Fin 2 → ℂ) : ℂ := angleBr (lt 0) (lt 1) / angleBr (lt 0) (lt 2)

/-- **The family defined by the BCFW recursions**: the three-point MHV amplitudes for three gluons, and for
`m + 4` gluons the recursions of `IsBCFWFamilyMHV` with their three-point factors evaluated. -/
def recFamily : ∀ m : ℕ, Fin (m + 3) → (Fin (m + 3) → Fin 2 → ℂ) → ℂ
  | 0, j, lt =>
      if (j : ℕ) = 1 then angleBr (lt 0) (lt 1) ^ 3 / (angleBr (lt 1) (lt 2) * angleBr (lt 2) (lt 0))
      else if (j : ℕ) = 2 then angleBr (lt 2) (lt 0) ^ 3 / (angleBr (lt 0) (lt 1) * angleBr (lt 1) (lt 2))
      else 0
  | m + 1, j, lt =>
      if (j : ℕ) = 1 then
        recFamily m 1 (lt ∘ (1 : Fin (m + 4)).succAbove) * (bcfwRatio lt ^ 3 / angleBr (lt 1) (lt 2))
      else if (j : ℕ) = 2 then
        recFamily m 1 (lt ∘ (1 : Fin (m + 4)).succAbove) * (bcfwRatio lt * angleBr (lt 1) (lt 2))⁻¹
      else if h : 3 ≤ (j : ℕ) then
        recFamily m ⟨(j : ℕ) - 1, by omega⟩ (lt ∘ (1 : Fin (m + 4)).succAbove) *
          (bcfwRatio lt * angleBr (lt 1) (lt 2))⁻¹
      else 0

lemma squareBr_smul_add_left (c : ℂ) (a b : Fin 2 → ℂ) : squareBr b (c • a + b) = c * squareBr b a := by
  simp only [squareBr_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma squareBr_smul_add_right (c : ℂ) (a b : Fin 2 → ℂ) : squareBr (c • a + b) a = squareBr b a := by
  simp only [squareBr_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The three-point factor of the channel for `j = 1`, for all spinors: `Â₃ = c³ [12]`. -/
lemma antiMHV3_one_all (c : ℂ) (a b : Fin 2 → ℂ) : antiMHV3 b (c • a + b) a = c ^ 3 * squareBr a b := by
  rw [antiMHV3, squareBr_smul_add_left, squareBr_smul_add_right, squareBr_antisymm a b]
  by_cases ht : squareBr b a = 0
  · simp [ht]
  · field_simp

/-- The three-point factor of the channel for `j = 2`, for all spinors (also `c = 0`, `[12] = 0`, where both sides
are `0`): `Â₃ = [12]/c`. The library's `antiMHV3_two` assumes `c ≠ 0` and `[12] ≠ 0`. -/
lemma antiMHV3_two_all (c : ℂ) (a b : Fin 2 → ℂ) : antiMHV3 (c • a + b) a b = squareBr a b / c := by
  rw [antiMHV3, squareBr_smul_add_right, squareBr_smul_add_left, squareBr_antisymm a b]
  by_cases ht : squareBr b a = 0
  · simp [ht]
  · by_cases hc : c = 0
    · simp [hc]
    · field_simp

/-- The three-point factor of the channels for `j ≥ 3`, for all spinors: `Â₃ = [12]/c`. The library's
`antiMHV3_far` assumes `c ≠ 0` and `[12] ≠ 0`. -/
lemma antiMHV3_far_all (c : ℂ) (a b : Fin 2 → ℂ) : antiMHV3 a b (c • a + b) = squareBr a b / c := by
  rw [antiMHV3, squareBr_smul_add_left, squareBr_smul_add_right, squareBr_antisymm a b]
  by_cases ht : squareBr b a = 0
  · simp [ht]
  · by_cases hc : c = 0
    · simp [hc]
    · field_simp

/-- **Non-vacuity of `eq_parkeTaylor_of_bcfw_mhv'`**: the family defined by the BCFW recursions satisfies the seeds
and all the recursions of `IsBCFWFamilyMHV`, for all kinematics. -/
theorem isBCFWFamilyMHV_recFamily : IsBCFWFamilyMHV recFamily where
  three_one lt := by simp [recFamily]
  three_two lt := by simp [recFamily]
  rec_one m l lt h := by
    rw [recFamily, ite_eq_left (by simp), antiMHV3_one_all, mul_div_assoc]
    congr 1
    unfold bcfwRatio
    generalize angleBr (lt 0) (lt 1) / angleBr (lt 0) (lt 2) = c
    rw [mul_div_mul_right _ _ h]
  rec_two m l lt h := by
    have h2 : ((2 : Fin (m + 1 + 3)) : ℕ) = 2 := Fin.val_two
    rw [recFamily, ite_eq_right (by rw [h2]; omega), ite_eq_left h2, antiMHV3_two_all, mul_div_assoc]
    congr 1
    unfold bcfwRatio
    generalize angleBr (lt 0) (lt 1) / angleBr (lt 0) (lt 2) = c
    rw [div_div, show c * (angleBr (lt 1) (lt 2) * squareBr (l 1) (l 2)) =
      squareBr (l 1) (l 2) * (c * angleBr (lt 1) (lt 2)) by ring, div_mul_cancel_left₀ h]
  rec_far m l lt j hj h := by
    have h1 : (j : ℕ) ≠ 1 := by omega
    have h2 : (j : ℕ) ≠ 2 := by omega
    rw [recFamily, ite_eq_right h1, ite_eq_right h2, dite_eq_left hj, antiMHV3_far_all, mul_div_assoc]
    congr 1
    unfold bcfwRatio
    generalize angleBr (lt 0) (lt 1) / angleBr (lt 0) (lt 2) = c
    rw [div_div, show c * (angleBr (lt 1) (lt 2) * squareBr (l 1) (l 2)) =
      squareBr (l 1) (l 2) * (c * angleBr (lt 1) (lt 2)) by ring, div_mul_cancel_left₀ h]

end Lightlike.SpinorHelicity
