import Lightlike.FieldTheory.RG.OneLoop

/-!
# A wrong one-loop coefficient ratio gives the wrong exponent

With the coefficient ratio `c_a/c_b = 1` instead of `(N+2)/(N+8) = 1/3` (`N = 1`), the relevant eigenvalue at the
Wilson–Fisher point would be `2 − ε` and `ν = 1/(2 − ε) = 1/2 + ε/4 + O(ε²)`. Then
`ν − (1/2 + ε/12)` is not `O(ε²)` as `ε → 0⁺` (`wrongRatio_not_isBigO`): the expansion
`ν = 1/2 + ε/12 + O(ε²)` of `nu_wilsonFisher_one_isBigO` fixes the ratio.
-/

namespace Lightlike.FieldTheory.RG

open Filter Asymptotics Topology

/-- **With the ratio `c_a/c_b = 1`, `ν = 1/(2 − ε)` is not `1/2 + ε/12 + O(ε²)`.** -/
theorem wrongRatio_not_isBigO :
    ¬ (fun ε : ℝ => 1 / (2 - ε) - (1 / 2 + ε / 12)) =O[𝓝[>] 0] (fun ε => ε ^ 2) := by
  intro h
  have hlt1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  have hg : (fun ε : ℝ => ε ^ 2 / (4 * (2 - ε))) =O[𝓝[>] 0] (fun ε => ε ^ 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hlt1] with ε h1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 4 * (2 - ε))]
    exact div_le_self (abs_nonneg _) (by linarith)
  have hid : (fun ε : ℝ => 6 * ((1 / (2 - ε) - (1 / 2 + ε / 12)) - ε ^ 2 / (4 * (2 - ε)))) =ᶠ[𝓝[>] 0]
      (fun ε => ε) := by
    filter_upwards [hlt1] with ε h1
    have h2 : (2 : ℝ) - ε ≠ 0 := by linarith
    field_simp
    ring
  have hO : (fun ε : ℝ => ε) =O[𝓝[>] 0] (fun ε => ε ^ 2) :=
    (((h.sub hg).const_mul_left 6).congr' hid EventuallyEq.rfl)
  have hlo : (fun ε : ℝ => ε ^ 2) =o[𝓝[>] 0] (fun ε => ε) := by
    have := (isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) (by norm_num)).mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have hself := hO.trans_isLittleO hlo
  refine isLittleO_irrefl ?_ hself
  exact (eventually_nhdsWithin_of_forall fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hx).frequently

end Lightlike.FieldTheory.RG
