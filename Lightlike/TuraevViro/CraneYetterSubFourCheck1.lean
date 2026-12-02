import Lightlike.TuraevViro.CraneYetterSubFourBridge

/-!
# The cone colourings of the 1-5 subdivision of `∂Δ⁵`: kernel certificate, codes `2048` to `4095`

For each block of 128 codes, every code passes `flatOK` (the theta parities of its cone colouring and `flatN ≥ -10`),
and the sum of the coefficient vectors `flatVec` (of `2⁵ ×` the weights in the basis `1, ζ, …, ζ¹⁵`) is the stated
integer vector, checked by kernel `decide`. The 128 block vectors add up to `(903661, 0, …, 0)`.
-/

open Finset

namespace Lightlike.TV

/-- The codes `2048` to `2175` pass the kernel test. -/
theorem subFlat_ok_16 : ∀ m ∈ range 128, flatOK (16 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `2048` to `2175`. -/
theorem subFlat_vec_16 : ∑ m ∈ range 128, flatVec (16 * 128 + m) = ![7872, 0, 0, 0, 0, 0, 0, 0, 320, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `2176` to `2303` pass the kernel test. -/
theorem subFlat_ok_17 : ∀ m ∈ range 128, flatOK (17 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `2176` to `2303`. -/
theorem subFlat_vec_17 : ∑ m ∈ range 128, flatVec (17 * 128 + m) = ![8704, 0, 0, 0, 0, 0, 0, 0, 416, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `2304` to `2431` pass the kernel test. -/
theorem subFlat_ok_18 : ∀ m ∈ range 128, flatOK (18 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `2304` to `2431`. -/
theorem subFlat_vec_18 : ∑ m ∈ range 128, flatVec (18 * 128 + m) = ![7016, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `2432` to `2559` pass the kernel test. -/
theorem subFlat_ok_19 : ∀ m ∈ range 128, flatOK (19 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `2432` to `2559`. -/
theorem subFlat_vec_19 : ∑ m ∈ range 128, flatVec (19 * 128 + m) = ![7848, 0, 0, 0, 0, 0, 0, 0, 104, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `2560` to `2687` pass the kernel test. -/
theorem subFlat_ok_20 : ∀ m ∈ range 128, flatOK (20 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `2560` to `2687`. -/
theorem subFlat_vec_20 : ∑ m ∈ range 128, flatVec (20 * 128 + m) = ![7728, 0, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `2688` to `2815` pass the kernel test. -/
theorem subFlat_ok_21 : ∀ m ∈ range 128, flatOK (21 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `2688` to `2815`. -/
theorem subFlat_vec_21 : ∑ m ∈ range 128, flatVec (21 * 128 + m) = ![7072, 0, 0, 0, 0, 0, 0, 0, 176, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `2816` to `2943` pass the kernel test. -/
theorem subFlat_ok_22 : ∀ m ∈ range 128, flatOK (22 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `2816` to `2943`. -/
theorem subFlat_vec_22 : ∑ m ∈ range 128, flatVec (22 * 128 + m) = ![8448, 0, 0, 0, 0, 0, 0, 0, -160, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `2944` to `3071` pass the kernel test. -/
theorem subFlat_ok_23 : ∀ m ∈ range 128, flatOK (23 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `2944` to `3071`. -/
theorem subFlat_vec_23 : ∑ m ∈ range 128, flatVec (23 * 128 + m) = ![7848, 0, 0, 0, 0, 0, 0, 0, -104, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `3072` to `3199` pass the kernel test. -/
theorem subFlat_ok_24 : ∀ m ∈ range 128, flatOK (24 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `3072` to `3199`. -/
theorem subFlat_vec_24 : ∑ m ∈ range 128, flatVec (24 * 128 + m) = ![8160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `3200` to `3327` pass the kernel test. -/
theorem subFlat_ok_25 : ∀ m ∈ range 128, flatOK (25 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `3200` to `3327`. -/
theorem subFlat_vec_25 : ∑ m ∈ range 128, flatVec (25 * 128 + m) = ![7200, 0, 0, 0, 0, 0, 0, 0, 216, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `3328` to `3455` pass the kernel test. -/
theorem subFlat_ok_26 : ∀ m ∈ range 128, flatOK (26 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `3328` to `3455`. -/
theorem subFlat_vec_26 : ∑ m ∈ range 128, flatVec (26 * 128 + m) = ![7200, 0, 0, 0, 0, 0, 0, 0, -216, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `3456` to `3583` pass the kernel test. -/
theorem subFlat_ok_27 : ∀ m ∈ range 128, flatOK (27 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `3456` to `3583`. -/
theorem subFlat_vec_27 : ∑ m ∈ range 128, flatVec (27 * 128 + m) = ![6636, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `3584` to `3711` pass the kernel test. -/
theorem subFlat_ok_28 : ∀ m ∈ range 128, flatOK (28 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `3584` to `3711`. -/
theorem subFlat_vec_28 : ∑ m ∈ range 128, flatVec (28 * 128 + m) = ![8960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `3712` to `3839` pass the kernel test. -/
theorem subFlat_ok_29 : ∀ m ∈ range 128, flatOK (29 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `3712` to `3839`. -/
theorem subFlat_vec_29 : ∑ m ∈ range 128, flatVec (29 * 128 + m) = ![9904, 0, 0, 0, 0, 0, 0, 0, 240, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `3840` to `3967` pass the kernel test. -/
theorem subFlat_ok_30 : ∀ m ∈ range 128, flatOK (30 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `3840` to `3967`. -/
theorem subFlat_vec_30 : ∑ m ∈ range 128, flatVec (30 * 128 + m) = ![9904, 0, 0, 0, 0, 0, 0, 0, -240, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `3968` to `4095` pass the kernel test. -/
theorem subFlat_ok_31 : ∀ m ∈ range 128, flatOK (31 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `3968` to `4095`. -/
theorem subFlat_vec_31 : ∑ m ∈ range 128, flatVec (31 * 128 + m) = ![11376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

end Lightlike.TV
