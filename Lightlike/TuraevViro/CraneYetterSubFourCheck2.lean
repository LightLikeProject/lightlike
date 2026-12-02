import Lightlike.TuraevViro.CraneYetterSubFourBridge

/-!
# The cone colourings of the 1-5 subdivision of `∂Δ⁵`: kernel certificate, codes `4096` to `6143`

For each block of 128 codes, every code passes `flatOK` (the theta parities of its cone colouring and `flatN ≥ -10`),
and the sum of the coefficient vectors `flatVec` (of `2⁵ ×` the weights in the basis `1, ζ, …, ζ¹⁵`) is the stated
integer vector, checked by kernel `decide`. The 128 block vectors add up to `(903661, 0, …, 0)`.
-/

open Finset

namespace Lightlike.TV

/-- The codes `4096` to `4223` pass the kernel test. -/
theorem subFlat_ok_32 : ∀ m ∈ range 128, flatOK (32 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `4096` to `4223`. -/
theorem subFlat_vec_32 : ∑ m ∈ range 128, flatVec (32 * 128 + m) = ![6656, 0, 0, 0, 0, 0, 0, 0, -352, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `4224` to `4351` pass the kernel test. -/
theorem subFlat_ok_33 : ∀ m ∈ range 128, flatOK (33 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `4224` to `4351`. -/
theorem subFlat_vec_33 : ∑ m ∈ range 128, flatVec (33 * 128 + m) = ![6544, 0, 0, 0, 0, 0, 0, 0, 336, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `4352` to `4479` pass the kernel test. -/
theorem subFlat_ok_34 : ∀ m ∈ range 128, flatOK (34 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `4352` to `4479`. -/
theorem subFlat_vec_34 : ∑ m ∈ range 128, flatVec (34 * 128 + m) = ![7440, 0, 0, 0, 0, 0, 0, 0, -304, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `4480` to `4607` pass the kernel test. -/
theorem subFlat_ok_35 : ∀ m ∈ range 128, flatOK (35 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `4480` to `4607`. -/
theorem subFlat_vec_35 : ∑ m ∈ range 128, flatVec (35 * 128 + m) = ![7328, 0, 0, 0, 0, 0, 0, 0, 384, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `4608` to `4735` pass the kernel test. -/
theorem subFlat_ok_36 : ∀ m ∈ range 128, flatOK (36 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `4608` to `4735`. -/
theorem subFlat_vec_36 : ∑ m ∈ range 128, flatVec (36 * 128 + m) = ![6304, 0, 0, 0, 0, 0, 0, 0, 368, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `4736` to `4863` pass the kernel test. -/
theorem subFlat_ok_37 : ∀ m ∈ range 128, flatOK (37 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `4736` to `4863`. -/
theorem subFlat_vec_37 : ∑ m ∈ range 128, flatVec (37 * 128 + m) = ![6928, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `4864` to `4991` pass the kernel test. -/
theorem subFlat_ok_38 : ∀ m ∈ range 128, flatOK (38 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `4864` to `4991`. -/
theorem subFlat_vec_38 : ∑ m ∈ range 128, flatVec (38 * 128 + m) = ![5744, 0, 0, 0, 0, 0, 0, 0, 400, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `4992` to `5119` pass the kernel test. -/
theorem subFlat_ok_39 : ∀ m ∈ range 128, flatOK (39 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `4992` to `5119`. -/
theorem subFlat_vec_39 : ∑ m ∈ range 128, flatVec (39 * 128 + m) = ![6384, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `5120` to `5247` pass the kernel test. -/
theorem subFlat_ok_40 : ∀ m ∈ range 128, flatOK (40 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `5120` to `5247`. -/
theorem subFlat_vec_40 : ∑ m ∈ range 128, flatVec (40 * 128 + m) = ![7120, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `5248` to `5375` pass the kernel test. -/
theorem subFlat_ok_41 : ∀ m ∈ range 128, flatOK (41 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `5248` to `5375`. -/
theorem subFlat_vec_41 : ∑ m ∈ range 128, flatVec (41 * 128 + m) = ![7680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `5376` to `5503` pass the kernel test. -/
theorem subFlat_ok_42 : ∀ m ∈ range 128, flatOK (42 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `5376` to `5503`. -/
theorem subFlat_vec_42 : ∑ m ∈ range 128, flatVec (42 * 128 + m) = ![7952, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `5504` to `5631` pass the kernel test. -/
theorem subFlat_ok_43 : ∀ m ∈ range 128, flatOK (43 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `5504` to `5631`. -/
theorem subFlat_vec_43 : ∑ m ∈ range 128, flatVec (43 * 128 + m) = ![8512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `5632` to `5759` pass the kernel test. -/
theorem subFlat_ok_44 : ∀ m ∈ range 128, flatOK (44 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `5632` to `5759`. -/
theorem subFlat_vec_44 : ∑ m ∈ range 128, flatVec (44 * 128 + m) = ![6200, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `5760` to `5887` pass the kernel test. -/
theorem subFlat_ok_45 : ∀ m ∈ range 128, flatOK (45 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `5760` to `5887`. -/
theorem subFlat_vec_45 : ∑ m ∈ range 128, flatVec (45 * 128 + m) = ![5380, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `5888` to `6015` pass the kernel test. -/
theorem subFlat_ok_46 : ∀ m ∈ range 128, flatOK (46 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `5888` to `6015`. -/
theorem subFlat_vec_46 : ∑ m ∈ range 128, flatVec (46 * 128 + m) = ![5688, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `6016` to `6143` pass the kernel test. -/
theorem subFlat_ok_47 : ∀ m ∈ range 128, flatOK (47 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `6016` to `6143`. -/
theorem subFlat_vec_47 : ∑ m ∈ range 128, flatVec (47 * 128 + m) = ![4868, 0, 0, 0, 0, 0, 0, 0, 52, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

end Lightlike.TV
