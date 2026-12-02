import Lightlike.TuraevViro.CraneYetterSubFourBridge

/-!
# The cone colourings of the 1-5 subdivision of `∂Δ⁵`: kernel certificate, codes `6144` to `8191`

For each block of 128 codes, every code passes `flatOK` (the theta parities of its cone colouring and `flatN ≥ -10`),
and the sum of the coefficient vectors `flatVec` (of `2⁵ ×` the weights in the basis `1, ζ, …, ζ¹⁵`) is the stated
integer vector, checked by kernel `decide`. The 128 block vectors add up to `(903661, 0, …, 0)`.
-/

open Finset

namespace Lightlike.TV

/-- The codes `6144` to `6271` pass the kernel test. -/
theorem subFlat_ok_48 : ∀ m ∈ range 128, flatOK (48 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `6144` to `6271`. -/
theorem subFlat_vec_48 : ∑ m ∈ range 128, flatVec (48 * 128 + m) = ![6496, 0, 0, 0, 0, 0, 0, 0, -80, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `6272` to `6399` pass the kernel test. -/
theorem subFlat_ok_49 : ∀ m ∈ range 128, flatOK (49 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `6272` to `6399`. -/
theorem subFlat_vec_49 : ∑ m ∈ range 128, flatVec (49 * 128 + m) = ![6288, 0, 0, 0, 0, 0, 0, 0, 576, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `6400` to `6527` pass the kernel test. -/
theorem subFlat_ok_50 : ∀ m ∈ range 128, flatOK (50 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `6400` to `6527`. -/
theorem subFlat_vec_50 : ∑ m ∈ range 128, flatVec (50 * 128 + m) = ![5768, 0, 0, 0, 0, 0, 0, 0, -192, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `6528` to `6655` pass the kernel test. -/
theorem subFlat_ok_51 : ∀ m ∈ range 128, flatOK (51 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `6528` to `6655`. -/
theorem subFlat_vec_51 : ∑ m ∈ range 128, flatVec (51 * 128 + m) = ![5528, 0, 0, 0, 0, 0, 0, 0, 328, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `6656` to `6783` pass the kernel test. -/
theorem subFlat_ok_52 : ∀ m ∈ range 128, flatOK (52 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `6656` to `6783`. -/
theorem subFlat_vec_52 : ∑ m ∈ range 128, flatVec (52 * 128 + m) = ![7040, 0, 0, 0, 0, 0, 0, 0, 480, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `6784` to `6911` pass the kernel test. -/
theorem subFlat_ok_53 : ∀ m ∈ range 128, flatOK (53 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `6784` to `6911`. -/
theorem subFlat_vec_53 : ∑ m ∈ range 128, flatVec (53 * 128 + m) = ![7776, 0, 0, 0, 0, 0, 0, 0, 224, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `6912` to `7039` pass the kernel test. -/
theorem subFlat_ok_54 : ∀ m ∈ range 128, flatOK (54 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `6912` to `7039`. -/
theorem subFlat_vec_54 : ∑ m ∈ range 128, flatVec (54 * 128 + m) = ![7792, 0, 0, 0, 0, 0, 0, 0, 240, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `7040` to `7167` pass the kernel test. -/
theorem subFlat_ok_55 : ∀ m ∈ range 128, flatOK (55 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `7040` to `7167`. -/
theorem subFlat_vec_55 : ∑ m ∈ range 128, flatVec (55 * 128 + m) = ![8512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `7168` to `7295` pass the kernel test. -/
theorem subFlat_ok_56 : ∀ m ∈ range 128, flatOK (56 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `7168` to `7295`. -/
theorem subFlat_vec_56 : ∑ m ∈ range 128, flatVec (56 * 128 + m) = ![6976, 0, 0, 0, 0, 0, 0, 0, 304, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `7296` to `7423` pass the kernel test. -/
theorem subFlat_ok_57 : ∀ m ∈ range 128, flatOK (57 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `7296` to `7423`. -/
theorem subFlat_vec_57 : ∑ m ∈ range 128, flatVec (57 * 128 + m) = ![7504, 0, 0, 0, 0, 0, 0, 0, 240, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `7424` to `7551` pass the kernel test. -/
theorem subFlat_ok_58 : ∀ m ∈ range 128, flatOK (58 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `7424` to `7551`. -/
theorem subFlat_vec_58 : ∑ m ∈ range 128, flatVec (58 * 128 + m) = ![6224, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `7552` to `7679` pass the kernel test. -/
theorem subFlat_ok_59 : ∀ m ∈ range 128, flatOK (59 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `7552` to `7679`. -/
theorem subFlat_vec_59 : ∑ m ∈ range 128, flatVec (59 * 128 + m) = ![6784, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `7680` to `7807` pass the kernel test. -/
theorem subFlat_ok_60 : ∀ m ∈ range 128, flatOK (60 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `7680` to `7807`. -/
theorem subFlat_vec_60 : ∑ m ∈ range 128, flatVec (60 * 128 + m) = ![6960, 0, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `7808` to `7935` pass the kernel test. -/
theorem subFlat_ok_61 : ∀ m ∈ range 128, flatOK (61 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `7808` to `7935`. -/
theorem subFlat_vec_61 : ∑ m ∈ range 128, flatVec (61 * 128 + m) = ![6096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `7936` to `8063` pass the kernel test. -/
theorem subFlat_ok_62 : ∀ m ∈ range 128, flatOK (62 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `7936` to `8063`. -/
theorem subFlat_vec_62 : ∑ m ∈ range 128, flatVec (62 * 128 + m) = ![7648, 0, 0, 0, 0, 0, 0, 0, -32, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `8064` to `8191` pass the kernel test. -/
theorem subFlat_ok_63 : ∀ m ∈ range 128, flatOK (63 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `8064` to `8191`. -/
theorem subFlat_vec_63 : ∑ m ∈ range 128, flatVec (63 * 128 + m) = ![6784, 0, 0, 0, 0, 0, 0, 0, -96, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

end Lightlike.TV
