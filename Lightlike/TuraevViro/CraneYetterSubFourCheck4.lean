import Lightlike.TuraevViro.CraneYetterSubFourBridge

/-!
# The cone colourings of the 1-5 subdivision of `∂Δ⁵`: kernel certificate, codes `8192` to `10239`

For each block of 128 codes, every code passes `flatOK` (the theta parities of its cone colouring and `flatN ≥ -10`),
and the sum of the coefficient vectors `flatVec` (of `2⁵ ×` the weights in the basis `1, ζ, …, ζ¹⁵`) is the stated
integer vector, checked by kernel `decide`. The 128 block vectors add up to `(903661, 0, …, 0)`.
-/

open Finset

namespace Lightlike.TV

/-- The codes `8192` to `8319` pass the kernel test. -/
theorem subFlat_ok_64 : ∀ m ∈ range 128, flatOK (64 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `8192` to `8319`. -/
theorem subFlat_vec_64 : ∑ m ∈ range 128, flatVec (64 * 128 + m) = ![6656, 0, 0, 0, 0, 0, 0, 0, 352, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `8320` to `8447` pass the kernel test. -/
theorem subFlat_ok_65 : ∀ m ∈ range 128, flatOK (65 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `8320` to `8447`. -/
theorem subFlat_vec_65 : ∑ m ∈ range 128, flatVec (65 * 128 + m) = ![7440, 0, 0, 0, 0, 0, 0, 0, 304, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `8448` to `8575` pass the kernel test. -/
theorem subFlat_ok_66 : ∀ m ∈ range 128, flatOK (66 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `8448` to `8575`. -/
theorem subFlat_vec_66 : ∑ m ∈ range 128, flatVec (66 * 128 + m) = ![6544, 0, 0, 0, 0, 0, 0, 0, -336, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `8576` to `8703` pass the kernel test. -/
theorem subFlat_ok_67 : ∀ m ∈ range 128, flatOK (67 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `8576` to `8703`. -/
theorem subFlat_vec_67 : ∑ m ∈ range 128, flatVec (67 * 128 + m) = ![7328, 0, 0, 0, 0, 0, 0, 0, -384, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `8704` to `8831` pass the kernel test. -/
theorem subFlat_ok_68 : ∀ m ∈ range 128, flatOK (68 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `8704` to `8831`. -/
theorem subFlat_vec_68 : ∑ m ∈ range 128, flatVec (68 * 128 + m) = ![6304, 0, 0, 0, 0, 0, 0, 0, -368, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `8832` to `8959` pass the kernel test. -/
theorem subFlat_ok_69 : ∀ m ∈ range 128, flatOK (69 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `8832` to `8959`. -/
theorem subFlat_vec_69 : ∑ m ∈ range 128, flatVec (69 * 128 + m) = ![5744, 0, 0, 0, 0, 0, 0, 0, -400, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `8960` to `9087` pass the kernel test. -/
theorem subFlat_ok_70 : ∀ m ∈ range 128, flatOK (70 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `8960` to `9087`. -/
theorem subFlat_vec_70 : ∑ m ∈ range 128, flatVec (70 * 128 + m) = ![6928, 0, 0, 0, 0, 0, 0, 0, -32, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `9088` to `9215` pass the kernel test. -/
theorem subFlat_ok_71 : ∀ m ∈ range 128, flatOK (71 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `9088` to `9215`. -/
theorem subFlat_vec_71 : ∑ m ∈ range 128, flatVec (71 * 128 + m) = ![6384, 0, 0, 0, 0, 0, 0, 0, -96, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `9216` to `9343` pass the kernel test. -/
theorem subFlat_ok_72 : ∀ m ∈ range 128, flatOK (72 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `9216` to `9343`. -/
theorem subFlat_vec_72 : ∑ m ∈ range 128, flatVec (72 * 128 + m) = ![6496, 0, 0, 0, 0, 0, 0, 0, 80, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `9344` to `9471` pass the kernel test. -/
theorem subFlat_ok_73 : ∀ m ∈ range 128, flatOK (73 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `9344` to `9471`. -/
theorem subFlat_vec_73 : ∑ m ∈ range 128, flatVec (73 * 128 + m) = ![5768, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `9472` to `9599` pass the kernel test. -/
theorem subFlat_ok_74 : ∀ m ∈ range 128, flatOK (74 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `9472` to `9599`. -/
theorem subFlat_vec_74 : ∑ m ∈ range 128, flatVec (74 * 128 + m) = ![6288, 0, 0, 0, 0, 0, 0, 0, -576, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `9600` to `9727` pass the kernel test. -/
theorem subFlat_ok_75 : ∀ m ∈ range 128, flatOK (75 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `9600` to `9727`. -/
theorem subFlat_vec_75 : ∑ m ∈ range 128, flatVec (75 * 128 + m) = ![5528, 0, 0, 0, 0, 0, 0, 0, -328, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `9728` to `9855` pass the kernel test. -/
theorem subFlat_ok_76 : ∀ m ∈ range 128, flatOK (76 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `9728` to `9855`. -/
theorem subFlat_vec_76 : ∑ m ∈ range 128, flatVec (76 * 128 + m) = ![7040, 0, 0, 0, 0, 0, 0, 0, -480, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `9856` to `9983` pass the kernel test. -/
theorem subFlat_ok_77 : ∀ m ∈ range 128, flatOK (77 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `9856` to `9983`. -/
theorem subFlat_vec_77 : ∑ m ∈ range 128, flatVec (77 * 128 + m) = ![7792, 0, 0, 0, 0, 0, 0, 0, -240, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `9984` to `10111` pass the kernel test. -/
theorem subFlat_ok_78 : ∀ m ∈ range 128, flatOK (78 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `9984` to `10111`. -/
theorem subFlat_vec_78 : ∑ m ∈ range 128, flatVec (78 * 128 + m) = ![7776, 0, 0, 0, 0, 0, 0, 0, -224, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `10112` to `10239` pass the kernel test. -/
theorem subFlat_ok_79 : ∀ m ∈ range 128, flatOK (79 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `10112` to `10239`. -/
theorem subFlat_vec_79 : ∑ m ∈ range 128, flatVec (79 * 128 + m) = ![8512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

end Lightlike.TV
