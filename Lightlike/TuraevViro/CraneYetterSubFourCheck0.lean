import Lightlike.TuraevViro.CraneYetterSubFourBridge

/-!
# The cone colourings of the 1-5 subdivision of `∂Δ⁵`: kernel certificate, codes `0` to `2047`

For each block of 128 codes, every code passes `flatOK` (the theta parities of its cone colouring and `flatN ≥ -10`),
and the sum of the coefficient vectors `flatVec` (of `2⁵ ×` the weights in the basis `1, ζ, …, ζ¹⁵`) is the stated
integer vector, checked by kernel `decide`. The 128 block vectors add up to `(903661, 0, …, 0)`.
-/

open Finset

namespace Lightlike.TV

/-- The codes `0` to `127` pass the kernel test. -/
theorem subFlat_ok_0 : ∀ m ∈ range 128, flatOK (0 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `0` to `127`. -/
theorem subFlat_vec_0 : ∑ m ∈ range 128, flatVec (0 * 128 + m) = ![8384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `128` to `255` pass the kernel test. -/
theorem subFlat_ok_1 : ∀ m ∈ range 128, flatOK (1 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `128` to `255`. -/
theorem subFlat_vec_1 : ∑ m ∈ range 128, flatVec (1 * 128 + m) = ![9280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `256` to `383` pass the kernel test. -/
theorem subFlat_ok_2 : ∀ m ∈ range 128, flatOK (2 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `256` to `383`. -/
theorem subFlat_vec_2 : ∑ m ∈ range 128, flatVec (2 * 128 + m) = ![9280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `384` to `511` pass the kernel test. -/
theorem subFlat_ok_3 : ∀ m ∈ range 128, flatOK (3 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `384` to `511`. -/
theorem subFlat_vec_3 : ∑ m ∈ range 128, flatVec (3 * 128 + m) = ![10560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `512` to `639` pass the kernel test. -/
theorem subFlat_ok_4 : ∀ m ∈ range 128, flatOK (4 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `512` to `639`. -/
theorem subFlat_vec_4 : ∑ m ∈ range 128, flatVec (4 * 128 + m) = ![7024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `640` to `767` pass the kernel test. -/
theorem subFlat_ok_5 : ∀ m ∈ range 128, flatOK (5 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `640` to `767`. -/
theorem subFlat_vec_5 : ∑ m ∈ range 128, flatVec (5 * 128 + m) = ![6400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `768` to `895` pass the kernel test. -/
theorem subFlat_ok_6 : ∀ m ∈ range 128, flatOK (6 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `768` to `895`. -/
theorem subFlat_vec_6 : ∑ m ∈ range 128, flatVec (6 * 128 + m) = ![6400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `896` to `1023` pass the kernel test. -/
theorem subFlat_ok_7 : ∀ m ∈ range 128, flatOK (7 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `896` to `1023`. -/
theorem subFlat_vec_7 : ∑ m ∈ range 128, flatVec (7 * 128 + m) = ![6088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `1024` to `1151` pass the kernel test. -/
theorem subFlat_ok_8 : ∀ m ∈ range 128, flatOK (8 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `1024` to `1151`. -/
theorem subFlat_vec_8 : ∑ m ∈ range 128, flatVec (8 * 128 + m) = ![7872, 0, 0, 0, 0, 0, 0, 0, -320, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `1152` to `1279` pass the kernel test. -/
theorem subFlat_ok_9 : ∀ m ∈ range 128, flatOK (9 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `1152` to `1279`. -/
theorem subFlat_vec_9 : ∑ m ∈ range 128, flatVec (9 * 128 + m) = ![7016, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `1280` to `1407` pass the kernel test. -/
theorem subFlat_ok_10 : ∀ m ∈ range 128, flatOK (10 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `1280` to `1407`. -/
theorem subFlat_vec_10 : ∑ m ∈ range 128, flatVec (10 * 128 + m) = ![8704, 0, 0, 0, 0, 0, 0, 0, -416, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `1408` to `1535` pass the kernel test. -/
theorem subFlat_ok_11 : ∀ m ∈ range 128, flatOK (11 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `1408` to `1535`. -/
theorem subFlat_vec_11 : ∑ m ∈ range 128, flatVec (11 * 128 + m) = ![7848, 0, 0, 0, 0, 0, 0, 0, -104, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `1536` to `1663` pass the kernel test. -/
theorem subFlat_ok_12 : ∀ m ∈ range 128, flatOK (12 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `1536` to `1663`. -/
theorem subFlat_vec_12 : ∑ m ∈ range 128, flatVec (12 * 128 + m) = ![7728, 0, 0, 0, 0, 0, 0, 0, -144, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `1664` to `1791` pass the kernel test. -/
theorem subFlat_ok_13 : ∀ m ∈ range 128, flatOK (13 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `1664` to `1791`. -/
theorem subFlat_vec_13 : ∑ m ∈ range 128, flatVec (13 * 128 + m) = ![8448, 0, 0, 0, 0, 0, 0, 0, 160, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `1792` to `1919` pass the kernel test. -/
theorem subFlat_ok_14 : ∀ m ∈ range 128, flatOK (14 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `1792` to `1919`. -/
theorem subFlat_vec_14 : ∑ m ∈ range 128, flatVec (14 * 128 + m) = ![7072, 0, 0, 0, 0, 0, 0, 0, -176, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `1920` to `2047` pass the kernel test. -/
theorem subFlat_ok_15 : ∀ m ∈ range 128, flatOK (15 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `1920` to `2047`. -/
theorem subFlat_vec_15 : ∑ m ∈ range 128, flatVec (15 * 128 + m) = ![7848, 0, 0, 0, 0, 0, 0, 0, 104, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

end Lightlike.TV
