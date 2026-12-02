import Lightlike.TuraevViro.CraneYetterSubFourBridge

/-!
# The cone colourings of the 1-5 subdivision of `∂Δ⁵`: kernel certificate, codes `14336` to `16383`

For each block of 128 codes, every code passes `flatOK` (the theta parities of its cone colouring and `flatN ≥ -10`),
and the sum of the coefficient vectors `flatVec` (of `2⁵ ×` the weights in the basis `1, ζ, …, ζ¹⁵`) is the stated
integer vector, checked by kernel `decide`. The 128 block vectors add up to `(903661, 0, …, 0)`.
-/

open Finset

namespace Lightlike.TV

/-- The codes `14336` to `14463` pass the kernel test. -/
theorem subFlat_ok_112 : ∀ m ∈ range 128, flatOK (112 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `14336` to `14463`. -/
theorem subFlat_vec_112 : ∑ m ∈ range 128, flatVec (112 * 128 + m) = ![6232, 0, 0, 0, 0, 0, 0, 0, -408, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `14464` to `14591` pass the kernel test. -/
theorem subFlat_ok_113 : ∀ m ∈ range 128, flatOK (113 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `14464` to `14591`. -/
theorem subFlat_vec_113 : ∑ m ∈ range 128, flatVec (113 * 128 + m) = ![5936, 0, 0, 0, 0, 0, 0, 0, 392, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `14592` to `14719` pass the kernel test. -/
theorem subFlat_ok_114 : ∀ m ∈ range 128, flatOK (114 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `14592` to `14719`. -/
theorem subFlat_vec_114 : ∑ m ∈ range 128, flatVec (114 * 128 + m) = ![6752, 0, 0, 0, 0, 0, 0, 0, -496, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `14720` to `14847` pass the kernel test. -/
theorem subFlat_ok_115 : ∀ m ∈ range 128, flatOK (115 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `14720` to `14847`. -/
theorem subFlat_vec_115 : ∑ m ∈ range 128, flatVec (115 * 128 + m) = ![6460, 0, 0, 0, 0, 0, 0, 0, 292, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `14848` to `14975` pass the kernel test. -/
theorem subFlat_ok_116 : ∀ m ∈ range 128, flatOK (116 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `14848` to `14975`. -/
theorem subFlat_vec_116 : ∑ m ∈ range 128, flatVec (116 * 128 + m) = ![6532, 0, 0, 0, 0, 0, 0, 0, 188, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `14976` to `15103` pass the kernel test. -/
theorem subFlat_ok_117 : ∀ m ∈ range 128, flatOK (117 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `14976` to `15103`. -/
theorem subFlat_vec_117 : ∑ m ∈ range 128, flatVec (117 * 128 + m) = ![7324, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `15104` to `15231` pass the kernel test. -/
theorem subFlat_ok_118 : ∀ m ∈ range 128, flatOK (118 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `15104` to `15231`. -/
theorem subFlat_vec_118 : ∑ m ∈ range 128, flatVec (118 * 128 + m) = ![5758, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `15232` to `15359` pass the kernel test. -/
theorem subFlat_ok_119 : ∀ m ∈ range 128, flatOK (119 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `15232` to `15359`. -/
theorem subFlat_vec_119 : ∑ m ∈ range 128, flatVec (119 * 128 + m) = ![6614, 0, 0, 0, 0, 0, 0, 0, 46, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `15360` to `15487` pass the kernel test. -/
theorem subFlat_ok_120 : ∀ m ∈ range 128, flatOK (120 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `15360` to `15487`. -/
theorem subFlat_vec_120 : ∑ m ∈ range 128, flatVec (120 * 128 + m) = ![6896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `15488` to `15615` pass the kernel test. -/
theorem subFlat_ok_121 : ∀ m ∈ range 128, flatOK (121 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `15488` to `15615`. -/
theorem subFlat_vec_121 : ∑ m ∈ range 128, flatVec (121 * 128 + m) = ![7576, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `15616` to `15743` pass the kernel test. -/
theorem subFlat_ok_122 : ∀ m ∈ range 128, flatOK (122 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `15616` to `15743`. -/
theorem subFlat_vec_122 : ∑ m ∈ range 128, flatVec (122 * 128 + m) = ![7576, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `15744` to `15871` pass the kernel test. -/
theorem subFlat_ok_123 : ∀ m ∈ range 128, flatOK (123 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `15744` to `15871`. -/
theorem subFlat_vec_123 : ∑ m ∈ range 128, flatVec (123 * 128 + m) = ![8728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `15872` to `15999` pass the kernel test. -/
theorem subFlat_ok_124 : ∀ m ∈ range 128, flatOK (124 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `15872` to `15999`. -/
theorem subFlat_vec_124 : ∑ m ∈ range 128, flatVec (124 * 128 + m) = ![7092, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `16000` to `16127` pass the kernel test. -/
theorem subFlat_ok_125 : ∀ m ∈ range 128, flatOK (125 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `16000` to `16127`. -/
theorem subFlat_vec_125 : ∑ m ∈ range 128, flatVec (125 * 128 + m) = ![6232, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `16128` to `16255` pass the kernel test. -/
theorem subFlat_ok_126 : ∀ m ∈ range 128, flatOK (126 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `16128` to `16255`. -/
theorem subFlat_vec_126 : ∑ m ∈ range 128, flatVec (126 * 128 + m) = ![6232, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `16256` to `16383` pass the kernel test. -/
theorem subFlat_ok_127 : ∀ m ∈ range 128, flatOK (127 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `16256` to `16383`. -/
theorem subFlat_vec_127 : ∑ m ∈ range 128, flatVec (127 * 128 + m) = ![5753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

end Lightlike.TV
