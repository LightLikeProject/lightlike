import Lightlike.TuraevViro.CraneYetterSubFourBridge

/-!
# The cone colourings of the 1-5 subdivision of `∂Δ⁵`: kernel certificate, codes `12288` to `14335`

For each block of 128 codes, every code passes `flatOK` (the theta parities of its cone colouring and `flatN ≥ -10`),
and the sum of the coefficient vectors `flatVec` (of `2⁵ ×` the weights in the basis `1, ζ, …, ζ¹⁵`) is the stated
integer vector, checked by kernel `decide`. The 128 block vectors add up to `(903661, 0, …, 0)`.
-/

open Finset

namespace Lightlike.TV

/-- The codes `12288` to `12415` pass the kernel test. -/
theorem subFlat_ok_96 : ∀ m ∈ range 128, flatOK (96 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `12288` to `12415`. -/
theorem subFlat_vec_96 : ∑ m ∈ range 128, flatVec (96 * 128 + m) = ![5976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `12416` to `12543` pass the kernel test. -/
theorem subFlat_ok_97 : ∀ m ∈ range 128, flatOK (97 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `12416` to `12543`. -/
theorem subFlat_vec_97 : ∑ m ∈ range 128, flatVec (97 * 128 + m) = ![5576, 0, 0, 0, 0, 0, 0, 0, 624, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `12544` to `12671` pass the kernel test. -/
theorem subFlat_ok_98 : ∀ m ∈ range 128, flatOK (98 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `12544` to `12671`. -/
theorem subFlat_vec_98 : ∑ m ∈ range 128, flatVec (98 * 128 + m) = ![5576, 0, 0, 0, 0, 0, 0, 0, -624, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `12672` to `12799` pass the kernel test. -/
theorem subFlat_ok_99 : ∀ m ∈ range 128, flatOK (99 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `12672` to `12799`. -/
theorem subFlat_vec_99 : ∑ m ∈ range 128, flatVec (99 * 128 + m) = ![5852, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `12800` to `12927` pass the kernel test. -/
theorem subFlat_ok_100 : ∀ m ∈ range 128, flatOK (100 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `12800` to `12927`. -/
theorem subFlat_vec_100 : ∑ m ∈ range 128, flatVec (100 * 128 + m) = ![6568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `12928` to `13055` pass the kernel test. -/
theorem subFlat_ok_101 : ∀ m ∈ range 128, flatOK (101 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `12928` to `13055`. -/
theorem subFlat_vec_101 : ∑ m ∈ range 128, flatVec (101 * 128 + m) = ![7320, 0, 0, 0, 0, 0, 0, 0, -256, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `13056` to `13183` pass the kernel test. -/
theorem subFlat_ok_102 : ∀ m ∈ range 128, flatOK (102 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `13056` to `13183`. -/
theorem subFlat_vec_102 : ∑ m ∈ range 128, flatVec (102 * 128 + m) = ![7320, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `13184` to `13311` pass the kernel test. -/
theorem subFlat_ok_103 : ∀ m ∈ range 128, flatOK (103 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `13184` to `13311`. -/
theorem subFlat_vec_103 : ∑ m ∈ range 128, flatVec (103 * 128 + m) = ![8536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `13312` to `13439` pass the kernel test. -/
theorem subFlat_ok_104 : ∀ m ∈ range 128, flatOK (104 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `13312` to `13439`. -/
theorem subFlat_vec_104 : ∑ m ∈ range 128, flatVec (104 * 128 + m) = ![6232, 0, 0, 0, 0, 0, 0, 0, 408, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `13440` to `13567` pass the kernel test. -/
theorem subFlat_ok_105 : ∀ m ∈ range 128, flatOK (105 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `13440` to `13567`. -/
theorem subFlat_vec_105 : ∑ m ∈ range 128, flatVec (105 * 128 + m) = ![6752, 0, 0, 0, 0, 0, 0, 0, 496, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `13568` to `13695` pass the kernel test. -/
theorem subFlat_ok_106 : ∀ m ∈ range 128, flatOK (106 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `13568` to `13695`. -/
theorem subFlat_vec_106 : ∑ m ∈ range 128, flatVec (106 * 128 + m) = ![5936, 0, 0, 0, 0, 0, 0, 0, -392, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `13696` to `13823` pass the kernel test. -/
theorem subFlat_ok_107 : ∀ m ∈ range 128, flatOK (107 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `13696` to `13823`. -/
theorem subFlat_vec_107 : ∑ m ∈ range 128, flatVec (107 * 128 + m) = ![6460, 0, 0, 0, 0, 0, 0, 0, -292, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `13824` to `13951` pass the kernel test. -/
theorem subFlat_ok_108 : ∀ m ∈ range 128, flatOK (108 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `13824` to `13951`. -/
theorem subFlat_vec_108 : ∑ m ∈ range 128, flatVec (108 * 128 + m) = ![6532, 0, 0, 0, 0, 0, 0, 0, -188, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `13952` to `14079` pass the kernel test. -/
theorem subFlat_ok_109 : ∀ m ∈ range 128, flatOK (109 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `13952` to `14079`. -/
theorem subFlat_vec_109 : ∑ m ∈ range 128, flatVec (109 * 128 + m) = ![5758, 0, 0, 0, 0, 0, 0, 0, -150, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `14080` to `14207` pass the kernel test. -/
theorem subFlat_ok_110 : ∀ m ∈ range 128, flatOK (110 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `14080` to `14207`. -/
theorem subFlat_vec_110 : ∑ m ∈ range 128, flatVec (110 * 128 + m) = ![7324, 0, 0, 0, 0, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `14208` to `14335` pass the kernel test. -/
theorem subFlat_ok_111 : ∀ m ∈ range 128, flatOK (111 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `14208` to `14335`. -/
theorem subFlat_vec_111 : ∑ m ∈ range 128, flatVec (111 * 128 + m) = ![6614, 0, 0, 0, 0, 0, 0, 0, -46, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

end Lightlike.TV
