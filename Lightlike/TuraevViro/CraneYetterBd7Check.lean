import Lightlike.TuraevViro.CraneYetterBd7Bridge

/-!
# The cone colourings of `∂Δ⁵` on `Fin 7`: kernel certificate

For each block of 128 codes `n < 2¹⁰`, every code passes `flatOKB` (the theta parities of its cone colouring and
`flatNB ≥ -10`), and the sum of the coefficient vectors `flatVecB` (of `2⁵ ×` the weights in the basis `1, ζ, …, ζ¹⁵`)
is the stated integer vector, checked by kernel `decide`. The 8 block vectors add up to `(62680, 0, …, 0)`.
-/

open Finset

namespace Lightlike.TV

/-- The codes `0` to `127` of `bd7` pass the kernel test. -/
theorem bdFlat_ok_0 : ∀ m ∈ range 128, flatOKB (0 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `0` to `127` of `bd7`. -/
theorem bdFlat_vec_0 : ∑ m ∈ range 128, flatVecB (0 * 128 + m) = ![9248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `128` to `255` of `bd7` pass the kernel test. -/
theorem bdFlat_ok_1 : ∀ m ∈ range 128, flatOKB (1 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `128` to `255` of `bd7`. -/
theorem bdFlat_vec_1 : ∑ m ∈ range 128, flatVecB (1 * 128 + m) = ![7568, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `256` to `383` of `bd7` pass the kernel test. -/
theorem bdFlat_ok_2 : ∀ m ∈ range 128, flatOKB (2 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `256` to `383` of `bd7`. -/
theorem bdFlat_vec_2 : ∑ m ∈ range 128, flatVecB (2 * 128 + m) = ![7616, 0, 0, 0, 0, 0, 0, 0, -224, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `384` to `511` of `bd7` pass the kernel test. -/
theorem bdFlat_ok_3 : ∀ m ∈ range 128, flatOKB (3 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `384` to `511` of `bd7`. -/
theorem bdFlat_vec_3 : ∑ m ∈ range 128, flatVecB (3 * 128 + m) = ![9568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `512` to `639` of `bd7` pass the kernel test. -/
theorem bdFlat_ok_4 : ∀ m ∈ range 128, flatOKB (4 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `512` to `639` of `bd7`. -/
theorem bdFlat_vec_4 : ∑ m ∈ range 128, flatVecB (4 * 128 + m) = ![6768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `640` to `767` of `bd7` pass the kernel test. -/
theorem bdFlat_ok_5 : ∀ m ∈ range 128, flatOKB (5 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `640` to `767` of `bd7`. -/
theorem bdFlat_vec_5 : ∑ m ∈ range 128, flatVecB (5 * 128 + m) = ![7616, 0, 0, 0, 0, 0, 0, 0, 224, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `768` to `895` of `bd7` pass the kernel test. -/
theorem bdFlat_ok_6 : ∀ m ∈ range 128, flatOKB (6 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `768` to `895` of `bd7`. -/
theorem bdFlat_vec_6 : ∑ m ∈ range 128, flatVecB (6 * 128 + m) = ![7568, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `896` to `1023` of `bd7` pass the kernel test. -/
theorem bdFlat_ok_7 : ∀ m ∈ range 128, flatOKB (7 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `896` to `1023` of `bd7`. -/
theorem bdFlat_vec_7 : ∑ m ∈ range 128, flatVecB (7 * 128 + m) = ![6728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

end Lightlike.TV
