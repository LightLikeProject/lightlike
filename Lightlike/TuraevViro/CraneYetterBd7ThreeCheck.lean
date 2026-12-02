import Lightlike.TuraevViro.CraneYetterBd7Three

/-!
# The cone colourings of `∂Δ⁵` on `Fin 7` at `r = 3`: kernel certificate

For each block of 128 codes `n < 2¹⁰`, the weight at `q = e^{iπ/3}` of the cone colouring passes `flatW3B`, i.e. it is
`1` (`weight3_bd7_one`), checked by kernel `decide`.
-/

open Finset

namespace Lightlike.TV

/-- The codes `0` to `127` of `bd7` have weight `1` at `r = 3`. -/
theorem bdThree_w_0 : ∀ m ∈ range 128, flatW3B (0 * 128 + m) = true := by
  decide +kernel

/-- The codes `128` to `255` of `bd7` have weight `1` at `r = 3`. -/
theorem bdThree_w_1 : ∀ m ∈ range 128, flatW3B (1 * 128 + m) = true := by
  decide +kernel

/-- The codes `256` to `383` of `bd7` have weight `1` at `r = 3`. -/
theorem bdThree_w_2 : ∀ m ∈ range 128, flatW3B (2 * 128 + m) = true := by
  decide +kernel

/-- The codes `384` to `511` of `bd7` have weight `1` at `r = 3`. -/
theorem bdThree_w_3 : ∀ m ∈ range 128, flatW3B (3 * 128 + m) = true := by
  decide +kernel

/-- The codes `512` to `639` of `bd7` have weight `1` at `r = 3`. -/
theorem bdThree_w_4 : ∀ m ∈ range 128, flatW3B (4 * 128 + m) = true := by
  decide +kernel

/-- The codes `640` to `767` of `bd7` have weight `1` at `r = 3`. -/
theorem bdThree_w_5 : ∀ m ∈ range 128, flatW3B (5 * 128 + m) = true := by
  decide +kernel

/-- The codes `768` to `895` of `bd7` have weight `1` at `r = 3`. -/
theorem bdThree_w_6 : ∀ m ∈ range 128, flatW3B (6 * 128 + m) = true := by
  decide +kernel

/-- The codes `896` to `1023` of `bd7` have weight `1` at `r = 3`. -/
theorem bdThree_w_7 : ∀ m ∈ range 128, flatW3B (7 * 128 + m) = true := by
  decide +kernel

end Lightlike.TV
