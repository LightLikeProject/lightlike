import Lightlike.TuraevViro.CraneYetterSphereFourCoord

/-!
# The cone cocycles of `∂Δ⁵` at `q = e^{iπ/4}`: the kernel certificate

For each of the sixteen chunks of 64 cone data (by their colours on the triangles `012, 013, 014, 015`), the cone
colouring satisfies the theta parities (`ParCoord6`), the exponent of `√2` is at least `-10`, and the sum of the
coefficient vectors `sphereVec4` (of `2⁵ ×` the weights in the basis `1, ζ, …, ζ¹⁵`) is the stated integer vector, all
checked by kernel `decide`. The sixteen vectors add up to
`(62680, 0, …, 0)`, i.e. the weights add up to `62680 / 32 = 7835 / 4`.
-/

open Finset Lightlike.FourD.Tests

namespace Lightlike.TV

/-- The chunk `0` of the cone data of `∂Δ⁵`: theta parities and the exponent bound. -/
theorem sphereChunk_par_0 : ∀ b ∈ sphereChunk 0, ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧
    -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  decide +kernel

/-- The chunk `0` of the cone data of `∂Δ⁵`: the sum of the coefficient vectors. -/
theorem sphereChunk_vec_0 :
    ∑ b ∈ sphereChunk 0, sphereVec4 (Lightlike.PR.extS tri0 b) = ![4704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The chunk `1` of the cone data of `∂Δ⁵`: theta parities and the exponent bound. -/
theorem sphereChunk_par_1 : ∀ b ∈ sphereChunk 1, ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧
    -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  decide +kernel

/-- The chunk `1` of the cone data of `∂Δ⁵`: the sum of the coefficient vectors. -/
theorem sphereChunk_vec_1 :
    ∑ b ∈ sphereChunk 1, sphereVec4 (Lightlike.PR.extS tri0 b) = ![3648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The chunk `2` of the cone data of `∂Δ⁵`: theta parities and the exponent bound. -/
theorem sphereChunk_par_2 : ∀ b ∈ sphereChunk 2, ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧
    -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  decide +kernel

/-- The chunk `2` of the cone data of `∂Δ⁵`: the sum of the coefficient vectors. -/
theorem sphereChunk_vec_2 :
    ∑ b ∈ sphereChunk 2, sphereVec4 (Lightlike.PR.extS tri0 b) = ![4672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The chunk `3` of the cone data of `∂Δ⁵`: theta parities and the exponent bound. -/
theorem sphereChunk_par_3 : ∀ b ∈ sphereChunk 3, ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧
    -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  decide +kernel

/-- The chunk `3` of the cone data of `∂Δ⁵`: the sum of the coefficient vectors. -/
theorem sphereChunk_vec_3 :
    ∑ b ∈ sphereChunk 3, sphereVec4 (Lightlike.PR.extS tri0 b) = ![3792, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The chunk `4` of the cone data of `∂Δ⁵`: theta parities and the exponent bound. -/
theorem sphereChunk_par_4 : ∀ b ∈ sphereChunk 4, ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧
    -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  decide +kernel

/-- The chunk `4` of the cone data of `∂Δ⁵`: the sum of the coefficient vectors. -/
theorem sphereChunk_vec_4 :
    ∑ b ∈ sphereChunk 4, sphereVec4 (Lightlike.PR.extS tri0 b) = ![4672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The chunk `5` of the cone data of `∂Δ⁵`: theta parities and the exponent bound. -/
theorem sphereChunk_par_5 : ∀ b ∈ sphereChunk 5, ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧
    -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  decide +kernel

/-- The chunk `5` of the cone data of `∂Δ⁵`: the sum of the coefficient vectors. -/
theorem sphereChunk_vec_5 :
    ∑ b ∈ sphereChunk 5, sphereVec4 (Lightlike.PR.extS tri0 b) = ![3904, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The chunk `6` of the cone data of `∂Δ⁵`: theta parities and the exponent bound. -/
theorem sphereChunk_par_6 : ∀ b ∈ sphereChunk 6, ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧
    -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  decide +kernel

/-- The chunk `6` of the cone data of `∂Δ⁵`: the sum of the coefficient vectors. -/
theorem sphereChunk_vec_6 :
    ∑ b ∈ sphereChunk 6, sphereVec4 (Lightlike.PR.extS tri0 b) = ![4768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The chunk `7` of the cone data of `∂Δ⁵`: theta parities and the exponent bound. -/
theorem sphereChunk_par_7 : ∀ b ∈ sphereChunk 7, ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧
    -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  decide +kernel

/-- The chunk `7` of the cone data of `∂Δ⁵`: the sum of the coefficient vectors. -/
theorem sphereChunk_vec_7 :
    ∑ b ∈ sphereChunk 7, sphereVec4 (Lightlike.PR.extS tri0 b) = ![3840, 0, 0, 0, 0, 0, 0, 0, -32, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The chunk `8` of the cone data of `∂Δ⁵`: theta parities and the exponent bound. -/
theorem sphereChunk_par_8 : ∀ b ∈ sphereChunk 8, ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧
    -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  decide +kernel

/-- The chunk `8` of the cone data of `∂Δ⁵`: the sum of the coefficient vectors. -/
theorem sphereChunk_vec_8 :
    ∑ b ∈ sphereChunk 8, sphereVec4 (Lightlike.PR.extS tri0 b) = ![3648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The chunk `9` of the cone data of `∂Δ⁵`: theta parities and the exponent bound. -/
theorem sphereChunk_par_9 : ∀ b ∈ sphereChunk 9, ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧
    -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  decide +kernel

/-- The chunk `9` of the cone data of `∂Δ⁵`: the sum of the coefficient vectors. -/
theorem sphereChunk_vec_9 :
    ∑ b ∈ sphereChunk 9, sphereVec4 (Lightlike.PR.extS tri0 b) = ![3392, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The chunk `10` of the cone data of `∂Δ⁵`: theta parities and the exponent bound. -/
theorem sphereChunk_par_10 : ∀ b ∈ sphereChunk 10, ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧
    -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  decide +kernel

/-- The chunk `10` of the cone data of `∂Δ⁵`: the sum of the coefficient vectors. -/
theorem sphereChunk_vec_10 :
    ∑ b ∈ sphereChunk 10, sphereVec4 (Lightlike.PR.extS tri0 b) = ![3904, 0, 0, 0, 0, 0, 0, 0, -256, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The chunk `11` of the cone data of `∂Δ⁵`: theta parities and the exponent bound. -/
theorem sphereChunk_par_11 : ∀ b ∈ sphereChunk 11, ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧
    -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  decide +kernel

/-- The chunk `11` of the cone data of `∂Δ⁵`: the sum of the coefficient vectors. -/
theorem sphereChunk_vec_11 :
    ∑ b ∈ sphereChunk 11, sphereVec4 (Lightlike.PR.extS tri0 b) = ![3440, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The chunk `12` of the cone data of `∂Δ⁵`: theta parities and the exponent bound. -/
theorem sphereChunk_par_12 : ∀ b ∈ sphereChunk 12, ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧
    -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  decide +kernel

/-- The chunk `12` of the cone data of `∂Δ⁵`: the sum of the coefficient vectors. -/
theorem sphereChunk_vec_12 :
    ∑ b ∈ sphereChunk 12, sphereVec4 (Lightlike.PR.extS tri0 b) = ![3792, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The chunk `13` of the cone data of `∂Δ⁵`: theta parities and the exponent bound. -/
theorem sphereChunk_par_13 : ∀ b ∈ sphereChunk 13, ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧
    -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  decide +kernel

/-- The chunk `13` of the cone data of `∂Δ⁵`: the sum of the coefficient vectors. -/
theorem sphereChunk_vec_13 :
    ∑ b ∈ sphereChunk 13, sphereVec4 (Lightlike.PR.extS tri0 b) = ![3440, 0, 0, 0, 0, 0, 0, 0, -32, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The chunk `14` of the cone data of `∂Δ⁵`: theta parities and the exponent bound. -/
theorem sphereChunk_par_14 : ∀ b ∈ sphereChunk 14, ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧
    -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  decide +kernel

/-- The chunk `14` of the cone data of `∂Δ⁵`: the sum of the coefficient vectors. -/
theorem sphereChunk_vec_14 :
    ∑ b ∈ sphereChunk 14, sphereVec4 (Lightlike.PR.extS tri0 b) = ![3840, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The chunk `15` of the cone data of `∂Δ⁵`: theta parities and the exponent bound. -/
theorem sphereChunk_par_15 : ∀ b ∈ sphereChunk 15, ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧
    -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  decide +kernel

/-- The chunk `15` of the cone data of `∂Δ⁵`: the sum of the coefficient vectors. -/
theorem sphereChunk_vec_15 :
    ∑ b ∈ sphereChunk 15, sphereVec4 (Lightlike.PR.extS tri0 b) = ![3224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

end Lightlike.TV
