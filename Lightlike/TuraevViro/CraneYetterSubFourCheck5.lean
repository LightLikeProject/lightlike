import Lightlike.TuraevViro.CraneYetterSubFourBridge

/-!
# The cone colourings of the 1-5 subdivision of `∂Δ⁵`: kernel certificate, codes `10240` to `12287`

For each block of 128 codes, every code passes `flatOK` (the theta parities of its cone colouring and `flatN ≥ -10`),
and the sum of the coefficient vectors `flatVec` (of `2⁵ ×` the weights in the basis `1, ζ, …, ζ¹⁵`) is the stated
integer vector, checked by kernel `decide`. The 128 block vectors add up to `(903661, 0, …, 0)`.
-/

open Finset

namespace Lightlike.TV

/-- The codes `10240` to `10367` pass the kernel test. -/
theorem subFlat_ok_80 : ∀ m ∈ range 128, flatOK (80 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `10240` to `10367`. -/
theorem subFlat_vec_80 : ∑ m ∈ range 128, flatVec (80 * 128 + m) = ![7120, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `10368` to `10495` pass the kernel test. -/
theorem subFlat_ok_81 : ∀ m ∈ range 128, flatOK (81 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `10368` to `10495`. -/
theorem subFlat_vec_81 : ∑ m ∈ range 128, flatVec (81 * 128 + m) = ![7952, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `10496` to `10623` pass the kernel test. -/
theorem subFlat_ok_82 : ∀ m ∈ range 128, flatOK (82 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `10496` to `10623`. -/
theorem subFlat_vec_82 : ∑ m ∈ range 128, flatVec (82 * 128 + m) = ![7680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `10624` to `10751` pass the kernel test. -/
theorem subFlat_ok_83 : ∀ m ∈ range 128, flatOK (83 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `10624` to `10751`. -/
theorem subFlat_vec_83 : ∑ m ∈ range 128, flatVec (83 * 128 + m) = ![8512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `10752` to `10879` pass the kernel test. -/
theorem subFlat_ok_84 : ∀ m ∈ range 128, flatOK (84 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `10752` to `10879`. -/
theorem subFlat_vec_84 : ∑ m ∈ range 128, flatVec (84 * 128 + m) = ![6200, 0, 0, 0, 0, 0, 0, 0, -152, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `10880` to `11007` pass the kernel test. -/
theorem subFlat_ok_85 : ∀ m ∈ range 128, flatOK (85 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `10880` to `11007`. -/
theorem subFlat_vec_85 : ∑ m ∈ range 128, flatVec (85 * 128 + m) = ![5688, 0, 0, 0, 0, 0, 0, 0, -168, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `11008` to `11135` pass the kernel test. -/
theorem subFlat_ok_86 : ∀ m ∈ range 128, flatOK (86 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `11008` to `11135`. -/
theorem subFlat_vec_86 : ∑ m ∈ range 128, flatVec (86 * 128 + m) = ![5380, 0, 0, 0, 0, 0, 0, 0, -20, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `11136` to `11263` pass the kernel test. -/
theorem subFlat_ok_87 : ∀ m ∈ range 128, flatOK (87 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `11136` to `11263`. -/
theorem subFlat_vec_87 : ∑ m ∈ range 128, flatVec (87 * 128 + m) = ![4868, 0, 0, 0, 0, 0, 0, 0, -52, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `11264` to `11391` pass the kernel test. -/
theorem subFlat_ok_88 : ∀ m ∈ range 128, flatOK (88 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `11264` to `11391`. -/
theorem subFlat_vec_88 : ∑ m ∈ range 128, flatVec (88 * 128 + m) = ![6976, 0, 0, 0, 0, 0, 0, 0, -304, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `11392` to `11519` pass the kernel test. -/
theorem subFlat_ok_89 : ∀ m ∈ range 128, flatOK (89 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `11392` to `11519`. -/
theorem subFlat_vec_89 : ∑ m ∈ range 128, flatVec (89 * 128 + m) = ![6224, 0, 0, 0, 0, 0, 0, 0, -168, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `11520` to `11647` pass the kernel test. -/
theorem subFlat_ok_90 : ∀ m ∈ range 128, flatOK (90 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `11520` to `11647`. -/
theorem subFlat_vec_90 : ∑ m ∈ range 128, flatVec (90 * 128 + m) = ![7504, 0, 0, 0, 0, 0, 0, 0, -240, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `11648` to `11775` pass the kernel test. -/
theorem subFlat_ok_91 : ∀ m ∈ range 128, flatOK (91 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `11648` to `11775`. -/
theorem subFlat_vec_91 : ∑ m ∈ range 128, flatVec (91 * 128 + m) = ![6784, 0, 0, 0, 0, 0, 0, 0, -96, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `11776` to `11903` pass the kernel test. -/
theorem subFlat_ok_92 : ∀ m ∈ range 128, flatOK (92 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `11776` to `11903`. -/
theorem subFlat_vec_92 : ∑ m ∈ range 128, flatVec (92 * 128 + m) = ![6960, 0, 0, 0, 0, 0, 0, 0, -144, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `11904` to `12031` pass the kernel test. -/
theorem subFlat_ok_93 : ∀ m ∈ range 128, flatOK (93 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `11904` to `12031`. -/
theorem subFlat_vec_93 : ∑ m ∈ range 128, flatVec (93 * 128 + m) = ![7648, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `12032` to `12159` pass the kernel test. -/
theorem subFlat_ok_94 : ∀ m ∈ range 128, flatOK (94 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `12032` to `12159`. -/
theorem subFlat_vec_94 : ∑ m ∈ range 128, flatVec (94 * 128 + m) = ![6096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The codes `12160` to `12287` pass the kernel test. -/
theorem subFlat_ok_95 : ∀ m ∈ range 128, flatOK (95 * 128 + m) = true := by
  decide +kernel

/-- The coefficient vectors of the codes `12160` to `12287`. -/
theorem subFlat_vec_95 : ∑ m ∈ range 128, flatVec (95 * 128 + m) = ![6784, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

end Lightlike.TV
