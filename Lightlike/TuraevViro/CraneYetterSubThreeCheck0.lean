import Lightlike.TuraevViro.CraneYetterSubThree

/-!
# The cone colourings of the 1-5 subdivision of `∂Δ⁵` at `r = 3`: kernel certificate, codes `0` to `8191`

For each block of 128 codes, the weight at `q = e^{iπ/3}` of the cone colouring passes `flatW3`, i.e. it is `1`
(`weight3_sub7_one`), checked by kernel `decide`.
-/

open Finset

namespace Lightlike.TV

/-- The codes `0` to `127` have weight `1` at `r = 3`. -/
theorem subThree_w_0 : ∀ m ∈ range 128, flatW3 (0 * 128 + m) = true := by
  decide +kernel

/-- The codes `128` to `255` have weight `1` at `r = 3`. -/
theorem subThree_w_1 : ∀ m ∈ range 128, flatW3 (1 * 128 + m) = true := by
  decide +kernel

/-- The codes `256` to `383` have weight `1` at `r = 3`. -/
theorem subThree_w_2 : ∀ m ∈ range 128, flatW3 (2 * 128 + m) = true := by
  decide +kernel

/-- The codes `384` to `511` have weight `1` at `r = 3`. -/
theorem subThree_w_3 : ∀ m ∈ range 128, flatW3 (3 * 128 + m) = true := by
  decide +kernel

/-- The codes `512` to `639` have weight `1` at `r = 3`. -/
theorem subThree_w_4 : ∀ m ∈ range 128, flatW3 (4 * 128 + m) = true := by
  decide +kernel

/-- The codes `640` to `767` have weight `1` at `r = 3`. -/
theorem subThree_w_5 : ∀ m ∈ range 128, flatW3 (5 * 128 + m) = true := by
  decide +kernel

/-- The codes `768` to `895` have weight `1` at `r = 3`. -/
theorem subThree_w_6 : ∀ m ∈ range 128, flatW3 (6 * 128 + m) = true := by
  decide +kernel

/-- The codes `896` to `1023` have weight `1` at `r = 3`. -/
theorem subThree_w_7 : ∀ m ∈ range 128, flatW3 (7 * 128 + m) = true := by
  decide +kernel

/-- The codes `1024` to `1151` have weight `1` at `r = 3`. -/
theorem subThree_w_8 : ∀ m ∈ range 128, flatW3 (8 * 128 + m) = true := by
  decide +kernel

/-- The codes `1152` to `1279` have weight `1` at `r = 3`. -/
theorem subThree_w_9 : ∀ m ∈ range 128, flatW3 (9 * 128 + m) = true := by
  decide +kernel

/-- The codes `1280` to `1407` have weight `1` at `r = 3`. -/
theorem subThree_w_10 : ∀ m ∈ range 128, flatW3 (10 * 128 + m) = true := by
  decide +kernel

/-- The codes `1408` to `1535` have weight `1` at `r = 3`. -/
theorem subThree_w_11 : ∀ m ∈ range 128, flatW3 (11 * 128 + m) = true := by
  decide +kernel

/-- The codes `1536` to `1663` have weight `1` at `r = 3`. -/
theorem subThree_w_12 : ∀ m ∈ range 128, flatW3 (12 * 128 + m) = true := by
  decide +kernel

/-- The codes `1664` to `1791` have weight `1` at `r = 3`. -/
theorem subThree_w_13 : ∀ m ∈ range 128, flatW3 (13 * 128 + m) = true := by
  decide +kernel

/-- The codes `1792` to `1919` have weight `1` at `r = 3`. -/
theorem subThree_w_14 : ∀ m ∈ range 128, flatW3 (14 * 128 + m) = true := by
  decide +kernel

/-- The codes `1920` to `2047` have weight `1` at `r = 3`. -/
theorem subThree_w_15 : ∀ m ∈ range 128, flatW3 (15 * 128 + m) = true := by
  decide +kernel

/-- The codes `2048` to `2175` have weight `1` at `r = 3`. -/
theorem subThree_w_16 : ∀ m ∈ range 128, flatW3 (16 * 128 + m) = true := by
  decide +kernel

/-- The codes `2176` to `2303` have weight `1` at `r = 3`. -/
theorem subThree_w_17 : ∀ m ∈ range 128, flatW3 (17 * 128 + m) = true := by
  decide +kernel

/-- The codes `2304` to `2431` have weight `1` at `r = 3`. -/
theorem subThree_w_18 : ∀ m ∈ range 128, flatW3 (18 * 128 + m) = true := by
  decide +kernel

/-- The codes `2432` to `2559` have weight `1` at `r = 3`. -/
theorem subThree_w_19 : ∀ m ∈ range 128, flatW3 (19 * 128 + m) = true := by
  decide +kernel

/-- The codes `2560` to `2687` have weight `1` at `r = 3`. -/
theorem subThree_w_20 : ∀ m ∈ range 128, flatW3 (20 * 128 + m) = true := by
  decide +kernel

/-- The codes `2688` to `2815` have weight `1` at `r = 3`. -/
theorem subThree_w_21 : ∀ m ∈ range 128, flatW3 (21 * 128 + m) = true := by
  decide +kernel

/-- The codes `2816` to `2943` have weight `1` at `r = 3`. -/
theorem subThree_w_22 : ∀ m ∈ range 128, flatW3 (22 * 128 + m) = true := by
  decide +kernel

/-- The codes `2944` to `3071` have weight `1` at `r = 3`. -/
theorem subThree_w_23 : ∀ m ∈ range 128, flatW3 (23 * 128 + m) = true := by
  decide +kernel

/-- The codes `3072` to `3199` have weight `1` at `r = 3`. -/
theorem subThree_w_24 : ∀ m ∈ range 128, flatW3 (24 * 128 + m) = true := by
  decide +kernel

/-- The codes `3200` to `3327` have weight `1` at `r = 3`. -/
theorem subThree_w_25 : ∀ m ∈ range 128, flatW3 (25 * 128 + m) = true := by
  decide +kernel

/-- The codes `3328` to `3455` have weight `1` at `r = 3`. -/
theorem subThree_w_26 : ∀ m ∈ range 128, flatW3 (26 * 128 + m) = true := by
  decide +kernel

/-- The codes `3456` to `3583` have weight `1` at `r = 3`. -/
theorem subThree_w_27 : ∀ m ∈ range 128, flatW3 (27 * 128 + m) = true := by
  decide +kernel

/-- The codes `3584` to `3711` have weight `1` at `r = 3`. -/
theorem subThree_w_28 : ∀ m ∈ range 128, flatW3 (28 * 128 + m) = true := by
  decide +kernel

/-- The codes `3712` to `3839` have weight `1` at `r = 3`. -/
theorem subThree_w_29 : ∀ m ∈ range 128, flatW3 (29 * 128 + m) = true := by
  decide +kernel

/-- The codes `3840` to `3967` have weight `1` at `r = 3`. -/
theorem subThree_w_30 : ∀ m ∈ range 128, flatW3 (30 * 128 + m) = true := by
  decide +kernel

/-- The codes `3968` to `4095` have weight `1` at `r = 3`. -/
theorem subThree_w_31 : ∀ m ∈ range 128, flatW3 (31 * 128 + m) = true := by
  decide +kernel

/-- The codes `4096` to `4223` have weight `1` at `r = 3`. -/
theorem subThree_w_32 : ∀ m ∈ range 128, flatW3 (32 * 128 + m) = true := by
  decide +kernel

/-- The codes `4224` to `4351` have weight `1` at `r = 3`. -/
theorem subThree_w_33 : ∀ m ∈ range 128, flatW3 (33 * 128 + m) = true := by
  decide +kernel

/-- The codes `4352` to `4479` have weight `1` at `r = 3`. -/
theorem subThree_w_34 : ∀ m ∈ range 128, flatW3 (34 * 128 + m) = true := by
  decide +kernel

/-- The codes `4480` to `4607` have weight `1` at `r = 3`. -/
theorem subThree_w_35 : ∀ m ∈ range 128, flatW3 (35 * 128 + m) = true := by
  decide +kernel

/-- The codes `4608` to `4735` have weight `1` at `r = 3`. -/
theorem subThree_w_36 : ∀ m ∈ range 128, flatW3 (36 * 128 + m) = true := by
  decide +kernel

/-- The codes `4736` to `4863` have weight `1` at `r = 3`. -/
theorem subThree_w_37 : ∀ m ∈ range 128, flatW3 (37 * 128 + m) = true := by
  decide +kernel

/-- The codes `4864` to `4991` have weight `1` at `r = 3`. -/
theorem subThree_w_38 : ∀ m ∈ range 128, flatW3 (38 * 128 + m) = true := by
  decide +kernel

/-- The codes `4992` to `5119` have weight `1` at `r = 3`. -/
theorem subThree_w_39 : ∀ m ∈ range 128, flatW3 (39 * 128 + m) = true := by
  decide +kernel

/-- The codes `5120` to `5247` have weight `1` at `r = 3`. -/
theorem subThree_w_40 : ∀ m ∈ range 128, flatW3 (40 * 128 + m) = true := by
  decide +kernel

/-- The codes `5248` to `5375` have weight `1` at `r = 3`. -/
theorem subThree_w_41 : ∀ m ∈ range 128, flatW3 (41 * 128 + m) = true := by
  decide +kernel

/-- The codes `5376` to `5503` have weight `1` at `r = 3`. -/
theorem subThree_w_42 : ∀ m ∈ range 128, flatW3 (42 * 128 + m) = true := by
  decide +kernel

/-- The codes `5504` to `5631` have weight `1` at `r = 3`. -/
theorem subThree_w_43 : ∀ m ∈ range 128, flatW3 (43 * 128 + m) = true := by
  decide +kernel

/-- The codes `5632` to `5759` have weight `1` at `r = 3`. -/
theorem subThree_w_44 : ∀ m ∈ range 128, flatW3 (44 * 128 + m) = true := by
  decide +kernel

/-- The codes `5760` to `5887` have weight `1` at `r = 3`. -/
theorem subThree_w_45 : ∀ m ∈ range 128, flatW3 (45 * 128 + m) = true := by
  decide +kernel

/-- The codes `5888` to `6015` have weight `1` at `r = 3`. -/
theorem subThree_w_46 : ∀ m ∈ range 128, flatW3 (46 * 128 + m) = true := by
  decide +kernel

/-- The codes `6016` to `6143` have weight `1` at `r = 3`. -/
theorem subThree_w_47 : ∀ m ∈ range 128, flatW3 (47 * 128 + m) = true := by
  decide +kernel

/-- The codes `6144` to `6271` have weight `1` at `r = 3`. -/
theorem subThree_w_48 : ∀ m ∈ range 128, flatW3 (48 * 128 + m) = true := by
  decide +kernel

/-- The codes `6272` to `6399` have weight `1` at `r = 3`. -/
theorem subThree_w_49 : ∀ m ∈ range 128, flatW3 (49 * 128 + m) = true := by
  decide +kernel

/-- The codes `6400` to `6527` have weight `1` at `r = 3`. -/
theorem subThree_w_50 : ∀ m ∈ range 128, flatW3 (50 * 128 + m) = true := by
  decide +kernel

/-- The codes `6528` to `6655` have weight `1` at `r = 3`. -/
theorem subThree_w_51 : ∀ m ∈ range 128, flatW3 (51 * 128 + m) = true := by
  decide +kernel

/-- The codes `6656` to `6783` have weight `1` at `r = 3`. -/
theorem subThree_w_52 : ∀ m ∈ range 128, flatW3 (52 * 128 + m) = true := by
  decide +kernel

/-- The codes `6784` to `6911` have weight `1` at `r = 3`. -/
theorem subThree_w_53 : ∀ m ∈ range 128, flatW3 (53 * 128 + m) = true := by
  decide +kernel

/-- The codes `6912` to `7039` have weight `1` at `r = 3`. -/
theorem subThree_w_54 : ∀ m ∈ range 128, flatW3 (54 * 128 + m) = true := by
  decide +kernel

/-- The codes `7040` to `7167` have weight `1` at `r = 3`. -/
theorem subThree_w_55 : ∀ m ∈ range 128, flatW3 (55 * 128 + m) = true := by
  decide +kernel

/-- The codes `7168` to `7295` have weight `1` at `r = 3`. -/
theorem subThree_w_56 : ∀ m ∈ range 128, flatW3 (56 * 128 + m) = true := by
  decide +kernel

/-- The codes `7296` to `7423` have weight `1` at `r = 3`. -/
theorem subThree_w_57 : ∀ m ∈ range 128, flatW3 (57 * 128 + m) = true := by
  decide +kernel

/-- The codes `7424` to `7551` have weight `1` at `r = 3`. -/
theorem subThree_w_58 : ∀ m ∈ range 128, flatW3 (58 * 128 + m) = true := by
  decide +kernel

/-- The codes `7552` to `7679` have weight `1` at `r = 3`. -/
theorem subThree_w_59 : ∀ m ∈ range 128, flatW3 (59 * 128 + m) = true := by
  decide +kernel

/-- The codes `7680` to `7807` have weight `1` at `r = 3`. -/
theorem subThree_w_60 : ∀ m ∈ range 128, flatW3 (60 * 128 + m) = true := by
  decide +kernel

/-- The codes `7808` to `7935` have weight `1` at `r = 3`. -/
theorem subThree_w_61 : ∀ m ∈ range 128, flatW3 (61 * 128 + m) = true := by
  decide +kernel

/-- The codes `7936` to `8063` have weight `1` at `r = 3`. -/
theorem subThree_w_62 : ∀ m ∈ range 128, flatW3 (62 * 128 + m) = true := by
  decide +kernel

/-- The codes `8064` to `8191` have weight `1` at `r = 3`. -/
theorem subThree_w_63 : ∀ m ∈ range 128, flatW3 (63 * 128 + m) = true := by
  decide +kernel

end Lightlike.TV
