import Lightlike.TuraevViro.CraneYetterSubThree

/-!
# The cone colourings of the 1-5 subdivision of `∂Δ⁵` at `r = 3`: kernel certificate, codes `8192` to `16383`

For each block of 128 codes, the weight at `q = e^{iπ/3}` of the cone colouring passes `flatW3`, i.e. it is `1`
(`weight3_sub7_one`), checked by kernel `decide`.
-/

open Finset

namespace Lightlike.TV

/-- The codes `8192` to `8319` have weight `1` at `r = 3`. -/
theorem subThree_w_64 : ∀ m ∈ range 128, flatW3 (64 * 128 + m) = true := by
  decide +kernel

/-- The codes `8320` to `8447` have weight `1` at `r = 3`. -/
theorem subThree_w_65 : ∀ m ∈ range 128, flatW3 (65 * 128 + m) = true := by
  decide +kernel

/-- The codes `8448` to `8575` have weight `1` at `r = 3`. -/
theorem subThree_w_66 : ∀ m ∈ range 128, flatW3 (66 * 128 + m) = true := by
  decide +kernel

/-- The codes `8576` to `8703` have weight `1` at `r = 3`. -/
theorem subThree_w_67 : ∀ m ∈ range 128, flatW3 (67 * 128 + m) = true := by
  decide +kernel

/-- The codes `8704` to `8831` have weight `1` at `r = 3`. -/
theorem subThree_w_68 : ∀ m ∈ range 128, flatW3 (68 * 128 + m) = true := by
  decide +kernel

/-- The codes `8832` to `8959` have weight `1` at `r = 3`. -/
theorem subThree_w_69 : ∀ m ∈ range 128, flatW3 (69 * 128 + m) = true := by
  decide +kernel

/-- The codes `8960` to `9087` have weight `1` at `r = 3`. -/
theorem subThree_w_70 : ∀ m ∈ range 128, flatW3 (70 * 128 + m) = true := by
  decide +kernel

/-- The codes `9088` to `9215` have weight `1` at `r = 3`. -/
theorem subThree_w_71 : ∀ m ∈ range 128, flatW3 (71 * 128 + m) = true := by
  decide +kernel

/-- The codes `9216` to `9343` have weight `1` at `r = 3`. -/
theorem subThree_w_72 : ∀ m ∈ range 128, flatW3 (72 * 128 + m) = true := by
  decide +kernel

/-- The codes `9344` to `9471` have weight `1` at `r = 3`. -/
theorem subThree_w_73 : ∀ m ∈ range 128, flatW3 (73 * 128 + m) = true := by
  decide +kernel

/-- The codes `9472` to `9599` have weight `1` at `r = 3`. -/
theorem subThree_w_74 : ∀ m ∈ range 128, flatW3 (74 * 128 + m) = true := by
  decide +kernel

/-- The codes `9600` to `9727` have weight `1` at `r = 3`. -/
theorem subThree_w_75 : ∀ m ∈ range 128, flatW3 (75 * 128 + m) = true := by
  decide +kernel

/-- The codes `9728` to `9855` have weight `1` at `r = 3`. -/
theorem subThree_w_76 : ∀ m ∈ range 128, flatW3 (76 * 128 + m) = true := by
  decide +kernel

/-- The codes `9856` to `9983` have weight `1` at `r = 3`. -/
theorem subThree_w_77 : ∀ m ∈ range 128, flatW3 (77 * 128 + m) = true := by
  decide +kernel

/-- The codes `9984` to `10111` have weight `1` at `r = 3`. -/
theorem subThree_w_78 : ∀ m ∈ range 128, flatW3 (78 * 128 + m) = true := by
  decide +kernel

/-- The codes `10112` to `10239` have weight `1` at `r = 3`. -/
theorem subThree_w_79 : ∀ m ∈ range 128, flatW3 (79 * 128 + m) = true := by
  decide +kernel

/-- The codes `10240` to `10367` have weight `1` at `r = 3`. -/
theorem subThree_w_80 : ∀ m ∈ range 128, flatW3 (80 * 128 + m) = true := by
  decide +kernel

/-- The codes `10368` to `10495` have weight `1` at `r = 3`. -/
theorem subThree_w_81 : ∀ m ∈ range 128, flatW3 (81 * 128 + m) = true := by
  decide +kernel

/-- The codes `10496` to `10623` have weight `1` at `r = 3`. -/
theorem subThree_w_82 : ∀ m ∈ range 128, flatW3 (82 * 128 + m) = true := by
  decide +kernel

/-- The codes `10624` to `10751` have weight `1` at `r = 3`. -/
theorem subThree_w_83 : ∀ m ∈ range 128, flatW3 (83 * 128 + m) = true := by
  decide +kernel

/-- The codes `10752` to `10879` have weight `1` at `r = 3`. -/
theorem subThree_w_84 : ∀ m ∈ range 128, flatW3 (84 * 128 + m) = true := by
  decide +kernel

/-- The codes `10880` to `11007` have weight `1` at `r = 3`. -/
theorem subThree_w_85 : ∀ m ∈ range 128, flatW3 (85 * 128 + m) = true := by
  decide +kernel

/-- The codes `11008` to `11135` have weight `1` at `r = 3`. -/
theorem subThree_w_86 : ∀ m ∈ range 128, flatW3 (86 * 128 + m) = true := by
  decide +kernel

/-- The codes `11136` to `11263` have weight `1` at `r = 3`. -/
theorem subThree_w_87 : ∀ m ∈ range 128, flatW3 (87 * 128 + m) = true := by
  decide +kernel

/-- The codes `11264` to `11391` have weight `1` at `r = 3`. -/
theorem subThree_w_88 : ∀ m ∈ range 128, flatW3 (88 * 128 + m) = true := by
  decide +kernel

/-- The codes `11392` to `11519` have weight `1` at `r = 3`. -/
theorem subThree_w_89 : ∀ m ∈ range 128, flatW3 (89 * 128 + m) = true := by
  decide +kernel

/-- The codes `11520` to `11647` have weight `1` at `r = 3`. -/
theorem subThree_w_90 : ∀ m ∈ range 128, flatW3 (90 * 128 + m) = true := by
  decide +kernel

/-- The codes `11648` to `11775` have weight `1` at `r = 3`. -/
theorem subThree_w_91 : ∀ m ∈ range 128, flatW3 (91 * 128 + m) = true := by
  decide +kernel

/-- The codes `11776` to `11903` have weight `1` at `r = 3`. -/
theorem subThree_w_92 : ∀ m ∈ range 128, flatW3 (92 * 128 + m) = true := by
  decide +kernel

/-- The codes `11904` to `12031` have weight `1` at `r = 3`. -/
theorem subThree_w_93 : ∀ m ∈ range 128, flatW3 (93 * 128 + m) = true := by
  decide +kernel

/-- The codes `12032` to `12159` have weight `1` at `r = 3`. -/
theorem subThree_w_94 : ∀ m ∈ range 128, flatW3 (94 * 128 + m) = true := by
  decide +kernel

/-- The codes `12160` to `12287` have weight `1` at `r = 3`. -/
theorem subThree_w_95 : ∀ m ∈ range 128, flatW3 (95 * 128 + m) = true := by
  decide +kernel

/-- The codes `12288` to `12415` have weight `1` at `r = 3`. -/
theorem subThree_w_96 : ∀ m ∈ range 128, flatW3 (96 * 128 + m) = true := by
  decide +kernel

/-- The codes `12416` to `12543` have weight `1` at `r = 3`. -/
theorem subThree_w_97 : ∀ m ∈ range 128, flatW3 (97 * 128 + m) = true := by
  decide +kernel

/-- The codes `12544` to `12671` have weight `1` at `r = 3`. -/
theorem subThree_w_98 : ∀ m ∈ range 128, flatW3 (98 * 128 + m) = true := by
  decide +kernel

/-- The codes `12672` to `12799` have weight `1` at `r = 3`. -/
theorem subThree_w_99 : ∀ m ∈ range 128, flatW3 (99 * 128 + m) = true := by
  decide +kernel

/-- The codes `12800` to `12927` have weight `1` at `r = 3`. -/
theorem subThree_w_100 : ∀ m ∈ range 128, flatW3 (100 * 128 + m) = true := by
  decide +kernel

/-- The codes `12928` to `13055` have weight `1` at `r = 3`. -/
theorem subThree_w_101 : ∀ m ∈ range 128, flatW3 (101 * 128 + m) = true := by
  decide +kernel

/-- The codes `13056` to `13183` have weight `1` at `r = 3`. -/
theorem subThree_w_102 : ∀ m ∈ range 128, flatW3 (102 * 128 + m) = true := by
  decide +kernel

/-- The codes `13184` to `13311` have weight `1` at `r = 3`. -/
theorem subThree_w_103 : ∀ m ∈ range 128, flatW3 (103 * 128 + m) = true := by
  decide +kernel

/-- The codes `13312` to `13439` have weight `1` at `r = 3`. -/
theorem subThree_w_104 : ∀ m ∈ range 128, flatW3 (104 * 128 + m) = true := by
  decide +kernel

/-- The codes `13440` to `13567` have weight `1` at `r = 3`. -/
theorem subThree_w_105 : ∀ m ∈ range 128, flatW3 (105 * 128 + m) = true := by
  decide +kernel

/-- The codes `13568` to `13695` have weight `1` at `r = 3`. -/
theorem subThree_w_106 : ∀ m ∈ range 128, flatW3 (106 * 128 + m) = true := by
  decide +kernel

/-- The codes `13696` to `13823` have weight `1` at `r = 3`. -/
theorem subThree_w_107 : ∀ m ∈ range 128, flatW3 (107 * 128 + m) = true := by
  decide +kernel

/-- The codes `13824` to `13951` have weight `1` at `r = 3`. -/
theorem subThree_w_108 : ∀ m ∈ range 128, flatW3 (108 * 128 + m) = true := by
  decide +kernel

/-- The codes `13952` to `14079` have weight `1` at `r = 3`. -/
theorem subThree_w_109 : ∀ m ∈ range 128, flatW3 (109 * 128 + m) = true := by
  decide +kernel

/-- The codes `14080` to `14207` have weight `1` at `r = 3`. -/
theorem subThree_w_110 : ∀ m ∈ range 128, flatW3 (110 * 128 + m) = true := by
  decide +kernel

/-- The codes `14208` to `14335` have weight `1` at `r = 3`. -/
theorem subThree_w_111 : ∀ m ∈ range 128, flatW3 (111 * 128 + m) = true := by
  decide +kernel

/-- The codes `14336` to `14463` have weight `1` at `r = 3`. -/
theorem subThree_w_112 : ∀ m ∈ range 128, flatW3 (112 * 128 + m) = true := by
  decide +kernel

/-- The codes `14464` to `14591` have weight `1` at `r = 3`. -/
theorem subThree_w_113 : ∀ m ∈ range 128, flatW3 (113 * 128 + m) = true := by
  decide +kernel

/-- The codes `14592` to `14719` have weight `1` at `r = 3`. -/
theorem subThree_w_114 : ∀ m ∈ range 128, flatW3 (114 * 128 + m) = true := by
  decide +kernel

/-- The codes `14720` to `14847` have weight `1` at `r = 3`. -/
theorem subThree_w_115 : ∀ m ∈ range 128, flatW3 (115 * 128 + m) = true := by
  decide +kernel

/-- The codes `14848` to `14975` have weight `1` at `r = 3`. -/
theorem subThree_w_116 : ∀ m ∈ range 128, flatW3 (116 * 128 + m) = true := by
  decide +kernel

/-- The codes `14976` to `15103` have weight `1` at `r = 3`. -/
theorem subThree_w_117 : ∀ m ∈ range 128, flatW3 (117 * 128 + m) = true := by
  decide +kernel

/-- The codes `15104` to `15231` have weight `1` at `r = 3`. -/
theorem subThree_w_118 : ∀ m ∈ range 128, flatW3 (118 * 128 + m) = true := by
  decide +kernel

/-- The codes `15232` to `15359` have weight `1` at `r = 3`. -/
theorem subThree_w_119 : ∀ m ∈ range 128, flatW3 (119 * 128 + m) = true := by
  decide +kernel

/-- The codes `15360` to `15487` have weight `1` at `r = 3`. -/
theorem subThree_w_120 : ∀ m ∈ range 128, flatW3 (120 * 128 + m) = true := by
  decide +kernel

/-- The codes `15488` to `15615` have weight `1` at `r = 3`. -/
theorem subThree_w_121 : ∀ m ∈ range 128, flatW3 (121 * 128 + m) = true := by
  decide +kernel

/-- The codes `15616` to `15743` have weight `1` at `r = 3`. -/
theorem subThree_w_122 : ∀ m ∈ range 128, flatW3 (122 * 128 + m) = true := by
  decide +kernel

/-- The codes `15744` to `15871` have weight `1` at `r = 3`. -/
theorem subThree_w_123 : ∀ m ∈ range 128, flatW3 (123 * 128 + m) = true := by
  decide +kernel

/-- The codes `15872` to `15999` have weight `1` at `r = 3`. -/
theorem subThree_w_124 : ∀ m ∈ range 128, flatW3 (124 * 128 + m) = true := by
  decide +kernel

/-- The codes `16000` to `16127` have weight `1` at `r = 3`. -/
theorem subThree_w_125 : ∀ m ∈ range 128, flatW3 (125 * 128 + m) = true := by
  decide +kernel

/-- The codes `16128` to `16255` have weight `1` at `r = 3`. -/
theorem subThree_w_126 : ∀ m ∈ range 128, flatW3 (126 * 128 + m) = true := by
  decide +kernel

/-- The codes `16256` to `16383` have weight `1` at `r = 3`. -/
theorem subThree_w_127 : ∀ m ∈ range 128, flatW3 (127 * 128 + m) = true := by
  decide +kernel

end Lightlike.TV
