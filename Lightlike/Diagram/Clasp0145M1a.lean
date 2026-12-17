import Mathlib
import Lightlike.Diagram.Clasp0145Twist

/-!
# The 0145 chain, m1a: words 0 to 10

Named window steps from `wE17` to `wM010` (the after word `wE17` of `Clasp0145Twist` is word 0); each step is a `StepX` or a `CurlStep` checked by `decide`. `closedVal_m1a`: the closed values of the first and the last word agree up to the recorded curl factors, for every colouring under which `wA` is admissible with colours at most `r - 2`.
-/

namespace Lightlike.TemperleyLieb.Clasp0145

open Lightlike.TV Lightlike.TemperleyLieb

/-- Word 1 of the 0145 chain after `wE17`. -/
def wM001 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.V 2 6 5, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.jw 2, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 2 of the 0145 chain after `wE17`. -/
def wM002 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.V 2 6 5, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.jw 3, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 3 of the 0145 chain after `wE17`. -/
def wM003 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.V 2 6 5, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.jw 3, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 4 of the 0145 chain after `wE17`. -/
def wM004 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.V 2 6 5, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.jw 5, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 5 of the 0145 chain after `wE17`. -/
def wM005 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.V 2 6 5, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.jw 4, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 6 of the 0145 chain after `wE17`. -/
def wM006 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.V 2 6 5, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.jw 4, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 7 of the 0145 chain after `wE17`. -/
def wM007 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.V 2 6 5, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.X 5 false, false), (.jw 6, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 8 of the 0145 chain after `wE17`. -/
def wM008 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.V 2 6 5, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.W 6 22, false), (.jw 5, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 9 of the 0145 chain after `wE17`. -/
def wM009 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.V 2 6 5, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 6, false), (.X 5 true, false), (.cup 6 1, false), (.jw 5, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

/-- Word 10 of the 0145 chain after `wE17`. -/
def wM010 : TWord ℕ :=
  [(.cap 0, false), (.W 1 19, false), (.W 1 29, false), (.W 1 9, false), (.W 1 28, false), (.V 2 6 5, false), (.X 2 false, false), (.X 3 false, false), (.W 1 18, false), (.X 2 false, false), (.X 3 false, false), (.W 1 32, false), (.X 2 false, false), (.X 3 false, false), (.X 5 false, false), (.X 4 false, false), (.W 4 35, false), (.W 5 5, false), (.V 6 21 11, false), (.W 0 19, false), (.V 1 33 15, false), (.W 2 7, false), (.V 1 13 23, false), (.X 2 false, false), (.X 3 false, false), (.X 4 false, false), (.cap 6, false), (.X 5 false, false), (.cup 6 1, false), (.X 5 true, false), (.X 4 true, false), (.X 1 false, false), (.X 3 true, false), (.cup 2 2, false), (.W 5 12, false), (.X 4 true, false), (.X 3 true, false), (.cap 5, false), (.X 6 false, false), (.cup 6 1, false), (.jw 5, false), (.W 6 22, false), (.X 5 false, false), (.cup 4 0, false), (.X 2 true, false), (.X 4 false, false), (.cup 3 6, false), (.X 1 true, false), (.X 2 true, false), (.V 2 1 8, false), (.V 1 3 24, false), (.cup 0 14, false)]

theorem step_m001 : StepX wE17 wM001 :=
  StepX.jw_rev (A := wE17.take 48) (B := wE17.drop 49) (l := [14, 3]) (r := [])
    (JwRule.legV0 1 8 24) (by decide +kernel) rfl rfl

theorem step_m002 : StepX wM001 wM002 :=
  StepX.jw (A := wM001.take 47) (B := wM001.drop 49) (l := [14, 3]) (r := [])
    (JwRule.crossL 1 8 true false) (by decide +kernel) rfl rfl

theorem step_m003 : StepX wM002 wM003 :=
  StepX.walk_rev (A := wM002.take 46) (B := wM002.drop 48) (l := [14]) (r := [])
    (WalkRule.interchange (l := [3, 8]) (l' := [8, 3]) (r := [1]) (r' := [1]) [(.X 0 true, false)] [(.jw 0, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_m004 : StepX wM003 wM004 :=
  StepX.walk_rev (A := wM003.take 45) (B := wM003.drop 47) (l := [14, 8, 3]) (r := [])
    (WalkRule.interchange (l := []) (l' := [6, 6]) (r := [1]) (r' := [1]) [(.cup 0 6, false)] [(.jw 0, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_m005 : StepX wM004 wM005 :=
  StepX.jw (A := wM004.take 44) (B := wM004.drop 46) (l := [14, 8, 3, 6]) (r := [])
    (JwRule.crossR 6 1 false false) (by decide +kernel) rfl rfl

theorem step_m006 : StepX wM005 wM006 :=
  StepX.walk_rev (A := wM005.take 43) (B := wM005.drop 45) (l := [14, 8]) (r := [6])
    (WalkRule.interchange (l := [3, 6]) (l' := [6, 3]) (r := [1]) (r' := [1]) [(.X 0 true, false)] [(.jw 0, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_m007 : StepX wM006 wM007 :=
  StepX.walk_rev (A := wM006.take 42) (B := wM006.drop 44) (l := [14, 8, 6, 3]) (r := [6])
    (WalkRule.interchange (l := []) (l' := [0, 0]) (r := [1]) (r' := [1]) [(.cup 0 0, false)] [(.jw 0, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_m008 : StepX wM007 wM008 :=
  StepX.jw (A := wM007.take 41) (B := wM007.drop 43) (l := [14, 8, 6, 3, 0]) (r := [6])
    (JwRule.crossR 0 1 false false) (by decide +kernel) rfl rfl

theorem step_m009 : StepX wM008 wM009 :=
  StepX.walk (A := wM008.take 40) (B := wM008.drop 42) (l := [14, 8, 6, 3, 0]) (r := [])
    (WalkRule.interchange (l := [1]) (l' := [1]) (r := [0, 6]) (r' := [22]) [(.jw 0, false)] [(.W 0 22, false)] rfl rfl) (by decide +kernel) rfl rfl

theorem step_m010 : StepX wM009 wM010 :=
  StepX.extra (A := wM009.take 37) (B := wM009.drop 39) (l := [14, 8, 6, 3, 0]) (r := [22])
    (ExtraRule.capRot 1 1 true false) (by decide +kernel) rfl rfl

/-- **The 0145 chain, m1a**: words 0 to 10. -/
theorem closedVal_m1a {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : ℕ → ℕ)
    (hA : BWord.AdmFrom ν [] wA.erase ∧ BWord.BoundFrom ν (r - 2) [] wA.erase) :
    closedVal (BWord.eval (aHalf θ₀) ν wE17.erase) =
      closedVal (BWord.eval (aHalf θ₀) ν wM010.erase) := by
  have hT0 := BWord.triOK_of_admFrom ν hA.1
  have hT : ∀ v ∈ BWord.vtriples [] wA.erase ++
      (BWord.vtriples [] wA.erase).map (fun v => (v.2.1, v.1, v.2.2)), TriOK ν v := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hT0 v hv
    · obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
      exact (hT0 v₀ hv₀).swap
  have hS : ∀ ℓ ∈ wA.erase.flatMap BGenB.labels, ν ℓ ≤ r - 2 := by
    intro ℓ hℓ
    obtain ⟨g, hg, hl⟩ := List.mem_flatMap.mp hℓ
    exact hA.2.labels_le (m := []) (by decide +kernel) g hg ℓ hl
  have adm := fun w => @BWord.adm_bound_of_check ℕ _ _ ν (r - 2) _ hT _ hS w
  have a_wE17 := adm wE17.erase (by decide +kernel) (by decide +kernel)
  have a_wM001 := adm wM001.erase (by decide +kernel) (by decide +kernel)
  have a_wM002 := adm wM002.erase (by decide +kernel) (by decide +kernel)
  have a_wM003 := adm wM003.erase (by decide +kernel) (by decide +kernel)
  have a_wM004 := adm wM004.erase (by decide +kernel) (by decide +kernel)
  have a_wM005 := adm wM005.erase (by decide +kernel) (by decide +kernel)
  have a_wM006 := adm wM006.erase (by decide +kernel) (by decide +kernel)
  have a_wM007 := adm wM007.erase (by decide +kernel) (by decide +kernel)
  have a_wM008 := adm wM008.erase (by decide +kernel) (by decide +kernel)
  have a_wM009 := adm wM009.erase (by decide +kernel) (by decide +kernel)
  have a_wM010 := adm wM010.erase (by decide +kernel) (by decide +kernel)
  rw [step_m001.closedVal_eq hθ₀ hr ν a_wE17 a_wM001,
    step_m002.closedVal_eq hθ₀ hr ν a_wM001 a_wM002,
    step_m003.closedVal_eq hθ₀ hr ν a_wM002 a_wM003,
    step_m004.closedVal_eq hθ₀ hr ν a_wM003 a_wM004,
    step_m005.closedVal_eq hθ₀ hr ν a_wM004 a_wM005,
    step_m006.closedVal_eq hθ₀ hr ν a_wM005 a_wM006,
    step_m007.closedVal_eq hθ₀ hr ν a_wM006 a_wM007,
    step_m008.closedVal_eq hθ₀ hr ν a_wM007 a_wM008,
    step_m009.closedVal_eq hθ₀ hr ν a_wM008 a_wM009,
    step_m010.closedVal_eq hθ₀ hr ν a_wM009 a_wM010]


end Lightlike.TemperleyLieb.Clasp0145
