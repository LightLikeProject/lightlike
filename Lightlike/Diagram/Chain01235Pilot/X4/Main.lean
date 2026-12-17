import Lightlike.Diagram.Chain01235Pilot.X4.C0

/-! The chain of the 0-1-2-3-5 chain, pilot at 4 x the default budget: its first 23 moves composed: the closed value of its first word is the product of the recorded curl factors times that of its last word, at a root of unity, for every admissible colouring with colours at most `r - 2`. -/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

namespace Chain01235PilotX4

/-- The labels of a word with bands are bounded when the word is. -/
theorem labels_le {r : ℕ} {ν : ℕ → ℕ} {w : BWord ℕ} (hb : BWord.BoundFrom ν (r - 2) [] w)
    (hm : (BWord.bandsFrom [] w).isSome = true) : ∀ ℓ ∈ BWord.labelList w, ν ℓ ≤ r - 2 := by
  intro ℓ hℓ
  simp only [BWord.labelList, List.mem_flatMap] at hℓ
  obtain ⟨g, hg, hℓ⟩ := hℓ
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hm
  exact BWord.BoundFrom.labels_le hb hm g hg ℓ hℓ

/-- The word after a checked boundary is admissible and bounded when the word before it is. -/
theorem next_adm {r : ℕ} (ν : ℕ → ℕ) {w w' : BWord ℕ}
    (ha : BWord.AdmFrom ν [] w ∧ BWord.BoundFrom ν (r - 2) [] w) (hm : (BWord.bandsFrom [] w).isSome = true)
    (ho : okW (BWord.triPerm w) (BWord.labelList w) w' = true) :
    BWord.AdmFrom ν [] w' ∧ BWord.BoundFrom ν (r - 2) [] w' :=
  adm_bound_of_okW ν (r - 2) (BWord.triPerm_triOK ha.1) (labels_le ha.2 hm) ho

/-- **The chain of the 0-1-2-3-5 chain, pilot at 4 x the default budget: its first 23 moves**: the closed value of the first word is the product of the recorded curl factors times that of the last word, for every colouring under which the first word is admissible with colours at most `r - 2`. -/
theorem closedVal_chain {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : ℕ → ℕ)
    (ha0 : BWord.AdmFrom ν [] w0 ∧ BWord.BoundFrom ν (r - 2) [] w0) :
    closedVal (BWord.eval (aHalf θ₀) ν w0) =
      curlProd (aHalf θ₀) ν (cs0) * closedVal (BWord.eval (aHalf θ₀) ν w1) := by
  have e0 := closedVal_eq_of_checkP hθ₀ hr ν c0 ha0
  rw [BWord.erase_tagX] at e0
  rw [e0]
  simp only [curlProd_append, curlProd_nil, mul_one, one_mul, mul_assoc]

end Chain01235PilotX4

end Lightlike.TemperleyLieb
