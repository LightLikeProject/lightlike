import Lightlike.TuraevViro.Star33GlueRoot
import Lightlike.TuraevViro.Star33Schur

/-!
# The gluing at the root of unity with Schur discharged

`closedVal_net15jCut1_glue_root` and `closedVal_net15jCut3_glue_root` take the Schur hypothesis `hS` for the family of
words `X` in the cut. Since `X θ₀` is a word (`hX`), Schur holds for it on the channels within the level (`schur_hS`),
with the coefficient `schurCoef`. This gives the two gluings with only the word's membership and continuity left:
`closedVal_net15jCut1_glue_root_schur`, `closedVal_net15jCut3_glue_root_schur`.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- A channel within the level: its index is at most both legs, and its size is below the level. -/
lemma mem_filter_channel {a b r i : ℕ} (hi : i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2)) :
    i ≤ a ∧ i ≤ b ∧ a + b - i ≤ r - 2 := by
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  omega

/-- Schur on the channels within the level for a word at the root of unity, in the form taken by the gluing. -/
theorem schur_hS_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 3 ≤ r) (a b c d : ℕ)
    {X : Module.End ℂ (ModelSpace ℂ)} (hX : IsTLWord (qE θ₀) (a + b) (c + d) X) :
    ∀ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
      ∀ j ∈ (Finset.range (min c d + 1)).filter (fun j => c + d - j ≤ r - 2),
        Wop (qE θ₀) c d j * X * Vop (qE θ₀) a b i =
          if a + b - 2 * i = c + d - 2 * j then schurCoef (qE θ₀) a b c d X i • jwAt (qE θ₀) 0 (a + b - 2 * i)
          else 0 :=
  schur_hS (qE θ₀) (hθ₀.chebD_ne (n := 1) (by omega) (by omega)) a b c d _ _
    (fun i hi => ⟨(mem_filter_channel hi).1, (mem_filter_channel hi).2.1⟩)
    (fun j hj => ⟨(mem_filter_channel hj).1, (mem_filter_channel hj).2.1⟩)
    (fun i hi t ht => hθ₀.chebD_ne (by omega) (by have := mem_filter_channel hi; omega))
    (fun j hj t ht => hθ₀.chebD_ne (by omega) (by have := mem_filter_channel hj; omega)) hX

/-- **Gluing along the tetrahedron `1̂` at the root of unity, Schur discharged**: `closedVal_net15jCut1_glue_root` with
`x = schurCoef` and Schur from the word property of `X θ₀`. -/
theorem closedVal_net15jCut1_glue_root_schur {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {2, 3, 4}) (hb : 1 ≤ J {0, 2, 4}) (hc : 1 ≤ J {0, 3, 4}) (hd' : 1 ≤ J {0, 2, 3})
    {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3}) (X θ))
    (hXc : ∀ w, EntryCont (J {2, 3, 4} + J {0, 2, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w) X θ₀) :
    closedVal (net15jCut1 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) * X θ₀ * Qab (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}))) =
      ∑ i ∈ (Finset.range (min (J {2, 3, 4}) (J {0, 2, 4}) + 1)).filter (fun i => J {2, 3, 4} + J {0, 2, 4} - i ≤ r - 2), ∑ j ∈ (Finset.range (min (J {0, 3, 4}) (J {0, 2, 3}) + 1)).filter (fun j => J {0, 3, 4} + J {0, 2, 3} - j ≤ r - 2),
        if J {2, 3, 4} + J {0, 2, 4} - 2 * i = J {0, 3, 4} + J {0, 2, 3} - 2 * j then
          (kapRec (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j)⁻¹ * (kapRec (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)⁻¹ *
            schurCoef (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) (J {0, 3, 4}) (J {0, 2, 3}) (X θ₀) i *
            closedVal (net15jCut1 (aHalf θ₀) J I (Vop (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j * Wop (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)) else 0 := by
  have hr3 : 3 ≤ r := by have := hJ {2, 3, 4}; omega
  exact closedVal_net15jCut1_glue_root hθ₀ hr J I hJ hI hT ha hb hc hd' hX hXc _
    (schur_hS_root hθ₀ hr3 _ _ _ _ (hX θ₀))

/-- **Gluing along the tetrahedron `3̂` at the root of unity, Schur discharged**: `closedVal_net15jCut3_glue_root` with
`x = schurCoef` and Schur from the word property of `X θ₀`. -/
theorem closedVal_net15jCut3_glue_root_schur {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {1, 2, 4}) (hb : 1 ≤ J {0, 1, 4}) (hc : 1 ≤ J {0, 2, 4}) (hd' : 1 ≤ J {0, 1, 2})
    {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {0, 1, 4}) (J {0, 2, 4} + J {0, 1, 2}) (X θ))
    (hXc : ∀ w, EntryCont (J {1, 2, 4} + J {0, 1, 4} + w) (J {0, 2, 4} + J {0, 1, 2} + w) X θ₀) :
    closedVal (net15jCut3 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 2, 4}) (J {0, 1, 2}) * X θ₀ * Qab (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}))) =
      ∑ i ∈ (Finset.range (min (J {1, 2, 4}) (J {0, 1, 4}) + 1)).filter (fun i => J {1, 2, 4} + J {0, 1, 4} - i ≤ r - 2), ∑ j ∈ (Finset.range (min (J {0, 2, 4}) (J {0, 1, 2}) + 1)).filter (fun j => J {0, 2, 4} + J {0, 1, 2} - j ≤ r - 2),
        if J {1, 2, 4} + J {0, 1, 4} - 2 * i = J {0, 2, 4} + J {0, 1, 2} - 2 * j then
          (kapRec (qE θ₀) (J {0, 2, 4}) (J {0, 1, 2}) j)⁻¹ * (kapRec (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) i)⁻¹ *
            schurCoef (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) (J {0, 2, 4}) (J {0, 1, 2}) (X θ₀) i *
            closedVal (net15jCut3 (aHalf θ₀) J I (Vop (qE θ₀) (J {0, 2, 4}) (J {0, 1, 2}) j * Wop (qE θ₀) (J {1, 2, 4}) (J {0, 1, 4}) i)) else 0 := by
  have hr3 : 3 ≤ r := by have := hJ {1, 2, 4}; omega
  exact closedVal_net15jCut3_glue_root hθ₀ hr J I hJ hI hT ha hb hc hd' hX hXc _
    (schur_hS_root hθ₀ hr3 _ _ _ _ (hX θ₀))

end Lightlike.TV
