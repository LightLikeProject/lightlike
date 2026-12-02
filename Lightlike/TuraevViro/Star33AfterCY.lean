import Lightlike.TuraevViro.Star33AfterCYCore

/-!
# The local sum of the 3-3 star around `345` as a sum of glued hosts

**The local sum of the Crane–Yetter state sum around `345`** (after the move around `σ = 012`), for every colouring
of the star within the level, is the sum over the colours `x` of the third tetrahedron `2345` and `w` of the inner face
`345` of the loop value of `345`, the weight of `2345` and the gated glued host `01345` with the guests `02345` (crossings
inverted) and `12345` (flipped) in its slots, in reversed colourings at `q = e^{-iπ/r}` (`star33Sum_after`). For
`r ≥ 3` this is the core identity at each `x, w` (`star33After_core`); for `r = 2` every colour is `0`, the vertices
are `1` (`cyVertexLoc_zero`) and the glued word is the identity, so both sides are `1`; for `r ≤ 1` both sums are empty.
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- The colouring `c` with the third tetrahedron `2345` coloured `x` and the inner face `345` coloured `w`. -/
def star33Col1 (c : Finset (Fin 6) → ℕ) (x w : ℕ) : Finset (Fin 6) → ℕ :=
  Function.update (Function.update c {2, 3, 4, 5} x) {3, 4, 5} w

lemma star33Col4_eq (c : Finset (Fin 6) → ℕ) (x y z w : ℕ) :
    star33Col4 c x y z w = star33ColT (star33Col1 c x w) z y := by
  funext F
  simp only [star33Col4, star33ColT, star33Col1, Function.update_apply]
  split_ifs <;> simp_all (config := {decide := true})

lemma tetWeight_2345_colT (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) (z y : ℕ) :
    cyTetWeight r (star33ColT c₁ z y) {2, 3, 4, 5} = cyTetWeight r c₁ {2, 3, 4, 5} := by
  refine cyTetWeight_congr r fun f hf => ?_
  simp only [star33ColT, Function.update_apply]
  rw [if_neg, if_neg]
  · rintro rfl; exact absurd (hf (by decide : (1 : Fin 6) ∈ ({1, 3, 4, 5} : Finset (Fin 6)))) (by decide)
  · rintro rfl; exact absurd (hf (by decide : (0 : Fin 6) ∈ ({0, 3, 4, 5} : Finset (Fin 6)))) (by decide)

lemma star33Col1_345 (c : Finset (Fin 6) → ℕ) (x w : ℕ) : star33Col1 c x w {3, 4, 5} = w := by
  simp [star33Col1]

lemma star33Col1_le {r : ℕ} {c : Finset (Fin 6) → ℕ} (hc : ∀ F, c F ≤ r - 2) {x w : ℕ} (hx : x ≤ r - 2)
    (hw : w ≤ r - 2) : ∀ F, star33Col1 c x w F ≤ r - 2 := by
  intro F; simp only [star33Col1, Function.update_apply]; split_ifs
  · exact hw
  · exact hx
  · exact hc F

/-- The glued word at the zero colouring is the identity. -/
lemma star33AfterWord_zero (r : ℕ) : star33AfterWord r (fun _ => 0) = 1 := by
  simp [star33AfterWord, net15jCut34, net15jCutTop4, net15jCutMid4, net15jCutTop3Low, net15jCutBot3, nestCap, nestCup,
    bandCross_zero, Vop_zero, Wop_zero, sh_one, Qab, jwAt, jw, midX3Q, midX3, midBandOpRect, host3BotReflQ,
    host3TopReflQ, host3BotRefl, host3TopRefl, host3TopWord, host3BotWord, wordRefl, evalWordQ, evalWord, Gen.refl,
    Gen.evalQ, Gen.eval, bundleX, reflectOp_zero, star33RevJ, star33RevI, revJ, revI, locCol, locTet, host3Tail]

/-- **The local sum of the 3-3 star around `345`**, for every colouring within the level: the sum over the colours of
`2345` and `345` of the loop value of `345`, the weight of `2345` and the gated glued host `01345`. -/
theorem star33Sum_after (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2) :
    star33Sum r {3, 4, 5} 1 c =
      ∑ x ∈ range (r - 1), ∑ w ∈ range (r - 1),
        (tlDelta r w : ℂ) * (cyTetWeight r (star33Col1 c x w) {2, 3, 4, 5} : ℂ) *
          star33GAfter r (star33Col1 c x w) := by
  rw [star33Sum_345_unfold]
  refine sum_congr rfl fun x hx => ?_
  have hx' : x ≤ r - 2 := by simp only [mem_range] at hx; omega
  conv_lhs => arg 2; ext y; rw [sum_comm]
  rw [sum_comm]
  conv_lhs => arg 2; ext w; rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  have hw' : w ≤ r - 2 := by simp only [mem_range] at hw; omega
  simp only [star33Col4_eq, (colT_faces _ _ _).2.2.1, star33Col1_345, tetWeight_2345_colT]
  by_cases hr3 : 3 ≤ r
  · rw [← star33After_core hr3 _ (star33Col1_le hc hx' hw'), mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    ring
  · -- `r ≤ 2`: every colour is `0`
    have hr2 : r - 2 = 0 := by omega
    have hz : ∀ F, star33Col1 c x w F = 0 := fun F => by
      have := star33Col1_le hc hx' hw' F; omega
    have h0 : star33Col1 c x w = fun _ => 0 := funext hz
    have hrr : r - 1 ≤ 1 := by omega
    rw [h0]
    have hr : 2 ≤ r := by have := mem_range.mp hx; omega
    have hlt : r - 1 = 1 := by omega
    rw [hlt, sum_range_one, sum_range_one]
    have hcol : star33ColT (fun _ => 0) 0 0 = fun _ => 0 := by
      funext F; simp [star33ColT, Function.update_apply]
    have hJ : ∀ v : Fin 5 → Fin 6, locCol v (fun _ => 0) = fun _ => 0 := fun v => rfl
    have hI : ∀ v : Fin 5 → Fin 6, locTet v (fun _ => 0) = fun _ => 0 := fun v => rfl
    have hw0 : w = 0 := by omega
    subst hw0
    have hadm : star33AfterAdm r (fun _ => 0) := by
      have q : qAdm r 0 0 0 := by unfold qAdm Lightlike.Pentagon.Tri; omega
      exact ⟨⟨q, q, q, q, q, q⟩, ⟨q, q, q, q, q, q, q, q⟩, ⟨q, q, q, q, q, q, q, q⟩, ⟨0, q, q⟩, ⟨0, q, q⟩⟩
    have hT : ∀ t : Finset (Fin 6), cyTetWeight r (fun _ => 0) t = if #t = 4 then 1 else 0 := by
      intro t; unfold cyTetWeight
      split_ifs <;> simp [tlDelta_zero hr, tlTheta_zero hr]
    simp only [hcol, hJ, hI, cyVertexLoc_zero hr, map_one, star33GAfter, if_pos hadm, star33AfterWord_zero,
      closedVal_one, hT, tlDelta_zero hr]
    norm_num

end Lightlike.TV
