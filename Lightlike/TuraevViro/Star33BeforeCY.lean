import Lightlike.TuraevViro.Star33BeforeCYTerms
import Lightlike.TuraevViro.Star33Cut01Colours
import Lightlike.TuraevViro.Star33AfterCY

/-!
# The local sum of the 3-3 star around `012` as a sum of glued hosts

**The local sum of the Crane–Yetter state sum around `012`** (before the move), for every colouring of the star
within the level, is the sum over the colours `x` of the third tetrahedron `0123` and `w` of the inner face `012` of the
loop value of `012`, the weight of `0123` and the gated glued host `01245` with the guests `01234` (flipped, in its
slot `0̂`) and `01235` (crossings inverted, in its slot `1̂`), in reversed colourings at `q = e^{-iπ/r}`
(`star33Sum_before`), in the orientation `o33 (-1)`. The gluing conventions are those under which the glued star
matches the Crane–Yetter vertices with no global conjugation (measured numerically: the reversed labels give `K = 1`,
the other seven conjugation patterns differ by about 2). In the orientation `o33 1`, the one of the star after the move
in `star33Sum_after`, all six 4-simplices of the boundary of the 5-simplex change orientation, so the local sum is the
complex conjugate (`star33Sum_conj`, `star33Sum_before_one`).
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {r : ℕ}

/-! ### The vertices as networks -/

theorem star33B_vertexA (hr : 2 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2) {z y : ℕ}
    (hz : z ≤ r - 2) (hy : y ≤ r - 2) :
    cyVertexLoc r (locCol v01245 (star33ColB c₁ z y)) (locTet v01245 (star33ColB c₁ z y)) =
      if Net15jQAdm r (locCol v01245 c₁) (Function.update (Function.update (locTet v01245 c₁) 4 y) 3 z) then
        closedVal (net15j (aHalf (-(Real.pi / r))) (revJ (locCol v01245 c₁))
          (Function.update (Function.update (revI (locTet v01245 c₁)) 0 y) 1 z) : Module.End ℂ (ModelSpace ℂ))
      else 0 := by
  rw [locTet_A_colB, cyVertexLoc_congr _ (locCol_colB v01245 injective_v01245 c₁ z y),
    cyVertexLoc_eq_ite hr (J := locCol v01245 c₁)
      (I := Function.update (Function.update (locTet v01245 c₁) 4 y) 3 z) (fun s => hc₁ _)
      (bound_update (bound_update (fun m => hc₁ _) hy) hz),
    revI_update_three, revI_update_four]

theorem star33B_vertexB (hr : 2 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2) {z : ℕ} (y : ℕ)
    (hz : z ≤ r - 2) :
    (starRingEnd ℂ) (cyVertexLoc r (locCol v01235 (star33ColB c₁ z y)) (locTet v01235 (star33ColB c₁ z y))) =
      if Net15jQAdm r (locCol v01235 c₁) (Function.update (locTet v01235 c₁) 3 z) then
        closedVal (net15j (aHalf (-(Real.pi / r)))⁻¹ (revJ (locCol v01235 c₁))
          (Function.update (revI (locTet v01235 c₁)) 1 z) : Module.End ℂ (ModelSpace ℂ))
      else 0 := by
  rw [locTet_B_colB, cyVertexLoc_congr _ (locCol_colB v01235 injective_v01235 c₁ z y),
    conj_cyVertexLoc_eq_ite hr (J := locCol v01235 c₁) (I := Function.update (locTet v01235 c₁) 3 z)
      (fun s => hc₁ _) (bound_update (fun m => hc₁ _) hz), revI_update_three]

theorem star33B_vertexC (hr : 2 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2) (z : ℕ) {y : ℕ}
    (hy : y ≤ r - 2) :
    cyVertexLoc r (locCol v01234 (star33ColB c₁ z y)) (locTet v01234 (star33ColB c₁ z y)) =
      if Net15jQAdm r (locCol v01234 c₁) (Function.update (locTet v01234 c₁) 3 y) then
        closedVal (net15j (aHalf (-(Real.pi / r))) (revJ (locCol v01234 c₁))
          (Function.update (revI (locTet v01234 c₁)) 1 y) : Module.End ℂ (ModelSpace ℂ))
      else 0 := by
  rw [locTet_C_colB, cyVertexLoc_congr _ (locCol_colB v01234 injective_v01234 c₁ z y),
    cyVertexLoc_eq_ite hr (J := locCol v01234 c₁) (I := Function.update (locTet v01234 c₁) 3 y)
      (fun s => hc₁ _) (bound_update (fun m => hc₁ _) hy), revI_update_three]

/-! ### The weights -/

lemma colB_faces (c₁ : Finset (Fin 6) → ℕ) (z y : ℕ) :
    star33ColB c₁ z y {0, 1, 2, 5} = z ∧ star33ColB c₁ z y {0, 1, 2, 4} = y ∧
    star33ColB c₁ z y {0, 1, 2} = c₁ {0, 1, 2} ∧ star33ColB c₁ z y {1, 2, 5} = c₁ {1, 2, 5} ∧
    star33ColB c₁ z y {0, 1, 5} = c₁ {0, 1, 5} ∧ star33ColB c₁ z y {0, 2, 5} = c₁ {0, 2, 5} ∧
    star33ColB c₁ z y {1, 2, 4} = c₁ {1, 2, 4} ∧ star33ColB c₁ z y {0, 1, 4} = c₁ {0, 1, 4} ∧
    star33ColB c₁ z y {0, 2, 4} = c₁ {0, 2, 4} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [star33ColB, Function.update_apply]

theorem star33B_weight1 (hr : 2 ≤ r) (c₁ : Finset (Fin 6) → ℕ) {z : ℕ} (y : ℕ) (hz : star33BSlot1 r c₁ z) :
    (cyTetWeight r (star33ColB c₁ z y) {0, 1, 2, 5} : ℂ) =
      deltaKL (qE (-(Real.pi / r))) z / (thetaKL (qE (-(Real.pi / r))) (c₁ {0, 1, 5}) (c₁ {1, 2, 5}) z *
        thetaKL (qE (-(Real.pi / r))) (c₁ {0, 1, 2}) (c₁ {0, 2, 5}) z) := by
  obtain ⟨f0, -, f012, f125, f015, f025, -, -, -⟩ := colB_faces c₁ z y
  rw [cyTetWeight_0125, f0, f012, f125, f015, f025, deltaKL_root_tl, thetaKL_root_tl hz.2, thetaKL_root_tl hz.1,
    tlTheta_rev3 r (c₁ {0, 1, 5}), tlTheta_rev3 r (c₁ {0, 1, 2})]
  push_cast
  rfl

theorem star33B_weight0 (hr : 2 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (z : ℕ) {y : ℕ} (hy : star33BSlot0 r c₁ y) :
    (cyTetWeight r (star33ColB c₁ z y) {0, 1, 2, 4} : ℂ) =
      deltaKL (qE (-(Real.pi / r))) y / (thetaKL (qE (-(Real.pi / r))) (c₁ {1, 2, 4}) (c₁ {0, 1, 4}) y *
        thetaKL (qE (-(Real.pi / r))) (c₁ {0, 2, 4}) (c₁ {0, 1, 2}) y) := by
  obtain ⟨-, f1, f012, -, -, -, f124, f014, f024⟩ := colB_faces c₁ z y
  rw [cyTetWeight_0124, f1, f012, f124, f014, f024, deltaKL_root_tl, thetaKL_root_tl hy.2, thetaKL_root_tl hy.1,
    tlTheta_cyc r y (c₁ {1, 2, 4}), tlTheta_cyc r y (c₁ {0, 2, 4})]
  push_cast
  rfl

/-! ### The gate and the glued word -/

/-- The colouring `c₁` of the star admits the glued host `01245`. -/
def star33BeforeAdm (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) : Prop :=
  Net15jQAdmOff34 r (locCol v01245 c₁) (locTet v01245 c₁) ∧ Net15jQAdmOff3 r (locCol v01235 c₁) (locTet v01235 c₁) ∧
    Net15jQAdmOff3 r (locCol v01234 c₁) (locTet v01234 c₁) ∧ (∃ z, star33BSlot1 r c₁ z) ∧ ∃ y, star33BSlot0 r c₁ y

/-- **The glued host `01245` before the move**, in reversed colourings at `q = e^{-iπ/r}`: the host `01245` cut at
`0̂` and `1̂` with the guest `01234` flipped in `0̂` and the guest `01235` with inverted crossings in `1̂`. -/
noncomputable def star33BeforeWord (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) : Module.End ℂ (ModelSpace ℂ) :=
  net15jCut01 (aHalf (-(Real.pi / r))) (revJ (locCol v01245 c₁)) (revI (locTet v01245 c₁))
    (Qab (qE (-(Real.pi / r))) (revJ (locCol v01245 c₁) {1, 2, 3}) (revJ (locCol v01245 c₁) {1, 3, 4}) *
      (reflectOp ℂ (revJ (locCol v01245 c₁) {1, 2, 3} + revJ (locCol v01245 c₁) {1, 3, 4}) *
        midX1Q (aHalf (-(Real.pi / r))) ((aHalf (-(Real.pi / r)) : ℂˣ) : ℂ) (revJ (locCol v01234 c₁))
          (revI (locTet v01234 c₁)) *
        reflectOp ℂ (revJ (locCol v01245 c₁) {1, 2, 4} + revJ (locCol v01245 c₁) {2, 3, 4})) *
      Qab (qE (-(Real.pi / r))) (revJ (locCol v01245 c₁) {1, 2, 4}) (revJ (locCol v01245 c₁) {2, 3, 4}))
    (Qab (qE (-(Real.pi / r))) (revJ (locCol v01245 c₁) {0, 3, 4}) (revJ (locCol v01245 c₁) {0, 2, 3}) *
      midX1Q (aHalf (-(Real.pi / r))) ((aHalf (-(Real.pi / r)) : ℂ))⁻¹ (revJ (locCol v01235 c₁))
        (revI (locTet v01235 c₁)) *
      Qab (qE (-(Real.pi / r))) (revJ (locCol v01245 c₁) {2, 3, 4}) (revJ (locCol v01245 c₁) {0, 2, 4}))

open Classical in
/-- **The closed glued host `01245`, gated**: the closed word when the colouring admits it (`star33BeforeAdm`), `0`
otherwise. The gate is there because off the admissible colourings the word is not a word of the model (its widths do
not match) while the Crane–Yetter terms vanish. -/
noncomputable def star33GBefore (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) : ℂ :=
  if star33BeforeAdm r c₁ then closedVal (star33BeforeWord r c₁) else 0

lemma midX1Q_update1 (a : ℂˣ) (c : ℂ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (x : ℕ) :
    midX1Q a c J (Function.update I 1 x) = midX1Q a c J I := rfl

lemma update_0101 (I : Fin 5 → ℕ) (a b c d : ℕ) :
    Function.update (Function.update (Function.update (Function.update I 0 a) 1 b) 0 c) 1 d =
      Function.update (Function.update I 0 c) 1 d := by
  funext m; simp only [Function.update_apply]; split_ifs <;> simp_all

set_option maxHeartbeats 800000 in
/-- **The local sum at fixed `012, 0123` is the gated glued host `01245`**, for `r ≥ 3`. -/
theorem star33Before_core (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2) :
    ∑ z ∈ range (r - 1), ∑ y ∈ range (r - 1),
      (cyTetWeight r (star33ColB c₁ z y) {0, 1, 2, 5} : ℂ) *
        ((cyTetWeight r (star33ColB c₁ z y) {0, 1, 2, 4} : ℂ) *
          (cyVertexLoc r (locCol v01245 (star33ColB c₁ z y)) (locTet v01245 (star33ColB c₁ z y)) *
            ((starRingEnd ℂ) (cyVertexLoc r (locCol v01235 (star33ColB c₁ z y))
              (locTet v01235 (star33ColB c₁ z y))) *
              cyVertexLoc r (locCol v01234 (star33ColB c₁ z y)) (locTet v01234 (star33ColB c₁ z y))))) =
      star33GBefore r c₁ := by
  have hr : 2 ≤ r := by omega
  unfold star33GBefore
  split_ifs with hA
  · obtain ⟨oA, oB, oC, ⟨z0, hz0⟩, ⟨y0, hy0⟩⟩ := hA
    have hz0' : z0 ≤ r - 2 := by have := hz0.1; unfold qAdm Lightlike.Pentagon.Tri at this; omega
    have hy0' : y0 ≤ r - 2 := by have := hy0.1; unfold qAdm Lightlike.Pentagon.Tri at this; omega
    have hNA : Net15jQAdm r (locCol v01245 c₁) (locTet v01245 (star33ColB c₁ z0 y0)) := by
      rw [locTet_A_colB]; exact (star33B_adm_A c₁ z0 y0).2 ⟨oA, hz0, hy0⟩
    have hNB : Net15jQAdm r (locCol v01235 c₁) (locTet v01235 (star33ColB c₁ z0 y0)) := by
      rw [locTet_B_colB]; exact (star33B_adm_B c₁ z0).2 ⟨oB, hz0⟩
    have hNC : Net15jQAdm r (locCol v01234 c₁) (locTet v01234 (star33ColB c₁ z0 y0)) := by
      rw [locTet_C_colB]; exact (star33B_adm_C c₁ y0).2 ⟨oC, hy0⟩
    have hIA : revI (locTet v01245 (star33ColB c₁ z0 y0)) =
        Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0 := by
      rw [locTet_A_colB, revI_update_three, revI_update_four]
    have hIB : revI (locTet v01235 (star33ColB c₁ z0 y0)) = Function.update (revI (locTet v01235 c₁)) 1 z0 := by
      rw [locTet_B_colB, revI_update_three]
    have hIC : revI (locTet v01234 (star33ColB c₁ z0 y0)) = Function.update (revI (locTet v01234 c₁)) 1 y0 := by
      rw [locTet_C_colB, revI_update_three]
    have hc₀ : ∀ F, star33ColB c₁ z0 y0 F ≤ r - 2 := by
      intro F; simp only [star33ColB, Function.update_apply]; split_ifs
      · exact hz0'
      · exact hy0'
      · exact hc₁ F
    obtain ⟨e₁, e₂, e₃, e₄, f₁, f₂, f₃, f₄⟩ := revJ_locCol_star33_shared c₁
    have key := closedVal_net15jCut01_glue_root_star_colours_gen (θ₀ := -(Real.pi / r)) (Or.inr rfl) hr3
      (revJ (locCol v01245 c₁)) (revI (locTet v01245 (star33ColB c₁ z0 y0))) (fun s => hc₁ _) (fun m => hc₀ _)
      (net15jAdmissible_of_qAdm (net15jQAdm_rev hNA))
      (revJ (locCol v01234 c₁)) (revI (locTet v01234 (star33ColB c₁ z0 y0))) (fun s => hc₁ _) (fun m => hc₀ _)
      (net15jAdmissible_of_qAdm (net15jQAdm_rev hNC)) e₁ e₂ e₃ e₄
      (revJ (locCol v01235 c₁)) (revI (locTet v01235 (star33ColB c₁ z0 y0))) (fun s => hc₁ _) (fun m => hc₀ _)
      (net15jAdmissible_of_qAdm (net15jQAdm_rev hNB)) f₁ f₂ f₃ f₄
    rw [hIA, hIB, hIC, net15jCut01_update, midX1Q_update1, midX1Q_update1] at key
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := facesB_revA c₁
    simp only [a1, a2, a3, a4, a5, a6, a7, update_0101, Function.update_idem] at key
    unfold star33BeforeWord
    simp only [a1, a2, a3, a4, a5, a6, a7]
    rw [key]
    refine sum_congr rfl fun z hz => ?_
    have hz' : z ≤ r - 2 := by simp only [mem_range] at hz; omega
    by_cases s1 : star33BSlot1 r c₁ z
    · have s1' := s1
      unfold star33BSlot1 at s1'
      rw [if_pos s1', mul_sum]
      refine sum_congr rfl fun y hy => ?_
      have hy' : y ≤ r - 2 := by simp only [mem_range] at hy; omega
      rw [star33B_vertexA hr c₁ hc₁ hz' hy', star33B_vertexB hr c₁ hc₁ y hz', star33B_vertexC hr c₁ hc₁ z hy',
        star33B_weight1 hr c₁ y s1, if_pos ((star33B_adm_B c₁ z).2 ⟨oB, s1⟩)]
      by_cases s0 : star33BSlot0 r c₁ y
      · have s0' := s0
        unfold star33BSlot0 at s0'
        rw [if_pos ((star33B_adm_C c₁ y).2 ⟨oC, s0⟩), if_pos ((star33B_adm_A c₁ z y).2 ⟨oA, s1, s0⟩),
          star33B_weight0 hr c₁ z s0, if_pos s0']
        ring
      · have s0' := s0
        unfold star33BSlot0 at s0'
        rw [if_neg (fun h => s0 ((star33B_adm_C c₁ y).1 h).2), if_neg s0']
        ring
    · have s1' := s1
      unfold star33BSlot1 at s1'
      rw [if_neg s1']
      refine sum_eq_zero fun y hy => ?_
      rw [star33B_vertexB hr c₁ hc₁ y hz', if_neg (fun h => s1 ((star33B_adm_B c₁ z).1 h).2)]
      ring
  · refine sum_eq_zero fun z hz => sum_eq_zero fun y hy => ?_
    have hz' : z ≤ r - 2 := by simp only [mem_range] at hz; omega
    have hy' : y ≤ r - 2 := by simp only [mem_range] at hy; omega
    rw [star33B_vertexA hr c₁ hc₁ hz' hy', star33B_vertexB hr c₁ hc₁ y hz', star33B_vertexC hr c₁ hc₁ z hy']
    by_cases hC : Net15jQAdm r (locCol v01234 c₁) (Function.update (locTet v01234 c₁) 3 y)
    · by_cases hB : Net15jQAdm r (locCol v01235 c₁) (Function.update (locTet v01235 c₁) 3 z)
      · by_cases hA' : Net15jQAdm r (locCol v01245 c₁)
            (Function.update (Function.update (locTet v01245 c₁) 4 y) 3 z)
        · exfalso
          obtain ⟨oA, s1, s0⟩ := (star33B_adm_A c₁ z y).1 hA'
          exact hA ⟨oA, ((star33B_adm_B c₁ z).1 hB).1, ((star33B_adm_C c₁ y).1 hC).1, ⟨z, s1⟩, ⟨y, s0⟩⟩
        · rw [if_neg hA']; ring
      · rw [if_neg hB]; ring
    · rw [if_neg hC]; ring

/-! ### The local sum -/

/-- The colouring `c` with the third tetrahedron `0123` coloured `x` and the inner face `012` coloured `w`. -/
def star33ColB1 (c : Finset (Fin 6) → ℕ) (x w : ℕ) : Finset (Fin 6) → ℕ :=
  Function.update (Function.update c {0, 1, 2, 3} x) {0, 1, 2} w

lemma star33ColB4_eq (c : Finset (Fin 6) → ℕ) (x y z w : ℕ) :
    star33ColB4 c x y z w = star33ColB (star33ColB1 c x w) z y := by
  funext F
  simp only [star33ColB4, star33ColB, star33ColB1, Function.update_apply]
  split_ifs <;> simp_all (config := {decide := true})

lemma tetWeight_0123_colB (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) (z y : ℕ) :
    cyTetWeight r (star33ColB c₁ z y) {0, 1, 2, 3} = cyTetWeight r c₁ {0, 1, 2, 3} := by
  refine cyTetWeight_congr r fun f hf => ?_
  simp only [star33ColB, Function.update_apply]
  rw [if_neg, if_neg]
  · rintro rfl; exact absurd (hf (by decide : (4 : Fin 6) ∈ ({0, 1, 2, 4} : Finset (Fin 6)))) (by decide)
  · rintro rfl; exact absurd (hf (by decide : (5 : Fin 6) ∈ ({0, 1, 2, 5} : Finset (Fin 6)))) (by decide)

lemma star33ColB1_012 (c : Finset (Fin 6) → ℕ) (x w : ℕ) : star33ColB1 c x w {0, 1, 2} = w := by
  simp [star33ColB1]

lemma star33ColB1_le {c : Finset (Fin 6) → ℕ} (hc : ∀ F, c F ≤ r - 2) {x w : ℕ} (hx : x ≤ r - 2)
    (hw : w ≤ r - 2) : ∀ F, star33ColB1 c x w F ≤ r - 2 := by
  intro F; simp only [star33ColB1, Function.update_apply]; split_ifs
  · exact hw
  · exact hx
  · exact hc F

/-- The glued word before the move at the zero colouring is the identity. -/
lemma star33BeforeWord_zero (r : ℕ) : star33BeforeWord r (fun _ => 0) = 1 := by
  simp [star33BeforeWord, net15jCut01, net15jCutTop01, net15jCutTop3Up, net15jCutBot0, nestCap, nestCup,
    bandCross_zero, Vop_zero, Wop_zero, sh_one, Qab, jwAt, jw, midX1Q, midBandOpRect, host1BotReflQ,
    host1TopReflQ, host1TopWord, host1BotWord, wordRefl, evalWordQ, Gen.refl, Gen.evalQ, bundleX, reflectOp_zero,
    revJ, revI, locCol, locTet]

/-- **The local sum of the 3-3 star around `012`**, in the orientation `o33 (-1)`, for every colouring within the
level: the sum over the colours of `0123` and `012` of the loop value of `012`, the weight of `0123` and the gated
glued host `01245`. -/
theorem star33Sum_before (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2) :
    star33Sum r {0, 1, 2} (-1) c =
      ∑ x ∈ range (r - 1), ∑ w ∈ range (r - 1),
        (tlDelta r w : ℂ) * (cyTetWeight r (star33ColB1 c x w) {0, 1, 2, 3} : ℂ) *
          star33GBefore r (star33ColB1 c x w) := by
  rw [star33Sum_012_unfold]
  refine sum_congr rfl fun x hx => ?_
  have hx' : x ≤ r - 2 := by simp only [mem_range] at hx; omega
  conv_lhs => arg 2; ext y; rw [sum_comm]
  rw [sum_comm]
  conv_lhs => arg 2; ext w; rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  have hw' : w ≤ r - 2 := by simp only [mem_range] at hw; omega
  simp only [star33ColB4_eq, (colB_faces _ _ _).2.2.1, star33ColB1_012, tetWeight_0123_colB]
  by_cases hr3 : 3 ≤ r
  · rw [← star33Before_core hr3 _ (star33ColB1_le hc hx' hw'), mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    ring
  · have hz : ∀ F, star33ColB1 c x w F = 0 := fun F => by
      have := star33ColB1_le hc hx' hw' F; omega
    have h0 : star33ColB1 c x w = fun _ => 0 := funext hz
    rw [h0]
    have hr : 2 ≤ r := by have := mem_range.mp hx; omega
    have hlt : r - 1 = 1 := by omega
    rw [hlt, sum_range_one, sum_range_one]
    have hcol : star33ColB (fun _ => 0) 0 0 = fun _ => 0 := by
      funext F; simp [star33ColB, Function.update_apply]
    have hJ : ∀ v : Fin 5 → Fin 6, locCol v (fun _ => 0) = fun _ => 0 := fun v => rfl
    have hI : ∀ v : Fin 5 → Fin 6, locTet v (fun _ => 0) = fun _ => 0 := fun v => rfl
    have hw0 : w = 0 := by omega
    subst hw0
    have hadm : star33BeforeAdm r (fun _ => 0) := by
      have q : qAdm r 0 0 0 := by unfold qAdm Lightlike.Pentagon.Tri; omega
      exact ⟨⟨q, q, q, q, q, q⟩, ⟨q, q, q, q, q, q, q, q⟩, ⟨q, q, q, q, q, q, q, q⟩, ⟨0, q, q⟩, ⟨0, q, q⟩⟩
    have hT : ∀ t : Finset (Fin 6), cyTetWeight r (fun _ => 0) t = if #t = 4 then 1 else 0 := by
      intro t; unfold cyTetWeight
      split_ifs <;> simp [tlDelta_zero hr, tlTheta_zero hr]
    simp only [hcol, hJ, hI, cyVertexLoc_zero hr, map_one, star33GBefore, if_pos hadm, star33BeforeWord_zero,
      closedVal_one, hT, tlDelta_zero hr]
    norm_num

/-! ### The other orientation -/

lemma o33_neg (s : Finset (Fin 6)) : o33 (-1) s = -o33 1 s := by simp [o33]

lemma o33_one_or (s : Finset (Fin 6)) : o33 1 s = 1 ∨ o33 1 s = -1 := by
  unfold o33
  simp only [Units.val_one, one_mul]
  induction (univ \ s) using Finset.induction_on with
  | empty => left; simp
  | insert a t ha ih =>
    rw [prod_insert ha]
    rcases ih with h | h <;> rcases neg_one_pow_eq_or ℤ (a : ℕ) with h' | h' <;> simp [h, h']

/-- In the opposite orientation the vertex is conjugated. -/
lemma cyVertexAt_o33_neg (r : ℕ) (col : Finset (Fin 6) → ℕ) (s : Finset (Fin 6)) :
    cyVertexAt r col s (o33 (-1) s) = (starRingEnd ℂ) (cyVertexAt r col s (o33 1 s)) := by
  rw [o33_neg]
  unfold cyVertexAt
  split_ifs with h0 h1 h2 h3 <;> simp_all
  rcases o33_one_or s with h | h <;> simp_all

/-- **The local sum of the 3-3 star in the orientation `o33 1` is the conjugate of the one in `o33 (-1)`**: every
4-simplex of the star changes orientation, and the face and tetrahedron weights are real. -/
theorem star33Sum_conj (r : ℕ) (S : Finset (Fin 6)) (c : Finset (Fin 6) → ℕ) :
    star33Sum r S 1 c = (starRingEnd ℂ) (star33Sum r S (-1) c) := by
  unfold star33Sum cyStarLocal cyStarW
  rw [map_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [map_mul, map_prod, Complex.conj_ofReal, cyVertexAt_o33_neg, Complex.conj_conj]

/-- **The local sum around `012` in the orientation `o33 1`**, the one of the star after the move: the conjugate of the
sum of glued hosts `01245`. -/
theorem star33Sum_before_one (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2) :
    star33Sum r {0, 1, 2} 1 c =
      (starRingEnd ℂ) (∑ x ∈ range (r - 1), ∑ w ∈ range (r - 1),
        (tlDelta r w : ℂ) * (cyTetWeight r (star33ColB1 c x w) {0, 1, 2, 3} : ℂ) *
          star33GBefore r (star33ColB1 c x w)) := by
  rw [star33Sum_conj, star33Sum_before r c hc]

end Lightlike.TV
