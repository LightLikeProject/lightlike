import Lightlike.TuraevViro.Star33AfterCYTerms

/-!
# The local sum of the 3-3 star around `345` at fixed `345, 2345` as a glued host

For a colouring `c₁` of the star within the level, the sum over the colours `z` of `0345` and `y` of `1345` of their
weights and the three vertices is the closed glued host `01345` with the inverted guest `02345` and the flipped guest
`12345` in its slots, in reversed colourings at `q = e^{-iπ/r}` (`star33After_core`), when `c₁` admits some channel at
both slots and its vertices are admissible away from the slots (`star33AfterAdm`), and `0` otherwise: the gated closed
word `star33GAfter`.
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {r : ℕ}

/-! ### The three vertices as networks -/

lemma bound_update {r : ℕ} {L : Fin 5 → ℕ} (hL : ∀ m, L m ≤ r - 2) {k : Fin 5} {x : ℕ} (hx : x ≤ r - 2) :
    ∀ m, Function.update L k x m ≤ r - 2 := by
  intro m; rw [Function.update_apply]; split_ifs
  · exact hx
  · exact hL m

/-- The host `01345` at `star33ColT c₁ z y` is the reversed network with `I 3 = z`, `I 4 = y`, or `0`. -/
theorem star33_vertexA (hr : 2 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2) {z y : ℕ}
    (hz : z ≤ r - 2) (hy : y ≤ r - 2) :
    cyVertexLoc r (locCol v01345 (star33ColT c₁ z y)) (locTet v01345 (star33ColT c₁ z y)) =
      if Net15jQAdm r (locCol v01345 c₁) (Function.update (Function.update (locTet v01345 c₁) 0 y) 1 z) then
        closedVal (net15j (aHalf (-(Real.pi / r))) (star33RevJ v01345 c₁)
          (Function.update (Function.update (star33RevI v01345 c₁) 4 y) 3 z) : Module.End ℂ (ModelSpace ℂ))
      else 0 := by
  rw [locTet_A_colT, cyVertexLoc_congr _ (locCol_colT v01345 injective_v01345 c₁ z y),
    cyVertexLoc_eq_ite hr (J := locCol v01345 c₁)
      (I := Function.update (Function.update (locTet v01345 c₁) 0 y) 1 z) (fun s => hc₁ _)
      (bound_update (bound_update (fun m => hc₁ _) hy) hz),
    revI_update_one, revI_update_zero]
  rfl

/-- The guest `02345` at `star33ColT c₁ z y`, conjugated, is the reversed network with inverted crossings and
`I 3 = z`, or `0`. -/
theorem star33_vertexB (hr : 2 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2) {z : ℕ} (y : ℕ)
    (hz : z ≤ r - 2) :
    (starRingEnd ℂ) (cyVertexLoc r (locCol v02345 (star33ColT c₁ z y)) (locTet v02345 (star33ColT c₁ z y))) =
      if Net15jQAdm r (locCol v02345 c₁) (Function.update (locTet v02345 c₁) 1 z) then
        closedVal (net15j (aHalf (-(Real.pi / r)))⁻¹ (star33RevJ v02345 c₁)
          (Function.update (star33RevI v02345 c₁) 3 z) : Module.End ℂ (ModelSpace ℂ))
      else 0 := by
  rw [locTet_B_colT, cyVertexLoc_congr _ (locCol_colT v02345 injective_v02345 c₁ z y),
    conj_cyVertexLoc_eq_ite hr (J := locCol v02345 c₁) (I := Function.update (locTet v02345 c₁) 1 z)
      (fun s => hc₁ _) (bound_update (fun m => hc₁ _) hz), revI_update_one]
  rfl

/-- The guest `12345` at `star33ColT c₁ z y` is the reversed network with `I 3 = y`, or `0`. -/
theorem star33_vertexC (hr : 2 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2) (z : ℕ) {y : ℕ}
    (hy : y ≤ r - 2) :
    cyVertexLoc r (locCol v12345 (star33ColT c₁ z y)) (locTet v12345 (star33ColT c₁ z y)) =
      if Net15jQAdm r (locCol v12345 c₁) (Function.update (locTet v12345 c₁) 1 y) then
        closedVal (net15j (aHalf (-(Real.pi / r))) (star33RevJ v12345 c₁)
          (Function.update (star33RevI v12345 c₁) 3 y) : Module.End ℂ (ModelSpace ℂ))
      else 0 := by
  rw [locTet_C_colT, cyVertexLoc_congr _ (locCol_colT v12345 injective_v12345 c₁ z y),
    cyVertexLoc_eq_ite hr (J := locCol v12345 c₁) (I := Function.update (locTet v12345 c₁) 1 y)
      (fun s => hc₁ _) (bound_update (fun m => hc₁ _) hy), revI_update_one]
  rfl

/-! ### The weights of the two glued tetrahedra -/

lemma tlTheta_rev3 (r x y z : ℕ) : tlTheta r z y x = tlTheta r x y z :=
  (tlTheta_swap12 r y z x).trans ((tlTheta_swap23 r y x z).trans (tlTheta_swap12 r x y z))

lemma tlTheta_cyc (r y a b : ℕ) : tlTheta r y a b = tlTheta r a b y :=
  (tlTheta_swap12 r a y b).trans (tlTheta_swap23 r a b y)

lemma colT_faces (c₁ : Finset (Fin 6) → ℕ) (z y : ℕ) :
    star33ColT c₁ z y {0, 3, 4, 5} = z ∧ star33ColT c₁ z y {1, 3, 4, 5} = y ∧
    star33ColT c₁ z y {3, 4, 5} = c₁ {3, 4, 5} ∧ star33ColT c₁ z y {0, 3, 5} = c₁ {0, 3, 5} ∧
    star33ColT c₁ z y {0, 4, 5} = c₁ {0, 4, 5} ∧ star33ColT c₁ z y {0, 3, 4} = c₁ {0, 3, 4} ∧
    star33ColT c₁ z y {1, 3, 5} = c₁ {1, 3, 5} ∧ star33ColT c₁ z y {1, 4, 5} = c₁ {1, 4, 5} ∧
    star33ColT c₁ z y {1, 3, 4} = c₁ {1, 3, 4} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [star33ColT, Function.update_apply]

/-- The weight of `0345` at an admissible colour is the weight of the gluing in the slot of `3̂`. -/
theorem star33_weight3 (hr : 2 ≤ r) (c₁ : Finset (Fin 6) → ℕ) {z : ℕ} (y : ℕ) (hz : star33Slot3 r c₁ z) :
    (cyTetWeight r (star33ColT c₁ z y) {0, 3, 4, 5} : ℂ) =
      deltaKL (qE (-(Real.pi / r))) z / (thetaKL (qE (-(Real.pi / r))) (c₁ {0, 3, 5}) (c₁ {3, 4, 5}) z *
        thetaKL (qE (-(Real.pi / r))) (c₁ {0, 3, 4}) (c₁ {0, 4, 5}) z) := by
  obtain ⟨f0, -, f3, f035, f045, f034, -, -, -⟩ := colT_faces c₁ z y
  rw [cyTetWeight_0345, f0, f3, f035, f045, f034, deltaKL_root_tl, thetaKL_root_tl hz.2, thetaKL_root_tl hz.1,
    tlTheta_rev3 r (c₁ {0, 3, 5}), tlTheta_rev3 r (c₁ {0, 3, 4})]
  push_cast
  rfl

/-- The weight of `1345` at an admissible colour is the weight of the gluing in the slot of `4̂`. -/
theorem star33_weight4 (hr : 2 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (z : ℕ) {y : ℕ} (hy : star33Slot4 r c₁ y) :
    (cyTetWeight r (star33ColT c₁ z y) {1, 3, 4, 5} : ℂ) =
      deltaKL (qE (-(Real.pi / r))) y / (thetaKL (qE (-(Real.pi / r))) (c₁ {3, 4, 5}) (c₁ {1, 3, 5}) y *
        thetaKL (qE (-(Real.pi / r))) (c₁ {1, 4, 5}) (c₁ {1, 3, 4}) y) := by
  obtain ⟨-, f1, f3, -, -, -, f135, f145, f134⟩ := colT_faces c₁ z y
  rw [cyTetWeight_1345, f1, f3, f135, f145, f134, deltaKL_root_tl, thetaKL_root_tl hy.2, thetaKL_root_tl hy.1,
    tlTheta_cyc r y (c₁ {3, 4, 5}), tlTheta_cyc r y (c₁ {1, 4, 5})]
  push_cast
  rfl

/-! ### The gate and the glued word -/

/-- The colouring `c₁` of the star admits the glued host: the three vertices are admissible away from the slots, and
each slot has an admissible channel. -/
def star33AfterAdm (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) : Prop :=
  Net15jQAdmOff01 r (locCol v01345 c₁) (locTet v01345 c₁) ∧ Net15jQAdmOff1 r (locCol v02345 c₁) (locTet v02345 c₁) ∧
    Net15jQAdmOff1 r (locCol v12345 c₁) (locTet v12345 c₁) ∧ (∃ z, star33Slot3 r c₁ z) ∧ ∃ y, star33Slot4 r c₁ y

/-- **The glued host `01345` after the move**, in reversed colourings at `q = e^{-iπ/r}`: the host `01345` cut at
`3̂` and `4̂` with the guest `02345` (crossings inverted) and the guest `12345` (flipped) in its slots. -/
noncomputable def star33AfterWord (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) : Module.End ℂ (ModelSpace ℂ) :=
  net15jCut34 (aHalf (-(Real.pi / r))) (star33RevJ v01345 c₁) (star33RevI v01345 c₁)
    (Qab (qE (-(Real.pi / r))) (star33RevJ v01345 c₁ {0, 2, 4}) (star33RevJ v01345 c₁ {0, 1, 2}) *
      midX3Q (aHalf (-(Real.pi / r))) ((aHalf (-(Real.pi / r)) : ℂ))⁻¹ (star33RevJ v02345 c₁)
        (star33RevI v02345 c₁) *
      Qab (qE (-(Real.pi / r))) (star33RevJ v01345 c₁ {1, 2, 4}) (star33RevJ v01345 c₁ {0, 1, 4}))
    (Qab (qE (-(Real.pi / r))) (star33RevJ v01345 c₁ {0, 1, 2}) (star33RevJ v01345 c₁ {0, 2, 3}) *
      (reflectOp ℂ (star33RevJ v01345 c₁ {0, 1, 2} + star33RevJ v01345 c₁ {0, 2, 3}) *
        midX3 (aHalf (-(Real.pi / r))) (star33RevJ v12345 c₁) (star33RevI v12345 c₁) *
        reflectOp ℂ (star33RevJ v01345 c₁ {0, 1, 3} + star33RevJ v01345 c₁ {1, 2, 3})) *
      Qab (qE (-(Real.pi / r))) (star33RevJ v01345 c₁ {0, 1, 3}) (star33RevJ v01345 c₁ {1, 2, 3}))

open Classical in
/-- **The closed glued host `01345`, gated**: the closed word when the colouring admits it (`star33AfterAdm`), `0`
otherwise. The gate is there because off the admissible colourings the word is not a word of the model (its widths do
not match) while the Crane–Yetter terms vanish. -/
noncomputable def star33GAfter (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) : ℂ :=
  if star33AfterAdm r c₁ then closedVal (star33AfterWord r c₁) else 0

lemma net15jCut34_update34 (a : ℂˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (x y : ℕ)
    (X Y : Module.End ℂ (ModelSpace ℂ)) :
    net15jCut34 a J (Function.update (Function.update I 4 y) 3 x) X Y = net15jCut34 a J I X Y := rfl

lemma midX3Q_update3 (a : ℂˣ) (c : ℂ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (x : ℕ) :
    midX3Q a c J (Function.update I 3 x) = midX3Q a c J I := rfl

lemma midX3_update3 (a : ℂˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (x : ℕ) :
    midX3 a J (Function.update I 3 x) = (midX3 a J I : Module.End ℂ (ModelSpace ℂ)) := rfl

lemma update_4334 (I : Fin 5 → ℕ) (a b c d : ℕ) :
    Function.update (Function.update (Function.update (Function.update I 4 a) 3 b) 4 c) 3 d =
      Function.update (Function.update I 4 c) 3 d := by
  funext m; simp only [Function.update_apply]; split_ifs <;> simp_all

/-! ### The core identity -/

set_option maxHeartbeats 800000 in
/-- **The local sum at fixed `345, 2345` is the gated glued host**: for `r ≥ 3` and a colouring within the level, the
sum over the colours of `0345` and `1345` of their weights and the three vertices is `star33GAfter`. -/
theorem star33After_core (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2) :
    ∑ z ∈ range (r - 1), ∑ y ∈ range (r - 1),
      (cyTetWeight r (star33ColT c₁ z y) {0, 3, 4, 5} : ℂ) *
        ((cyTetWeight r (star33ColT c₁ z y) {1, 3, 4, 5} : ℂ) *
          (cyVertexLoc r (locCol v12345 (star33ColT c₁ z y)) (locTet v12345 (star33ColT c₁ z y)) *
            ((starRingEnd ℂ) (cyVertexLoc r (locCol v02345 (star33ColT c₁ z y))
              (locTet v02345 (star33ColT c₁ z y))) *
              cyVertexLoc r (locCol v01345 (star33ColT c₁ z y)) (locTet v01345 (star33ColT c₁ z y))))) =
      star33GAfter r c₁ := by
  have hr : 2 ≤ r := by omega
  unfold star33GAfter
  split_ifs with hA
  · obtain ⟨oA, oB, oC, ⟨z0, hz0⟩, ⟨y0, hy0⟩⟩ := hA
    have hz0' : z0 ≤ r - 2 := by have := hz0.1; unfold qAdm Lightlike.Pentagon.Tri at this; omega
    have hy0' : y0 ≤ r - 2 := by have := hy0.1; unfold qAdm Lightlike.Pentagon.Tri at this; omega
    have hNA : Net15jQAdm r (locCol v01345 c₁) (locTet v01345 (star33ColT c₁ z0 y0)) := by
      rw [locTet_A_colT]; exact (star33_adm_A c₁ z0 y0).2 ⟨oA, hz0, hy0⟩
    have hNB : Net15jQAdm r (locCol v02345 c₁) (locTet v02345 (star33ColT c₁ z0 y0)) := by
      rw [locTet_B_colT]; exact (star33_adm_B c₁ z0).2 ⟨oB, hz0⟩
    have hNC : Net15jQAdm r (locCol v12345 c₁) (locTet v12345 (star33ColT c₁ z0 y0)) := by
      rw [locTet_C_colT]; exact (star33_adm_C c₁ y0).2 ⟨oC, hy0⟩
    have hIA : star33RevI v01345 (star33ColT c₁ z0 y0) =
        Function.update (Function.update (star33RevI v01345 c₁) 4 y0) 3 z0 := by
      simp only [star33RevI, locTet_A_colT, revI_update_one, revI_update_zero]
    have hIB : star33RevI v02345 (star33ColT c₁ z0 y0) = Function.update (star33RevI v02345 c₁) 3 z0 := by
      simp only [star33RevI, locTet_B_colT, revI_update_one]
    have hIC : star33RevI v12345 (star33ColT c₁ z0 y0) = Function.update (star33RevI v12345 c₁) 3 y0 := by
      simp only [star33RevI, locTet_C_colT, revI_update_one]
    have hc₀ : ∀ F, star33ColT c₁ z0 y0 F ≤ r - 2 := by
      intro F; simp only [star33ColT, Function.update_apply]; split_ifs
      · exact hz0'
      · exact hy0'
      · exact hc₁ F
    obtain ⟨b₁, b₂, b₃, b₄, l₁, l₂, l₃, l₄⟩ := star33RevJ_legs c₁
    have key := closedVal_net15jCut34_glue2_invflip_colours_gen (θ₀ := -(Real.pi / r)) (Or.inr rfl) hr3
      (star33RevJ v01345 c₁) (star33RevI v01345 (star33ColT c₁ z0 y0)) (fun s => hc₁ _) (fun m => hc₀ _)
      (net15jAdmissible_of_qAdm (net15jQAdm_rev hNA))
      (star33RevJ v02345 c₁) (star33RevI v02345 (star33ColT c₁ z0 y0)) (fun s => hc₁ _) (fun m => hc₀ _)
      (net15jAdmissible_of_qAdm (net15jQAdm_rev hNB)) b₁ b₂ b₃ b₄
      (star33RevJ v12345 c₁) (star33RevI v12345 (star33ColT c₁ z0 y0)) (fun s => hc₁ _) (fun m => hc₀ _)
      (net15jAdmissible_of_qAdm (net15jQAdm_rev hNC)) l₁ l₂ l₃ l₄
    rw [hIA, hIB, hIC, net15jCut34_update34, midX3Q_update3, midX3_update3] at key
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := faces_revA c₁
    simp only [a1, a2, a3, a4, a5, a6, a7, update_4334, Function.update_idem] at key
    unfold star33AfterWord
    simp only [a1, a2, a3, a4, a5, a6, a7]
    rw [key]
    refine sum_congr rfl fun z hz => ?_
    have hz' : z ≤ r - 2 := by simp only [mem_range] at hz; omega
    by_cases s3 : star33Slot3 r c₁ z
    · have s3' := s3
      unfold star33Slot3 at s3'
      rw [if_pos s3', mul_sum]
      refine sum_congr rfl fun y hy => ?_
      have hy' : y ≤ r - 2 := by simp only [mem_range] at hy; omega
      rw [star33_vertexA hr c₁ hc₁ hz' hy', star33_vertexB hr c₁ hc₁ y hz', star33_vertexC hr c₁ hc₁ z hy',
        star33_weight3 hr c₁ y s3, if_pos ((star33_adm_B c₁ z).2 ⟨oB, s3⟩)]
      by_cases s4 : star33Slot4 r c₁ y
      · have s4' := s4
        unfold star33Slot4 at s4'
        rw [if_pos ((star33_adm_C c₁ y).2 ⟨oC, s4⟩), if_pos ((star33_adm_A c₁ z y).2 ⟨oA, s3, s4⟩),
          star33_weight4 hr c₁ z s4, if_pos s4']
        ring
      · have s4' := s4
        unfold star33Slot4 at s4'
        rw [if_neg (fun h => s4 ((star33_adm_C c₁ y).1 h).2), if_neg s4']
        ring
    · have s3' := s3
      unfold star33Slot3 at s3'
      rw [if_neg s3']
      refine sum_eq_zero fun y hy => ?_
      rw [star33_vertexB hr c₁ hc₁ y hz', if_neg (fun h => s3 ((star33_adm_B c₁ z).1 h).2)]
      ring
  · refine sum_eq_zero fun z hz => sum_eq_zero fun y hy => ?_
    have hz' : z ≤ r - 2 := by simp only [mem_range] at hz; omega
    have hy' : y ≤ r - 2 := by simp only [mem_range] at hy; omega
    rw [star33_vertexA hr c₁ hc₁ hz' hy', star33_vertexB hr c₁ hc₁ y hz', star33_vertexC hr c₁ hc₁ z hy']
    by_cases hC : Net15jQAdm r (locCol v12345 c₁) (Function.update (locTet v12345 c₁) 1 y)
    · by_cases hB : Net15jQAdm r (locCol v02345 c₁) (Function.update (locTet v02345 c₁) 1 z)
      · by_cases hA' : Net15jQAdm r (locCol v01345 c₁)
            (Function.update (Function.update (locTet v01345 c₁) 0 y) 1 z)
        · exfalso
          obtain ⟨oA, s3, s4⟩ := (star33_adm_A c₁ z y).1 hA'
          exact hA ⟨oA, ((star33_adm_B c₁ z).1 hB).1, ((star33_adm_C c₁ y).1 hC).1, ⟨z, s3⟩, ⟨y, s4⟩⟩
        · rw [if_neg hA']; ring
      · rw [if_neg hB]; ring
    · rw [if_neg hC]; ring

end Lightlike.TV
