import Lightlike.TuraevViro.Star33BeforeCYLabels
import Lightlike.TuraevViro.Star33AfterCYCore

/-!
# The local sum of the 3-3 star around `012`, unfolded, and its terms

The local sum `star33Sum r {0, 1, 2} (-1) c` is the fourfold sum over the colours `x, y, z, w` of `0123, 0124, 0125,
012` of the loop value of `012`, the weights of the three tetrahedra and the vertices of `01245`, `01235`, `01234`, the
middle one conjugated by the orientation `o33 (-1)` (`star33Sum_012_unfold`). At `star33ColB c₁ z y` (`0125`
coloured `z`, `0124` coloured `y`) the vertices are the networks of the glued host `01245` in reversed colourings, or
`0` (`star33B_vertexA`, `star33B_vertexB`, `star33B_vertexC`), and their admissibility is a part away from `0125, 0124`
and the admissibility of `z` and `y` at the slots (`star33B_adm_A`, `star33B_adm_B`, `star33B_adm_C`).
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {r : ℕ}

/-- The colouring `c` with the faces `0123, 0124, 0125, 012` of the star coloured `x, y, z, w`. -/
def star33ColB4 (c : Finset (Fin 6) → ℕ) (x y z w : ℕ) : Finset (Fin 6) → ℕ :=
  Function.update (Function.update (Function.update (Function.update c {0, 1, 2, 3} x) {0, 1, 2, 4} y)
    {0, 1, 2, 5} z) {0, 1, 2} w

lemma glueCol_star33B (c g : Finset (Fin 6) → ℕ) (x y z w : ℕ) :
    glueCol ∅ (insert {0, 1, 2} (insert {0, 1, 2, 5} (insert {0, 1, 2, 4} (insert {0, 1, 2, 3} ∅)))) c
        (Function.update (Function.update (Function.update (Function.update g {0, 1, 2, 3} x) {0, 1, 2, 4} y)
          {0, 1, 2, 5} z) {0, 1, 2} w) = star33ColB4 c x y z w := by
  funext F
  simp only [glueCol, star33ColB4, mem_insert, Finset.notMem_empty, or_false, Function.update_apply]
  split_ifs <;> simp_all

lemma starFaces_012_three :
    starFaces ({0, 1, 2} : Finset (Fin 6)) {0, 1, 2}ᶜ 3 = {{0, 1, 2}} := by decide

lemma starFaces_012_four :
    starFaces ({0, 1, 2} : Finset (Fin 6)) {0, 1, 2}ᶜ 4 = {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}} := by decide

lemma union_012 : ({0, 1, 2} : Finset (Fin 6)) ∪ {0, 1, 2}ᶜ = univ := union_compl _

/-- **The local sum of the 3-3 star around `012`, unfolded.** -/
theorem star33Sum_012_unfold (r : ℕ) (c : Finset (Fin 6) → ℕ) :
    star33Sum r {0, 1, 2} (-1) c =
      ∑ x ∈ range (r - 1), ∑ y ∈ range (r - 1), ∑ z ∈ range (r - 1), ∑ w ∈ range (r - 1),
        (tlDelta r (star33ColB4 c x y z w {0, 1, 2}) : ℂ) *
          ((cyTetWeight r (star33ColB4 c x y z w) {0, 1, 2, 3} : ℂ) *
            ((cyTetWeight r (star33ColB4 c x y z w) {0, 1, 2, 4} : ℂ) *
              (cyTetWeight r (star33ColB4 c x y z w) {0, 1, 2, 5} : ℂ))) *
          (cyVertexLoc r (locCol v01245 (star33ColB4 c x y z w)) (locTet v01245 (star33ColB4 c x y z w)) *
            ((starRingEnd ℂ) (cyVertexLoc r (locCol v01235 (star33ColB4 c x y z w))
              (locTet v01235 (star33ColB4 c x y z w))) *
              cyVertexLoc r (locCol v01234 (star33ColB4 c x y z w)) (locTet v01234 (star33ColB4 c x y z w)))) := by
  have key := sum_pi_insert4_gen (M := ℂ) (S := ∅) (a := ({0, 1, 2} : Finset (Fin 6))) (b := {0, 1, 2, 5})
    (c := {0, 1, 2, 4}) (d := {0, 1, 2, 3}) (by decide) (by decide) (by decide) (Finset.notMem_empty _)
    (fun _ => range (r - 1)) (fun g => cyStarW r {0, 1, 2} {0, 1, 2}ᶜ (o33 (-1))
      (glueCol ∅ (insert {0, 1, 2} (insert {0, 1, 2, 5} (insert {0, 1, 2, 4} (insert {0, 1, 2, 3} ∅)))) c g))
  rw [star33Sum, cyStarLocal, starCol_012, key, pi_empty, sum_singleton]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  rw [glueCol_star33B, cyStarW, starFaces_012_three, starFaces_012_four, union_012, compl_012, prod_singleton]
  rw [prod_insert (by decide), prod_insert (by decide), prod_singleton, prod_insert (by decide),
    prod_insert (by decide), prod_singleton]
  rw [o33_erase, o33_erase, o33_erase, cyVertexAt_erase, cyVertexAt_erase, cyVertexAt_erase,
    succAbove_three_eq, succAbove_four_eq, succAbove_five_eq]
  norm_num

/-! ### The terms -/

/-- The colouring `c₁` with `0125` coloured `z` and `0124` coloured `y`. -/
def star33ColB (c₁ : Finset (Fin 6) → ℕ) (z y : ℕ) : Finset (Fin 6) → ℕ :=
  Function.update (Function.update c₁ {0, 1, 2, 4} y) {0, 1, 2, 5} z

/-- `z` is admissible at the slot of `0125`: with the faces `012, 025` and `015, 125`. -/
def star33BSlot1 (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) (z : ℕ) : Prop :=
  qAdm r (c₁ {0, 1, 2}) (c₁ {0, 2, 5}) z ∧ qAdm r (c₁ {0, 1, 5}) (c₁ {1, 2, 5}) z

/-- `y` is admissible at the slot of `0124`: with the faces `024, 012` and `124, 014`. -/
def star33BSlot0 (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) (y : ℕ) : Prop :=
  qAdm r (c₁ {0, 2, 4}) (c₁ {0, 1, 2}) y ∧ qAdm r (c₁ {1, 2, 4}) (c₁ {0, 1, 4}) y

instance (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) (z : ℕ) : Decidable (star33BSlot1 r c₁ z) := by
  unfold star33BSlot1; infer_instance

instance (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) (y : ℕ) : Decidable (star33BSlot0 r c₁ y) := by
  unfold star33BSlot0; infer_instance

lemma injective_v01245 : Function.Injective v01245 := by decide
lemma injective_v01235 : Function.Injective v01235 := by decide
lemma injective_v01234 : Function.Injective v01234 := by decide

lemma locCol_colB (v : Fin 5 → Fin 6) (hv : Function.Injective v) (c₁ : Finset (Fin 6) → ℕ) (z y : ℕ)
    (F : Finset (Fin 5)) (hF : #F = 3) : locCol v (star33ColB c₁ z y) F = locCol v c₁ F := by
  rw [star33ColB, locCol_update_tet v hv _ (by decide) _ F hF, locCol_update_tet v hv _ (by decide) _ F hF]

lemma locTet_A_colB (c₁ : Finset (Fin 6) → ℕ) (z y : ℕ) :
    locTet v01245 (star33ColB c₁ z y) = Function.update (Function.update (locTet v01245 c₁) 4 y) 3 z := by
  rw [star33ColB, locTet_01245_0125, locTet_01245_0124]

lemma locTet_B_colB (c₁ : Finset (Fin 6) → ℕ) (z y : ℕ) :
    locTet v01235 (star33ColB c₁ z y) = Function.update (locTet v01235 c₁) 3 z := by
  rw [star33ColB, locTet_01235_0125, locTet_01235_0124]

lemma locTet_C_colB (c₁ : Finset (Fin 6) → ℕ) (z y : ℕ) :
    locTet v01234 (star33ColB c₁ z y) = Function.update (locTet v01234 c₁) 3 y := by
  rw [star33ColB, locTet_01234_0125, locTet_01234_0124]

lemma facesB_A (c : Finset (Fin 6) → ℕ) :
    locCol v01245 c {1, 2, 4} = c {1, 2, 5} ∧ locCol v01245 c {0, 1, 4} = c {0, 1, 5} ∧
    locCol v01245 c {0, 2, 4} = c {0, 2, 5} ∧ locCol v01245 c {0, 1, 2} = c {0, 1, 2} ∧
    locCol v01245 c {0, 1, 3} = c {0, 1, 4} ∧ locCol v01245 c {1, 2, 3} = c {1, 2, 4} ∧
    locCol v01245 c {0, 2, 3} = c {0, 2, 4} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [locCol] <;> congr 1

lemma facesB_B (c : Finset (Fin 6) → ℕ) :
    locCol v01235 c {1, 2, 4} = c {1, 2, 5} ∧ locCol v01235 c {0, 1, 4} = c {0, 1, 5} ∧
    locCol v01235 c {0, 2, 4} = c {0, 2, 5} ∧ locCol v01235 c {0, 1, 2} = c {0, 1, 2} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [locCol] <;> congr 1

lemma facesB_C (c : Finset (Fin 6) → ℕ) :
    locCol v01234 c {1, 2, 4} = c {1, 2, 4} ∧ locCol v01234 c {0, 1, 4} = c {0, 1, 4} ∧
    locCol v01234 c {0, 2, 4} = c {0, 2, 4} ∧ locCol v01234 c {0, 1, 2} = c {0, 1, 2} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [locCol] <;> congr 1

lemma facesB_revA (c : Finset (Fin 6) → ℕ) :
    revJ (locCol v01245 c) {2, 3, 4} = c {0, 1, 2} ∧ revJ (locCol v01245 c) {0, 2, 4} = c {0, 2, 5} ∧
    revJ (locCol v01245 c) {0, 3, 4} = c {0, 1, 5} ∧ revJ (locCol v01245 c) {0, 2, 3} = c {1, 2, 5} ∧
    revJ (locCol v01245 c) {1, 2, 4} = c {0, 2, 4} ∧ revJ (locCol v01245 c) {1, 2, 3} = c {1, 2, 4} ∧
    revJ (locCol v01245 c) {1, 3, 4} = c {0, 1, 4} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [revJ, locCol] <;> congr 1 <;> decide

/-- The host `01245`: a part away from `0125, 0124`, and the two slots. -/
theorem star33B_adm_A (c₁ : Finset (Fin 6) → ℕ) (z y : ℕ) :
    Net15jQAdm r (locCol v01245 c₁) (Function.update (Function.update (locTet v01245 c₁) 4 y) 3 z) ↔
      Net15jQAdmOff34 r (locCol v01245 c₁) (locTet v01245 c₁) ∧ star33BSlot1 r c₁ z ∧ star33BSlot0 r c₁ y := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := facesB_A c₁
  rw [net15jQAdm_iff_off34, net15jQAdmOff34_update]
  simp only [Function.update_self, Function.update_of_ne (show (4 : Fin 5) ≠ 3 by decide), a1, a2, a3, a4, a5,
    a6, a7, star33BSlot1, star33BSlot0]
  constructor
  · rintro ⟨h0, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨h0, ⟨qAdm_swap.mp h2, qAdm_swap.mp h1⟩, ⟨qAdm_swap.mp h4, qAdm_swap.mp h3⟩⟩
  · rintro ⟨h0, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨h0, ⟨qAdm_swap.mp h2, qAdm_swap.mp h1⟩, qAdm_swap.mp h4, qAdm_swap.mp h3⟩

/-- The guest `01235`: a part away from `0125`, and the slot of `0125`. -/
theorem star33B_adm_B (c₁ : Finset (Fin 6) → ℕ) (z : ℕ) :
    Net15jQAdm r (locCol v01235 c₁) (Function.update (locTet v01235 c₁) 3 z) ↔
      Net15jQAdmOff3 r (locCol v01235 c₁) (locTet v01235 c₁) ∧ star33BSlot1 r c₁ z := by
  obtain ⟨b1, b2, b3, b4⟩ := facesB_B c₁
  rw [net15jQAdm_iff_off3, net15jQAdmOff3_update]
  simp only [Function.update_self, b1, b2, b3, b4, star33BSlot1]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, qAdm_swap.mp h2, qAdm_swap.mp h1⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, qAdm_swap.mp h2, qAdm_swap.mp h1⟩

/-- The guest `01234`: a part away from `0124`, and the slot of `0124`. -/
theorem star33B_adm_C (c₁ : Finset (Fin 6) → ℕ) (y : ℕ) :
    Net15jQAdm r (locCol v01234 c₁) (Function.update (locTet v01234 c₁) 3 y) ↔
      Net15jQAdmOff3 r (locCol v01234 c₁) (locTet v01234 c₁) ∧ star33BSlot0 r c₁ y := by
  obtain ⟨c1, c2, c3, c4⟩ := facesB_C c₁
  rw [net15jQAdm_iff_off3, net15jQAdmOff3_update]
  simp only [Function.update_self, c1, c2, c3, c4, star33BSlot0]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h2, h1⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h2, h1⟩

end Lightlike.TV
