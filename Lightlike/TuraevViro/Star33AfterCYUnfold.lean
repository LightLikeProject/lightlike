import Lightlike.TuraevViro.Star33AfterCYLabels

/-!
# The local sum of the 3-3 star around `345`, unfolded

The local sum `star33Sum r {3, 4, 5} 1 c` is the fourfold sum over the colours `x, y, z, w` of `2345, 1345, 0345, 345`
of the loop value of `345`, the weights of the three tetrahedra and the vertices of `12345`, `02345`, `01345`, the
middle one conjugated by the orientation `o33 1` (`star33Sum_345_unfold`).
-/

open Finset

namespace Lightlike.TV

/-- The colouring `c` with the faces `2345, 1345, 0345, 345` of the star coloured `x, y, z, w`. -/
def star33Col4 (c : Finset (Fin 6) → ℕ) (x y z w : ℕ) : Finset (Fin 6) → ℕ :=
  Function.update (Function.update (Function.update (Function.update c {2, 3, 4, 5} x) {1, 3, 4, 5} y)
    {0, 3, 4, 5} z) {3, 4, 5} w

lemma glueCol_star33 (c g : Finset (Fin 6) → ℕ) (x y z w : ℕ) :
    glueCol ∅ (insert {3, 4, 5} (insert {0, 3, 4, 5} (insert {1, 3, 4, 5} (insert {2, 3, 4, 5} ∅)))) c
        (Function.update (Function.update (Function.update (Function.update g {2, 3, 4, 5} x) {1, 3, 4, 5} y)
          {0, 3, 4, 5} z) {3, 4, 5} w) = star33Col4 c x y z w := by
  funext F
  simp only [glueCol, star33Col4, mem_insert, Finset.notMem_empty, or_false, Function.update_apply]
  split_ifs <;> simp_all

lemma starFaces_345_three :
    starFaces ({3, 4, 5} : Finset (Fin 6)) {3, 4, 5}ᶜ 3 = {{3, 4, 5}} := by decide

lemma starFaces_345_four :
    starFaces ({3, 4, 5} : Finset (Fin 6)) {3, 4, 5}ᶜ 4 = {{0, 3, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}} := by decide

lemma union_345 : ({3, 4, 5} : Finset (Fin 6)) ∪ {3, 4, 5}ᶜ = univ := union_compl _

/-- **The local sum of the 3-3 star around `345`, unfolded.** -/
theorem star33Sum_345_unfold (r : ℕ) (c : Finset (Fin 6) → ℕ) :
    star33Sum r {3, 4, 5} 1 c =
      ∑ x ∈ range (r - 1), ∑ y ∈ range (r - 1), ∑ z ∈ range (r - 1), ∑ w ∈ range (r - 1),
        (tlDelta r (star33Col4 c x y z w {3, 4, 5}) : ℂ) *
          ((cyTetWeight r (star33Col4 c x y z w) {0, 3, 4, 5} : ℂ) *
            ((cyTetWeight r (star33Col4 c x y z w) {1, 3, 4, 5} : ℂ) *
              (cyTetWeight r (star33Col4 c x y z w) {2, 3, 4, 5} : ℂ))) *
          (cyVertexLoc r (locCol v12345 (star33Col4 c x y z w)) (locTet v12345 (star33Col4 c x y z w)) *
            ((starRingEnd ℂ) (cyVertexLoc r (locCol v02345 (star33Col4 c x y z w))
              (locTet v02345 (star33Col4 c x y z w))) *
              cyVertexLoc r (locCol v01345 (star33Col4 c x y z w)) (locTet v01345 (star33Col4 c x y z w)))) := by
  have key := sum_pi_insert4_gen (M := ℂ) (S := ∅) (a := ({3, 4, 5} : Finset (Fin 6))) (b := {0, 3, 4, 5})
    (c := {1, 3, 4, 5}) (d := {2, 3, 4, 5}) (by decide) (by decide) (by decide) (Finset.notMem_empty _)
    (fun _ => range (r - 1)) (fun g => cyStarW r {3, 4, 5} {3, 4, 5}ᶜ (o33 1)
      (glueCol ∅ (insert {3, 4, 5} (insert {0, 3, 4, 5} (insert {1, 3, 4, 5} (insert {2, 3, 4, 5} ∅)))) c g))
  rw [star33Sum, cyStarLocal, starCol_345, key, pi_empty, sum_singleton]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  rw [glueCol_star33, cyStarW, starFaces_345_three, starFaces_345_four, union_345, compl_345, prod_singleton]
  rw [prod_insert (by decide), prod_insert (by decide), prod_singleton, prod_insert (by decide),
    prod_insert (by decide), prod_singleton]
  rw [o33_erase, o33_erase, o33_erase, cyVertexAt_erase, cyVertexAt_erase, cyVertexAt_erase,
    succAbove_zero_eq, succAbove_one_eq, succAbove_two_eq]
  norm_num

end Lightlike.TV
