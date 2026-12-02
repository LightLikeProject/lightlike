import Lightlike.TuraevViro.Star33BeforeCY

/-!
# The local sum of the 2-4 star around `0123`, unfolded

Before the 2-4 move with core `σ = 0123` (`τ = 45`) the star has the one tetrahedron `0123` and the 4-simplices `01235`,
`01234`. The local sum `star33Sum r {0, 1, 2, 3} 1 c` (the local sum of `cyLocal_eq_star33Sum` for any core) is the
sum over the colour `x` of `0123` of its weight and the vertices of `01235` and `01234`, the second conjugated by the
orientation `o33 1` (`star24Sum_before_unfold`).
-/

open Finset

namespace Lightlike.TV

lemma starCol_0123 :
    starCol ({0, 1, 2, 3} : Finset (Fin 6)) {0, 1, 2, 3}ᶜ = insert {0, 1, 2, 3} ∅ := by
  decide

lemma compl_0123 : ({0, 1, 2, 3} : Finset (Fin 6))ᶜ = {4, 5} := by decide

lemma starFaces_0123_three : starFaces ({0, 1, 2, 3} : Finset (Fin 6)) {0, 1, 2, 3}ᶜ 3 = ∅ := by decide

lemma starFaces_0123_four : starFaces ({0, 1, 2, 3} : Finset (Fin 6)) {0, 1, 2, 3}ᶜ 4 = {{0, 1, 2, 3}} := by decide

/-- **The local sum of the 2-4 star around `0123`, unfolded.** -/
theorem star24Sum_before_unfold (r : ℕ) (c : Finset (Fin 6) → ℕ) :
    star33Sum r {0, 1, 2, 3} 1 c =
      ∑ x ∈ range (r - 1),
        (cyTetWeight r (Function.update c {0, 1, 2, 3} x) {0, 1, 2, 3} : ℂ) *
          (cyVertexLoc r (locCol v01235 (Function.update c {0, 1, 2, 3} x))
              (locTet v01235 (Function.update c {0, 1, 2, 3} x)) *
            (starRingEnd ℂ) (cyVertexLoc r (locCol v01234 (Function.update c {0, 1, 2, 3} x))
              (locTet v01234 (Function.update c {0, 1, 2, 3} x)))) := by
  have key := sum_pi_insert_gen (M := ℂ) (S := ∅) (a := ({0, 1, 2, 3} : Finset (Fin 6))) (Finset.notMem_empty _)
    (fun _ => range (r - 1)) (fun g => cyStarW r {0, 1, 2, 3} {0, 1, 2, 3}ᶜ (o33 1)
      (glueCol ∅ (insert {0, 1, 2, 3} ∅) c g))
  rw [star33Sum, cyStarLocal, starCol_0123, key, pi_empty, sum_singleton]
  refine sum_congr rfl fun x _ => ?_
  have hg : ∀ g, glueCol ∅ (insert {0, 1, 2, 3} ∅) c (Function.update g {0, 1, 2, 3} x) =
      Function.update c {0, 1, 2, 3} x := by
    intro g
    funext F
    simp only [glueCol, mem_insert, Finset.notMem_empty, or_false, Function.update_apply]
    split_ifs <;> simp_all
  rw [hg, cyStarW, starFaces_0123_three, starFaces_0123_four, union_compl_fin6, compl_0123, prod_empty,
    prod_singleton, prod_insert (by decide), prod_singleton]
  rw [o33_erase, o33_erase, cyVertexAt_erase, cyVertexAt_erase, succAbove_four_eq, succAbove_five_eq]
  norm_num

end Lightlike.TV
