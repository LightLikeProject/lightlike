import Lightlike.Asymptotics.EPRL.EprlHighEdgeForms
import Lightlike.Asymptotics.EPRL.EprlHighLeg

open Matrix Finset

namespace Lightlike.Asymptotics.EPRL

open Lightlike.Spin4 Lightlike.SU2 Lightlike.SpinFoam Lightlike.Recoupling

/-- Every entry of the lowest Clebsch–Gordan embedding has norm at most one, since its columns are
unit vectors (`eprlMapLow_isometry`). -/
theorem norm_eprlMapLow_le {n m : ℕ} (h : m ≤ n) (p : Idx n m) (c : Fin (n - m + 1)) :
    ‖eprlMapLow n m p c‖ ≤ 1 := by
  have h1 := congrFun (congrFun (eprlMapLow_isometry h) c) c
  simp only [mul_apply, conjTranspose_apply, one_apply_eq] at h1
  have hs : ∑ q, ((‖eprlMapLow n m q c‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [RCLike.star_def, RCLike.conj_mul]
    norm_cast
  have hr : ∑ q, ‖eprlMapLow n m q c‖ ^ 2 = 1 := by exact_mod_cast hs
  have hle : ‖eprlMapLow n m p c‖ ^ 2 ≤ 1 :=
    hr ▸ Finset.single_le_sum (f := fun q => ‖eprlMapLow n m q c‖ ^ 2)
      (fun q _ => sq_nonneg _) (Finset.mem_univ p)
  nlinarith [norm_nonneg (eprlMapLow n m p c)]

/-- **The Clebsch–Gordan constant of the lowest component has norm at most one.** -/
theorem norm_c0Low_le {n m : ℕ} (h : m ≤ n) : ‖c0Low n m‖ ≤ 1 :=
  norm_eprlMapLow_le h _ _

end Lightlike.Asymptotics.EPRL
