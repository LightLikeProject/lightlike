import Mathlib
import Lightlike.TuraevViro.CraneYetterSubFourFlat
import Lightlike.TuraevViro.CraneYetterBd7Coord

/-!
# The cone colourings of `∂Δ⁵` on `Fin 7` by integer codes

As `CraneYetterSubFourFlat` for `sub7`: a code `n < 2¹⁰` gives the datum `gamB n` on the ten triangles of `bd7` through
`0`, and the colours of the cone colouring `coneColB (gamB n)` on the twenty triangles and fifteen tetrahedra of `bd7`
are explicit bit expressions, so that the weight data of the cone colouring are integer functions of `n`. The file is
machine-generated from the face lists of `bd7`; every lemma in it is an ordinary proof checked by Lean.
-/

open Finset Lightlike.FourD

namespace Lightlike.TV

/-- The ten triangles of `bd7` through `0`, in the order of the binary digits of a code. -/
def triB0L : List (Finset (Fin 7)) := [({0, 1, 2} : Finset (Fin 7)), ({0, 1, 3} : Finset (Fin 7)), ({0, 1, 4} : Finset (Fin 7)), ({0, 1, 5} : Finset (Fin 7)), ({0, 2, 3} : Finset (Fin 7)), ({0, 2, 4} : Finset (Fin 7)), ({0, 2, 5} : Finset (Fin 7)), ({0, 3, 4} : Finset (Fin 7)), ({0, 3, 5} : Finset (Fin 7)), ({0, 4, 5} : Finset (Fin 7))]

/-- The position of a triangle through `0` in `triB0L`. -/
def idxB (f : Finset (Fin 7)) : ℕ := triB0L.idxOf f

/-- The datum of the code `n` on the triangles through `0`. -/
def jcodeB (n : ℕ) : ∀ f ∈ triB0, ℕ := fun f _ => bt n (idxB f)

/-- The datum of the code `n`, extended by `0`. -/
def gamB (n : ℕ) : Finset (Fin 7) → ℕ := Lightlike.PR.extS triB0 (jcodeB n)

lemma gamB_at (n : ℕ) {f : Finset (Fin 7)} (hf : f ∈ triB0) : gamB n f = bt n (idxB f) := by
  unfold gamB; rw [extS_of_mem_gen _ hf]; rfl

lemma gamB_t012 (n : ℕ) : gamB n ({0, 1, 2} : Finset (Fin 7)) = bt n 0 := by
  rw [gamB_at n (f := ({0, 1, 2} : Finset (Fin 7))) (by decide +kernel), show idxB ({0, 1, 2} : Finset (Fin 7)) = 0 by decide +kernel]

lemma gamB_t013 (n : ℕ) : gamB n ({0, 1, 3} : Finset (Fin 7)) = bt n 1 := by
  rw [gamB_at n (f := ({0, 1, 3} : Finset (Fin 7))) (by decide +kernel), show idxB ({0, 1, 3} : Finset (Fin 7)) = 1 by decide +kernel]

lemma gamB_t014 (n : ℕ) : gamB n ({0, 1, 4} : Finset (Fin 7)) = bt n 2 := by
  rw [gamB_at n (f := ({0, 1, 4} : Finset (Fin 7))) (by decide +kernel), show idxB ({0, 1, 4} : Finset (Fin 7)) = 2 by decide +kernel]

lemma gamB_t015 (n : ℕ) : gamB n ({0, 1, 5} : Finset (Fin 7)) = bt n 3 := by
  rw [gamB_at n (f := ({0, 1, 5} : Finset (Fin 7))) (by decide +kernel), show idxB ({0, 1, 5} : Finset (Fin 7)) = 3 by decide +kernel]

lemma gamB_t023 (n : ℕ) : gamB n ({0, 2, 3} : Finset (Fin 7)) = bt n 4 := by
  rw [gamB_at n (f := ({0, 2, 3} : Finset (Fin 7))) (by decide +kernel), show idxB ({0, 2, 3} : Finset (Fin 7)) = 4 by decide +kernel]

lemma gamB_t024 (n : ℕ) : gamB n ({0, 2, 4} : Finset (Fin 7)) = bt n 5 := by
  rw [gamB_at n (f := ({0, 2, 4} : Finset (Fin 7))) (by decide +kernel), show idxB ({0, 2, 4} : Finset (Fin 7)) = 5 by decide +kernel]

lemma gamB_t025 (n : ℕ) : gamB n ({0, 2, 5} : Finset (Fin 7)) = bt n 6 := by
  rw [gamB_at n (f := ({0, 2, 5} : Finset (Fin 7))) (by decide +kernel), show idxB ({0, 2, 5} : Finset (Fin 7)) = 6 by decide +kernel]

lemma gamB_t034 (n : ℕ) : gamB n ({0, 3, 4} : Finset (Fin 7)) = bt n 7 := by
  rw [gamB_at n (f := ({0, 3, 4} : Finset (Fin 7))) (by decide +kernel), show idxB ({0, 3, 4} : Finset (Fin 7)) = 7 by decide +kernel]

lemma gamB_t035 (n : ℕ) : gamB n ({0, 3, 5} : Finset (Fin 7)) = bt n 8 := by
  rw [gamB_at n (f := ({0, 3, 5} : Finset (Fin 7))) (by decide +kernel), show idxB ({0, 3, 5} : Finset (Fin 7)) = 8 by decide +kernel]

lemma gamB_t045 (n : ℕ) : gamB n ({0, 4, 5} : Finset (Fin 7)) = bt n 9 := by
  rw [gamB_at n (f := ({0, 4, 5} : Finset (Fin 7))) (by decide +kernel), show idxB ({0, 4, 5} : Finset (Fin 7)) = 9 by decide +kernel]

lemma triColB_t012 (n : ℕ) : triCol7 (gamB n) ({0, 1, 2} : Finset (Fin 7)) = bt n 0 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 1, 2} : Finset (Fin 7)) by decide), gamB_t012]

lemma coneColB_t012 (n : ℕ) : coneColB (gamB n) ({0, 1, 2} : Finset (Fin 7)) = bt n 0 := by
  unfold coneColB
  rw [ite_eq_left (show #({0, 1, 2} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 1, 2} : Finset (Fin 7)) by decide), triColB_t012]

lemma triColB_t013 (n : ℕ) : triCol7 (gamB n) ({0, 1, 3} : Finset (Fin 7)) = bt n 1 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 1, 3} : Finset (Fin 7)) by decide), gamB_t013]

lemma coneColB_t013 (n : ℕ) : coneColB (gamB n) ({0, 1, 3} : Finset (Fin 7)) = bt n 1 := by
  unfold coneColB
  rw [ite_eq_left (show #({0, 1, 3} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 1, 3} : Finset (Fin 7)) by decide), triColB_t013]

lemma triColB_t014 (n : ℕ) : triCol7 (gamB n) ({0, 1, 4} : Finset (Fin 7)) = bt n 2 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 1, 4} : Finset (Fin 7)) by decide), gamB_t014]

lemma coneColB_t014 (n : ℕ) : coneColB (gamB n) ({0, 1, 4} : Finset (Fin 7)) = bt n 2 := by
  unfold coneColB
  rw [ite_eq_left (show #({0, 1, 4} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 1, 4} : Finset (Fin 7)) by decide), triColB_t014]

lemma triColB_t015 (n : ℕ) : triCol7 (gamB n) ({0, 1, 5} : Finset (Fin 7)) = bt n 3 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 1, 5} : Finset (Fin 7)) by decide), gamB_t015]

lemma coneColB_t015 (n : ℕ) : coneColB (gamB n) ({0, 1, 5} : Finset (Fin 7)) = bt n 3 := by
  unfold coneColB
  rw [ite_eq_left (show #({0, 1, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 1, 5} : Finset (Fin 7)) by decide), triColB_t015]

lemma triColB_t023 (n : ℕ) : triCol7 (gamB n) ({0, 2, 3} : Finset (Fin 7)) = bt n 4 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 2, 3} : Finset (Fin 7)) by decide), gamB_t023]

lemma coneColB_t023 (n : ℕ) : coneColB (gamB n) ({0, 2, 3} : Finset (Fin 7)) = bt n 4 := by
  unfold coneColB
  rw [ite_eq_left (show #({0, 2, 3} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 2, 3} : Finset (Fin 7)) by decide), triColB_t023]

lemma triColB_t024 (n : ℕ) : triCol7 (gamB n) ({0, 2, 4} : Finset (Fin 7)) = bt n 5 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 2, 4} : Finset (Fin 7)) by decide), gamB_t024]

lemma coneColB_t024 (n : ℕ) : coneColB (gamB n) ({0, 2, 4} : Finset (Fin 7)) = bt n 5 := by
  unfold coneColB
  rw [ite_eq_left (show #({0, 2, 4} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 2, 4} : Finset (Fin 7)) by decide), triColB_t024]

lemma triColB_t025 (n : ℕ) : triCol7 (gamB n) ({0, 2, 5} : Finset (Fin 7)) = bt n 6 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 2, 5} : Finset (Fin 7)) by decide), gamB_t025]

lemma coneColB_t025 (n : ℕ) : coneColB (gamB n) ({0, 2, 5} : Finset (Fin 7)) = bt n 6 := by
  unfold coneColB
  rw [ite_eq_left (show #({0, 2, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 2, 5} : Finset (Fin 7)) by decide), triColB_t025]

lemma triColB_t034 (n : ℕ) : triCol7 (gamB n) ({0, 3, 4} : Finset (Fin 7)) = bt n 7 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 3, 4} : Finset (Fin 7)) by decide), gamB_t034]

lemma coneColB_t034 (n : ℕ) : coneColB (gamB n) ({0, 3, 4} : Finset (Fin 7)) = bt n 7 := by
  unfold coneColB
  rw [ite_eq_left (show #({0, 3, 4} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 3, 4} : Finset (Fin 7)) by decide), triColB_t034]

lemma triColB_t035 (n : ℕ) : triCol7 (gamB n) ({0, 3, 5} : Finset (Fin 7)) = bt n 8 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 3, 5} : Finset (Fin 7)) by decide), gamB_t035]

lemma coneColB_t035 (n : ℕ) : coneColB (gamB n) ({0, 3, 5} : Finset (Fin 7)) = bt n 8 := by
  unfold coneColB
  rw [ite_eq_left (show #({0, 3, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 3, 5} : Finset (Fin 7)) by decide), triColB_t035]

lemma triColB_t045 (n : ℕ) : triCol7 (gamB n) ({0, 4, 5} : Finset (Fin 7)) = bt n 9 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 4, 5} : Finset (Fin 7)) by decide), gamB_t045]

lemma coneColB_t045 (n : ℕ) : coneColB (gamB n) ({0, 4, 5} : Finset (Fin 7)) = bt n 9 := by
  unfold coneColB
  rw [ite_eq_left (show #({0, 4, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 4, 5} : Finset (Fin 7)) by decide), triColB_t045]

lemma triColB_t123 (n : ℕ) : triCol7 (gamB n) ({1, 2, 3} : Finset (Fin 7)) = (bt n 4 + (bt n 1 + bt n 0)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({1, 2, 3} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (1 : Fin 7) ∉ ({2, 3} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (2 : Fin 7) ∉ ({3} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({1, 2, 3} : Finset (Fin 7)).erase 1) = ({0, 2, 3} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 2, 3} : Finset (Fin 7)).erase 2) = ({0, 1, 3} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 2, 3} : Finset (Fin 7)).erase 3) = ({0, 1, 2} : Finset (Fin 7)) by decide +kernel,
    gamB_t023, gamB_t013, gamB_t012]

lemma coneColB_t123 (n : ℕ) : coneColB (gamB n) ({1, 2, 3} : Finset (Fin 7)) = (bt n 4 + (bt n 1 + bt n 0)) % 2 := by
  unfold coneColB
  rw [ite_eq_left (show #({1, 2, 3} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({1, 2, 3} : Finset (Fin 7)) by decide), triColB_t123]

lemma triColB_t124 (n : ℕ) : triCol7 (gamB n) ({1, 2, 4} : Finset (Fin 7)) = (bt n 5 + (bt n 2 + bt n 0)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({1, 2, 4} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (1 : Fin 7) ∉ ({2, 4} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (2 : Fin 7) ∉ ({4} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({1, 2, 4} : Finset (Fin 7)).erase 1) = ({0, 2, 4} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 2, 4} : Finset (Fin 7)).erase 2) = ({0, 1, 4} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 2, 4} : Finset (Fin 7)).erase 4) = ({0, 1, 2} : Finset (Fin 7)) by decide +kernel,
    gamB_t024, gamB_t014, gamB_t012]

lemma coneColB_t124 (n : ℕ) : coneColB (gamB n) ({1, 2, 4} : Finset (Fin 7)) = (bt n 5 + (bt n 2 + bt n 0)) % 2 := by
  unfold coneColB
  rw [ite_eq_left (show #({1, 2, 4} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({1, 2, 4} : Finset (Fin 7)) by decide), triColB_t124]

lemma triColB_t125 (n : ℕ) : triCol7 (gamB n) ({1, 2, 5} : Finset (Fin 7)) = (bt n 6 + (bt n 3 + bt n 0)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({1, 2, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (1 : Fin 7) ∉ ({2, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (2 : Fin 7) ∉ ({5} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({1, 2, 5} : Finset (Fin 7)).erase 1) = ({0, 2, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 2, 5} : Finset (Fin 7)).erase 2) = ({0, 1, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 2, 5} : Finset (Fin 7)).erase 5) = ({0, 1, 2} : Finset (Fin 7)) by decide +kernel,
    gamB_t025, gamB_t015, gamB_t012]

lemma coneColB_t125 (n : ℕ) : coneColB (gamB n) ({1, 2, 5} : Finset (Fin 7)) = (bt n 6 + (bt n 3 + bt n 0)) % 2 := by
  unfold coneColB
  rw [ite_eq_left (show #({1, 2, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({1, 2, 5} : Finset (Fin 7)) by decide), triColB_t125]

lemma triColB_t134 (n : ℕ) : triCol7 (gamB n) ({1, 3, 4} : Finset (Fin 7)) = (bt n 7 + (bt n 2 + bt n 1)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({1, 3, 4} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (1 : Fin 7) ∉ ({3, 4} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (3 : Fin 7) ∉ ({4} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({1, 3, 4} : Finset (Fin 7)).erase 1) = ({0, 3, 4} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 3, 4} : Finset (Fin 7)).erase 3) = ({0, 1, 4} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 3, 4} : Finset (Fin 7)).erase 4) = ({0, 1, 3} : Finset (Fin 7)) by decide +kernel,
    gamB_t034, gamB_t014, gamB_t013]

lemma coneColB_t134 (n : ℕ) : coneColB (gamB n) ({1, 3, 4} : Finset (Fin 7)) = (bt n 7 + (bt n 2 + bt n 1)) % 2 := by
  unfold coneColB
  rw [ite_eq_left (show #({1, 3, 4} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({1, 3, 4} : Finset (Fin 7)) by decide), triColB_t134]

lemma triColB_t135 (n : ℕ) : triCol7 (gamB n) ({1, 3, 5} : Finset (Fin 7)) = (bt n 8 + (bt n 3 + bt n 1)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({1, 3, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (1 : Fin 7) ∉ ({3, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (3 : Fin 7) ∉ ({5} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({1, 3, 5} : Finset (Fin 7)).erase 1) = ({0, 3, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 3, 5} : Finset (Fin 7)).erase 3) = ({0, 1, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 3, 5} : Finset (Fin 7)).erase 5) = ({0, 1, 3} : Finset (Fin 7)) by decide +kernel,
    gamB_t035, gamB_t015, gamB_t013]

lemma coneColB_t135 (n : ℕ) : coneColB (gamB n) ({1, 3, 5} : Finset (Fin 7)) = (bt n 8 + (bt n 3 + bt n 1)) % 2 := by
  unfold coneColB
  rw [ite_eq_left (show #({1, 3, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({1, 3, 5} : Finset (Fin 7)) by decide), triColB_t135]

lemma triColB_t145 (n : ℕ) : triCol7 (gamB n) ({1, 4, 5} : Finset (Fin 7)) = (bt n 9 + (bt n 3 + bt n 2)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({1, 4, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (1 : Fin 7) ∉ ({4, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (4 : Fin 7) ∉ ({5} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({1, 4, 5} : Finset (Fin 7)).erase 1) = ({0, 4, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 4, 5} : Finset (Fin 7)).erase 4) = ({0, 1, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 4, 5} : Finset (Fin 7)).erase 5) = ({0, 1, 4} : Finset (Fin 7)) by decide +kernel,
    gamB_t045, gamB_t015, gamB_t014]

lemma coneColB_t145 (n : ℕ) : coneColB (gamB n) ({1, 4, 5} : Finset (Fin 7)) = (bt n 9 + (bt n 3 + bt n 2)) % 2 := by
  unfold coneColB
  rw [ite_eq_left (show #({1, 4, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({1, 4, 5} : Finset (Fin 7)) by decide), triColB_t145]

lemma triColB_t234 (n : ℕ) : triCol7 (gamB n) ({2, 3, 4} : Finset (Fin 7)) = (bt n 7 + (bt n 5 + bt n 4)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({2, 3, 4} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (2 : Fin 7) ∉ ({3, 4} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (3 : Fin 7) ∉ ({4} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({2, 3, 4} : Finset (Fin 7)).erase 2) = ({0, 3, 4} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({2, 3, 4} : Finset (Fin 7)).erase 3) = ({0, 2, 4} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({2, 3, 4} : Finset (Fin 7)).erase 4) = ({0, 2, 3} : Finset (Fin 7)) by decide +kernel,
    gamB_t034, gamB_t024, gamB_t023]

lemma coneColB_t234 (n : ℕ) : coneColB (gamB n) ({2, 3, 4} : Finset (Fin 7)) = (bt n 7 + (bt n 5 + bt n 4)) % 2 := by
  unfold coneColB
  rw [ite_eq_left (show #({2, 3, 4} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({2, 3, 4} : Finset (Fin 7)) by decide), triColB_t234]

lemma triColB_t235 (n : ℕ) : triCol7 (gamB n) ({2, 3, 5} : Finset (Fin 7)) = (bt n 8 + (bt n 6 + bt n 4)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({2, 3, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (2 : Fin 7) ∉ ({3, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (3 : Fin 7) ∉ ({5} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({2, 3, 5} : Finset (Fin 7)).erase 2) = ({0, 3, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({2, 3, 5} : Finset (Fin 7)).erase 3) = ({0, 2, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({2, 3, 5} : Finset (Fin 7)).erase 5) = ({0, 2, 3} : Finset (Fin 7)) by decide +kernel,
    gamB_t035, gamB_t025, gamB_t023]

lemma coneColB_t235 (n : ℕ) : coneColB (gamB n) ({2, 3, 5} : Finset (Fin 7)) = (bt n 8 + (bt n 6 + bt n 4)) % 2 := by
  unfold coneColB
  rw [ite_eq_left (show #({2, 3, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({2, 3, 5} : Finset (Fin 7)) by decide), triColB_t235]

lemma triColB_t245 (n : ℕ) : triCol7 (gamB n) ({2, 4, 5} : Finset (Fin 7)) = (bt n 9 + (bt n 6 + bt n 5)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({2, 4, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (2 : Fin 7) ∉ ({4, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (4 : Fin 7) ∉ ({5} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({2, 4, 5} : Finset (Fin 7)).erase 2) = ({0, 4, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({2, 4, 5} : Finset (Fin 7)).erase 4) = ({0, 2, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({2, 4, 5} : Finset (Fin 7)).erase 5) = ({0, 2, 4} : Finset (Fin 7)) by decide +kernel,
    gamB_t045, gamB_t025, gamB_t024]

lemma coneColB_t245 (n : ℕ) : coneColB (gamB n) ({2, 4, 5} : Finset (Fin 7)) = (bt n 9 + (bt n 6 + bt n 5)) % 2 := by
  unfold coneColB
  rw [ite_eq_left (show #({2, 4, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({2, 4, 5} : Finset (Fin 7)) by decide), triColB_t245]

lemma triColB_t345 (n : ℕ) : triCol7 (gamB n) ({3, 4, 5} : Finset (Fin 7)) = (bt n 9 + (bt n 8 + bt n 7)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({3, 4, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (3 : Fin 7) ∉ ({4, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (4 : Fin 7) ∉ ({5} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({3, 4, 5} : Finset (Fin 7)).erase 3) = ({0, 4, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({3, 4, 5} : Finset (Fin 7)).erase 4) = ({0, 3, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({3, 4, 5} : Finset (Fin 7)).erase 5) = ({0, 3, 4} : Finset (Fin 7)) by decide +kernel,
    gamB_t045, gamB_t035, gamB_t034]

lemma coneColB_t345 (n : ℕ) : coneColB (gamB n) ({3, 4, 5} : Finset (Fin 7)) = (bt n 9 + (bt n 8 + bt n 7)) % 2 := by
  unfold coneColB
  rw [ite_eq_left (show #({3, 4, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({3, 4, 5} : Finset (Fin 7)) by decide), triColB_t345]

lemma erase_selB_T0123 : ({0, 1, 2, 3} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 3} : Finset (Fin 7)) 0) = ({1, 2, 3} : Finset (Fin 7)) ∧ ({0, 1, 2, 3} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 3} : Finset (Fin 7)) 1) = ({0, 2, 3} : Finset (Fin 7)) ∧
    ({0, 1, 2, 3} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 3} : Finset (Fin 7)) 2) = ({0, 1, 3} : Finset (Fin 7)) ∧ ({0, 1, 2, 3} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 3} : Finset (Fin 7)) 3) = ({0, 1, 2} : Finset (Fin 7)) := by
  decide +kernel

lemma coneColB_T0123 (n : ℕ) : coneColB (gamB n) ({0, 1, 2, 3} : Finset (Fin 7)) = (((bt n 4 + (bt n 1 + bt n 0)) % 2) + (bt n 1)) % 2 := by
  unfold coneColB
  rw [ite_eq_right (show ¬ (#({0, 1, 2, 3} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 1, 2, 3} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 1, 2, 3} : Finset (Fin 7)) = 4 ∧ (6 : Fin 7) ∉ ({0, 1, 2, 3} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_selB_T0123.1, erase_selB_T0123.2.2.1, triColB_t123, triColB_t013]

lemma erase_selB_T0124 : ({0, 1, 2, 4} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 4} : Finset (Fin 7)) 0) = ({1, 2, 4} : Finset (Fin 7)) ∧ ({0, 1, 2, 4} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 4} : Finset (Fin 7)) 1) = ({0, 2, 4} : Finset (Fin 7)) ∧
    ({0, 1, 2, 4} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 4} : Finset (Fin 7)) 2) = ({0, 1, 4} : Finset (Fin 7)) ∧ ({0, 1, 2, 4} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 4} : Finset (Fin 7)) 3) = ({0, 1, 2} : Finset (Fin 7)) := by
  decide +kernel

lemma coneColB_T0124 (n : ℕ) : coneColB (gamB n) ({0, 1, 2, 4} : Finset (Fin 7)) = (((bt n 5 + (bt n 2 + bt n 0)) % 2) + (bt n 2)) % 2 := by
  unfold coneColB
  rw [ite_eq_right (show ¬ (#({0, 1, 2, 4} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 1, 2, 4} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 1, 2, 4} : Finset (Fin 7)) = 4 ∧ (6 : Fin 7) ∉ ({0, 1, 2, 4} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_selB_T0124.1, erase_selB_T0124.2.2.1, triColB_t124, triColB_t014]

lemma erase_selB_T0125 : ({0, 1, 2, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 5} : Finset (Fin 7)) 0) = ({1, 2, 5} : Finset (Fin 7)) ∧ ({0, 1, 2, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 5} : Finset (Fin 7)) 1) = ({0, 2, 5} : Finset (Fin 7)) ∧
    ({0, 1, 2, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 5} : Finset (Fin 7)) 2) = ({0, 1, 5} : Finset (Fin 7)) ∧ ({0, 1, 2, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 5} : Finset (Fin 7)) 3) = ({0, 1, 2} : Finset (Fin 7)) := by
  decide +kernel

lemma coneColB_T0125 (n : ℕ) : coneColB (gamB n) ({0, 1, 2, 5} : Finset (Fin 7)) = (((bt n 6 + (bt n 3 + bt n 0)) % 2) + (bt n 3)) % 2 := by
  unfold coneColB
  rw [ite_eq_right (show ¬ (#({0, 1, 2, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 1, 2, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 1, 2, 5} : Finset (Fin 7)) = 4 ∧ (6 : Fin 7) ∉ ({0, 1, 2, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_selB_T0125.1, erase_selB_T0125.2.2.1, triColB_t125, triColB_t015]

lemma erase_selB_T0134 : ({0, 1, 3, 4} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 4} : Finset (Fin 7)) 0) = ({1, 3, 4} : Finset (Fin 7)) ∧ ({0, 1, 3, 4} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 4} : Finset (Fin 7)) 1) = ({0, 3, 4} : Finset (Fin 7)) ∧
    ({0, 1, 3, 4} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 4} : Finset (Fin 7)) 2) = ({0, 1, 4} : Finset (Fin 7)) ∧ ({0, 1, 3, 4} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 4} : Finset (Fin 7)) 3) = ({0, 1, 3} : Finset (Fin 7)) := by
  decide +kernel

lemma coneColB_T0134 (n : ℕ) : coneColB (gamB n) ({0, 1, 3, 4} : Finset (Fin 7)) = (((bt n 7 + (bt n 2 + bt n 1)) % 2) + (bt n 2)) % 2 := by
  unfold coneColB
  rw [ite_eq_right (show ¬ (#({0, 1, 3, 4} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 1, 3, 4} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 1, 3, 4} : Finset (Fin 7)) = 4 ∧ (6 : Fin 7) ∉ ({0, 1, 3, 4} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_selB_T0134.1, erase_selB_T0134.2.2.1, triColB_t134, triColB_t014]

lemma erase_selB_T0135 : ({0, 1, 3, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 5} : Finset (Fin 7)) 0) = ({1, 3, 5} : Finset (Fin 7)) ∧ ({0, 1, 3, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 5} : Finset (Fin 7)) 1) = ({0, 3, 5} : Finset (Fin 7)) ∧
    ({0, 1, 3, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 5} : Finset (Fin 7)) 2) = ({0, 1, 5} : Finset (Fin 7)) ∧ ({0, 1, 3, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 5} : Finset (Fin 7)) 3) = ({0, 1, 3} : Finset (Fin 7)) := by
  decide +kernel

lemma coneColB_T0135 (n : ℕ) : coneColB (gamB n) ({0, 1, 3, 5} : Finset (Fin 7)) = (((bt n 8 + (bt n 3 + bt n 1)) % 2) + (bt n 3)) % 2 := by
  unfold coneColB
  rw [ite_eq_right (show ¬ (#({0, 1, 3, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 1, 3, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 1, 3, 5} : Finset (Fin 7)) = 4 ∧ (6 : Fin 7) ∉ ({0, 1, 3, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_selB_T0135.1, erase_selB_T0135.2.2.1, triColB_t135, triColB_t015]

lemma erase_selB_T0145 : ({0, 1, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 4, 5} : Finset (Fin 7)) 0) = ({1, 4, 5} : Finset (Fin 7)) ∧ ({0, 1, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 4, 5} : Finset (Fin 7)) 1) = ({0, 4, 5} : Finset (Fin 7)) ∧
    ({0, 1, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 4, 5} : Finset (Fin 7)) 2) = ({0, 1, 5} : Finset (Fin 7)) ∧ ({0, 1, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 4, 5} : Finset (Fin 7)) 3) = ({0, 1, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneColB_T0145 (n : ℕ) : coneColB (gamB n) ({0, 1, 4, 5} : Finset (Fin 7)) = (((bt n 9 + (bt n 3 + bt n 2)) % 2) + (bt n 3)) % 2 := by
  unfold coneColB
  rw [ite_eq_right (show ¬ (#({0, 1, 4, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 1, 4, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 1, 4, 5} : Finset (Fin 7)) = 4 ∧ (6 : Fin 7) ∉ ({0, 1, 4, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_selB_T0145.1, erase_selB_T0145.2.2.1, triColB_t145, triColB_t015]

lemma erase_selB_T0234 : ({0, 2, 3, 4} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 4} : Finset (Fin 7)) 0) = ({2, 3, 4} : Finset (Fin 7)) ∧ ({0, 2, 3, 4} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 4} : Finset (Fin 7)) 1) = ({0, 3, 4} : Finset (Fin 7)) ∧
    ({0, 2, 3, 4} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 4} : Finset (Fin 7)) 2) = ({0, 2, 4} : Finset (Fin 7)) ∧ ({0, 2, 3, 4} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 4} : Finset (Fin 7)) 3) = ({0, 2, 3} : Finset (Fin 7)) := by
  decide +kernel

lemma coneColB_T0234 (n : ℕ) : coneColB (gamB n) ({0, 2, 3, 4} : Finset (Fin 7)) = (((bt n 7 + (bt n 5 + bt n 4)) % 2) + (bt n 5)) % 2 := by
  unfold coneColB
  rw [ite_eq_right (show ¬ (#({0, 2, 3, 4} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 2, 3, 4} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 2, 3, 4} : Finset (Fin 7)) = 4 ∧ (6 : Fin 7) ∉ ({0, 2, 3, 4} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_selB_T0234.1, erase_selB_T0234.2.2.1, triColB_t234, triColB_t024]

lemma erase_selB_T0235 : ({0, 2, 3, 5} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 5} : Finset (Fin 7)) 0) = ({2, 3, 5} : Finset (Fin 7)) ∧ ({0, 2, 3, 5} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 5} : Finset (Fin 7)) 1) = ({0, 3, 5} : Finset (Fin 7)) ∧
    ({0, 2, 3, 5} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 5} : Finset (Fin 7)) 2) = ({0, 2, 5} : Finset (Fin 7)) ∧ ({0, 2, 3, 5} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 5} : Finset (Fin 7)) 3) = ({0, 2, 3} : Finset (Fin 7)) := by
  decide +kernel

lemma coneColB_T0235 (n : ℕ) : coneColB (gamB n) ({0, 2, 3, 5} : Finset (Fin 7)) = (((bt n 8 + (bt n 6 + bt n 4)) % 2) + (bt n 6)) % 2 := by
  unfold coneColB
  rw [ite_eq_right (show ¬ (#({0, 2, 3, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 2, 3, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 2, 3, 5} : Finset (Fin 7)) = 4 ∧ (6 : Fin 7) ∉ ({0, 2, 3, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_selB_T0235.1, erase_selB_T0235.2.2.1, triColB_t235, triColB_t025]

lemma erase_selB_T0245 : ({0, 2, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 2, 4, 5} : Finset (Fin 7)) 0) = ({2, 4, 5} : Finset (Fin 7)) ∧ ({0, 2, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 2, 4, 5} : Finset (Fin 7)) 1) = ({0, 4, 5} : Finset (Fin 7)) ∧
    ({0, 2, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 2, 4, 5} : Finset (Fin 7)) 2) = ({0, 2, 5} : Finset (Fin 7)) ∧ ({0, 2, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 2, 4, 5} : Finset (Fin 7)) 3) = ({0, 2, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneColB_T0245 (n : ℕ) : coneColB (gamB n) ({0, 2, 4, 5} : Finset (Fin 7)) = (((bt n 9 + (bt n 6 + bt n 5)) % 2) + (bt n 6)) % 2 := by
  unfold coneColB
  rw [ite_eq_right (show ¬ (#({0, 2, 4, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 2, 4, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 2, 4, 5} : Finset (Fin 7)) = 4 ∧ (6 : Fin 7) ∉ ({0, 2, 4, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_selB_T0245.1, erase_selB_T0245.2.2.1, triColB_t245, triColB_t025]

lemma erase_selB_T0345 : ({0, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 3, 4, 5} : Finset (Fin 7)) 0) = ({3, 4, 5} : Finset (Fin 7)) ∧ ({0, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 3, 4, 5} : Finset (Fin 7)) 1) = ({0, 4, 5} : Finset (Fin 7)) ∧
    ({0, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 3, 4, 5} : Finset (Fin 7)) 2) = ({0, 3, 5} : Finset (Fin 7)) ∧ ({0, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 3, 4, 5} : Finset (Fin 7)) 3) = ({0, 3, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneColB_T0345 (n : ℕ) : coneColB (gamB n) ({0, 3, 4, 5} : Finset (Fin 7)) = (((bt n 9 + (bt n 8 + bt n 7)) % 2) + (bt n 8)) % 2 := by
  unfold coneColB
  rw [ite_eq_right (show ¬ (#({0, 3, 4, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({0, 3, 4, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 3, 4, 5} : Finset (Fin 7)) = 4 ∧ (6 : Fin 7) ∉ ({0, 3, 4, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_selB_T0345.1, erase_selB_T0345.2.2.1, triColB_t345, triColB_t035]

lemma erase_selB_T1234 : ({1, 2, 3, 4} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 4} : Finset (Fin 7)) 0) = ({2, 3, 4} : Finset (Fin 7)) ∧ ({1, 2, 3, 4} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 4} : Finset (Fin 7)) 1) = ({1, 3, 4} : Finset (Fin 7)) ∧
    ({1, 2, 3, 4} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 4} : Finset (Fin 7)) 2) = ({1, 2, 4} : Finset (Fin 7)) ∧ ({1, 2, 3, 4} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 4} : Finset (Fin 7)) 3) = ({1, 2, 3} : Finset (Fin 7)) := by
  decide +kernel

lemma coneColB_T1234 (n : ℕ) : coneColB (gamB n) ({1, 2, 3, 4} : Finset (Fin 7)) = (((bt n 7 + (bt n 5 + bt n 4)) % 2) + ((bt n 5 + (bt n 2 + bt n 0)) % 2)) % 2 := by
  unfold coneColB
  rw [ite_eq_right (show ¬ (#({1, 2, 3, 4} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({1, 2, 3, 4} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({1, 2, 3, 4} : Finset (Fin 7)) = 4 ∧ (6 : Fin 7) ∉ ({1, 2, 3, 4} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_selB_T1234.1, erase_selB_T1234.2.2.1, triColB_t234, triColB_t124]

lemma erase_selB_T1235 : ({1, 2, 3, 5} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 5} : Finset (Fin 7)) 0) = ({2, 3, 5} : Finset (Fin 7)) ∧ ({1, 2, 3, 5} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 5} : Finset (Fin 7)) 1) = ({1, 3, 5} : Finset (Fin 7)) ∧
    ({1, 2, 3, 5} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 5} : Finset (Fin 7)) 2) = ({1, 2, 5} : Finset (Fin 7)) ∧ ({1, 2, 3, 5} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 5} : Finset (Fin 7)) 3) = ({1, 2, 3} : Finset (Fin 7)) := by
  decide +kernel

lemma coneColB_T1235 (n : ℕ) : coneColB (gamB n) ({1, 2, 3, 5} : Finset (Fin 7)) = (((bt n 8 + (bt n 6 + bt n 4)) % 2) + ((bt n 6 + (bt n 3 + bt n 0)) % 2)) % 2 := by
  unfold coneColB
  rw [ite_eq_right (show ¬ (#({1, 2, 3, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({1, 2, 3, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({1, 2, 3, 5} : Finset (Fin 7)) = 4 ∧ (6 : Fin 7) ∉ ({1, 2, 3, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_selB_T1235.1, erase_selB_T1235.2.2.1, triColB_t235, triColB_t125]

lemma erase_selB_T1245 : ({1, 2, 4, 5} : Finset (Fin 7)).erase (sel7 ({1, 2, 4, 5} : Finset (Fin 7)) 0) = ({2, 4, 5} : Finset (Fin 7)) ∧ ({1, 2, 4, 5} : Finset (Fin 7)).erase (sel7 ({1, 2, 4, 5} : Finset (Fin 7)) 1) = ({1, 4, 5} : Finset (Fin 7)) ∧
    ({1, 2, 4, 5} : Finset (Fin 7)).erase (sel7 ({1, 2, 4, 5} : Finset (Fin 7)) 2) = ({1, 2, 5} : Finset (Fin 7)) ∧ ({1, 2, 4, 5} : Finset (Fin 7)).erase (sel7 ({1, 2, 4, 5} : Finset (Fin 7)) 3) = ({1, 2, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneColB_T1245 (n : ℕ) : coneColB (gamB n) ({1, 2, 4, 5} : Finset (Fin 7)) = (((bt n 9 + (bt n 6 + bt n 5)) % 2) + ((bt n 6 + (bt n 3 + bt n 0)) % 2)) % 2 := by
  unfold coneColB
  rw [ite_eq_right (show ¬ (#({1, 2, 4, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({1, 2, 4, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({1, 2, 4, 5} : Finset (Fin 7)) = 4 ∧ (6 : Fin 7) ∉ ({1, 2, 4, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_selB_T1245.1, erase_selB_T1245.2.2.1, triColB_t245, triColB_t125]

lemma erase_selB_T1345 : ({1, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({1, 3, 4, 5} : Finset (Fin 7)) 0) = ({3, 4, 5} : Finset (Fin 7)) ∧ ({1, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({1, 3, 4, 5} : Finset (Fin 7)) 1) = ({1, 4, 5} : Finset (Fin 7)) ∧
    ({1, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({1, 3, 4, 5} : Finset (Fin 7)) 2) = ({1, 3, 5} : Finset (Fin 7)) ∧ ({1, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({1, 3, 4, 5} : Finset (Fin 7)) 3) = ({1, 3, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneColB_T1345 (n : ℕ) : coneColB (gamB n) ({1, 3, 4, 5} : Finset (Fin 7)) = (((bt n 9 + (bt n 8 + bt n 7)) % 2) + ((bt n 8 + (bt n 3 + bt n 1)) % 2)) % 2 := by
  unfold coneColB
  rw [ite_eq_right (show ¬ (#({1, 3, 4, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({1, 3, 4, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({1, 3, 4, 5} : Finset (Fin 7)) = 4 ∧ (6 : Fin 7) ∉ ({1, 3, 4, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_selB_T1345.1, erase_selB_T1345.2.2.1, triColB_t345, triColB_t135]

lemma erase_selB_T2345 : ({2, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({2, 3, 4, 5} : Finset (Fin 7)) 0) = ({3, 4, 5} : Finset (Fin 7)) ∧ ({2, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({2, 3, 4, 5} : Finset (Fin 7)) 1) = ({2, 4, 5} : Finset (Fin 7)) ∧
    ({2, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({2, 3, 4, 5} : Finset (Fin 7)) 2) = ({2, 3, 5} : Finset (Fin 7)) ∧ ({2, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({2, 3, 4, 5} : Finset (Fin 7)) 3) = ({2, 3, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneColB_T2345 (n : ℕ) : coneColB (gamB n) ({2, 3, 4, 5} : Finset (Fin 7)) = (((bt n 9 + (bt n 8 + bt n 7)) % 2) + ((bt n 8 + (bt n 6 + bt n 4)) % 2)) % 2 := by
  unfold coneColB
  rw [ite_eq_right (show ¬ (#({2, 3, 4, 5} : Finset (Fin 7)) = 3 ∧ (6 : Fin 7) ∉ ({2, 3, 4, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({2, 3, 4, 5} : Finset (Fin 7)) = 4 ∧ (6 : Fin 7) ∉ ({2, 3, 4, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_selB_T2345.1, erase_selB_T2345.2.2.1, triColB_t345, triColB_t235]

lemma image_selB_S01234 : (({0, 1, 2} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 4} : Finset (Fin 7)))) = ({0, 1, 2} : Finset (Fin 7)) ∧
    (({0, 1, 3} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 4} : Finset (Fin 7)))) = ({0, 1, 3} : Finset (Fin 7)) ∧
    (({0, 1, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 4} : Finset (Fin 7)))) = ({0, 1, 4} : Finset (Fin 7)) ∧
    (({0, 2, 3} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 4} : Finset (Fin 7)))) = ({0, 2, 3} : Finset (Fin 7)) ∧
    (({0, 2, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 4} : Finset (Fin 7)))) = ({0, 2, 4} : Finset (Fin 7)) ∧
    (({0, 3, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 4} : Finset (Fin 7)))) = ({0, 3, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma image_selB_S01235 : (({0, 1, 2} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 5} : Finset (Fin 7)))) = ({0, 1, 2} : Finset (Fin 7)) ∧
    (({0, 1, 3} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 5} : Finset (Fin 7)))) = ({0, 1, 3} : Finset (Fin 7)) ∧
    (({0, 1, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 5} : Finset (Fin 7)))) = ({0, 1, 5} : Finset (Fin 7)) ∧
    (({0, 2, 3} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 5} : Finset (Fin 7)))) = ({0, 2, 3} : Finset (Fin 7)) ∧
    (({0, 2, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 5} : Finset (Fin 7)))) = ({0, 2, 5} : Finset (Fin 7)) ∧
    (({0, 3, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 5} : Finset (Fin 7)))) = ({0, 3, 5} : Finset (Fin 7)) := by
  decide +kernel

lemma image_selB_S01245 : (({0, 1, 2} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 5} : Finset (Fin 7)))) = ({0, 1, 2} : Finset (Fin 7)) ∧
    (({0, 1, 3} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 5} : Finset (Fin 7)))) = ({0, 1, 4} : Finset (Fin 7)) ∧
    (({0, 1, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 5} : Finset (Fin 7)))) = ({0, 1, 5} : Finset (Fin 7)) ∧
    (({0, 2, 3} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 5} : Finset (Fin 7)))) = ({0, 2, 4} : Finset (Fin 7)) ∧
    (({0, 2, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 5} : Finset (Fin 7)))) = ({0, 2, 5} : Finset (Fin 7)) ∧
    (({0, 3, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 5} : Finset (Fin 7)))) = ({0, 4, 5} : Finset (Fin 7)) := by
  decide +kernel

lemma image_selB_S01345 : (({0, 1, 2} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 5} : Finset (Fin 7)))) = ({0, 1, 3} : Finset (Fin 7)) ∧
    (({0, 1, 3} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 5} : Finset (Fin 7)))) = ({0, 1, 4} : Finset (Fin 7)) ∧
    (({0, 1, 4} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 5} : Finset (Fin 7)))) = ({0, 1, 5} : Finset (Fin 7)) ∧
    (({0, 2, 3} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 5} : Finset (Fin 7)))) = ({0, 3, 4} : Finset (Fin 7)) ∧
    (({0, 2, 4} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 5} : Finset (Fin 7)))) = ({0, 3, 5} : Finset (Fin 7)) ∧
    (({0, 3, 4} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 5} : Finset (Fin 7)))) = ({0, 4, 5} : Finset (Fin 7)) := by
  decide +kernel

lemma image_selB_S02345 : (({0, 1, 2} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 5} : Finset (Fin 7)))) = ({0, 2, 3} : Finset (Fin 7)) ∧
    (({0, 1, 3} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 5} : Finset (Fin 7)))) = ({0, 2, 4} : Finset (Fin 7)) ∧
    (({0, 1, 4} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 5} : Finset (Fin 7)))) = ({0, 2, 5} : Finset (Fin 7)) ∧
    (({0, 2, 3} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 5} : Finset (Fin 7)))) = ({0, 3, 4} : Finset (Fin 7)) ∧
    (({0, 2, 4} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 5} : Finset (Fin 7)))) = ({0, 3, 5} : Finset (Fin 7)) ∧
    (({0, 3, 4} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 5} : Finset (Fin 7)))) = ({0, 4, 5} : Finset (Fin 7)) := by
  decide +kernel

lemma image_selB_S12345 : (({0, 1, 2} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 5} : Finset (Fin 7)))) = ({1, 2, 3} : Finset (Fin 7)) ∧
    (({0, 1, 3} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 5} : Finset (Fin 7)))) = ({1, 2, 4} : Finset (Fin 7)) ∧
    (({0, 1, 4} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 5} : Finset (Fin 7)))) = ({1, 2, 5} : Finset (Fin 7)) ∧
    (({0, 2, 3} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 5} : Finset (Fin 7)))) = ({1, 3, 4} : Finset (Fin 7)) ∧
    (({0, 2, 4} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 5} : Finset (Fin 7)))) = ({1, 3, 5} : Finset (Fin 7)) ∧
    (({0, 3, 4} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 5} : Finset (Fin 7)))) = ({1, 4, 5} : Finset (Fin 7)) := by
  decide +kernel

/-- The triangles of `bd7`. -/
def trisLB : List (Finset (Fin 7)) := [({0, 1, 2} : Finset (Fin 7)), ({0, 1, 3} : Finset (Fin 7)), ({0, 1, 4} : Finset (Fin 7)), ({0, 1, 5} : Finset (Fin 7)), ({0, 2, 3} : Finset (Fin 7)), ({0, 2, 4} : Finset (Fin 7)), ({0, 2, 5} : Finset (Fin 7)), ({0, 3, 4} : Finset (Fin 7)), ({0, 3, 5} : Finset (Fin 7)), ({0, 4, 5} : Finset (Fin 7)), ({1, 2, 3} : Finset (Fin 7)), ({1, 2, 4} : Finset (Fin 7)), ({1, 2, 5} : Finset (Fin 7)), ({1, 3, 4} : Finset (Fin 7)), ({1, 3, 5} : Finset (Fin 7)), ({1, 4, 5} : Finset (Fin 7)), ({2, 3, 4} : Finset (Fin 7)), ({2, 3, 5} : Finset (Fin 7)), ({2, 4, 5} : Finset (Fin 7)), ({3, 4, 5} : Finset (Fin 7))]

/-- The tetrahedra of `bd7`. -/
def tetsLB : List (Finset (Fin 7)) := [({0, 1, 2, 3} : Finset (Fin 7)), ({0, 1, 2, 4} : Finset (Fin 7)), ({0, 1, 2, 5} : Finset (Fin 7)), ({0, 1, 3, 4} : Finset (Fin 7)), ({0, 1, 3, 5} : Finset (Fin 7)), ({0, 1, 4, 5} : Finset (Fin 7)), ({0, 2, 3, 4} : Finset (Fin 7)), ({0, 2, 3, 5} : Finset (Fin 7)), ({0, 2, 4, 5} : Finset (Fin 7)), ({0, 3, 4, 5} : Finset (Fin 7)), ({1, 2, 3, 4} : Finset (Fin 7)), ({1, 2, 3, 5} : Finset (Fin 7)), ({1, 2, 4, 5} : Finset (Fin 7)), ({1, 3, 4, 5} : Finset (Fin 7)), ({2, 3, 4, 5} : Finset (Fin 7))]

/-- The 4-simplices of `bd7`. -/
def simpsLB : List (Finset (Fin 7)) := [({0, 1, 2, 3, 4} : Finset (Fin 7)), ({0, 1, 2, 3, 5} : Finset (Fin 7)), ({0, 1, 2, 4, 5} : Finset (Fin 7)), ({0, 1, 3, 4, 5} : Finset (Fin 7)), ({0, 2, 3, 4, 5} : Finset (Fin 7)), ({1, 2, 3, 4, 5} : Finset (Fin 7))]

lemma tris_bd7_eq : bd7.tris = trisLB.toFinset ∧ trisLB.Nodup := by
  refine ⟨?_, by decide +kernel⟩
  ext f; rw [mem_tris_bd7, List.mem_toFinset]; revert f; decide +kernel

lemma tets_bd7_eq : bd7.tets = tetsLB.toFinset ∧ tetsLB.Nodup := by
  refine ⟨?_, by decide +kernel⟩
  ext f; rw [mem_tets_bd7, List.mem_toFinset]; revert f; decide +kernel

lemma simps_bd7_eq : bd7.simps = simpsLB.toFinset ∧ simpsLB.Nodup := by
  refine ⟨?_, by decide +kernel⟩
  rw [simps_bd7]; decide +kernel

/-- The colours of the triangles of the cone colouring of the code `n`. -/
def triColsFB (n : ℕ) : List ℕ := [bt n 0, bt n 1, bt n 2, bt n 3, bt n 4, bt n 5, bt n 6, bt n 7, bt n 8, bt n 9, (bt n 4 + (bt n 1 + bt n 0)) % 2, (bt n 5 + (bt n 2 + bt n 0)) % 2, (bt n 6 + (bt n 3 + bt n 0)) % 2, (bt n 7 + (bt n 2 + bt n 1)) % 2, (bt n 8 + (bt n 3 + bt n 1)) % 2, (bt n 9 + (bt n 3 + bt n 2)) % 2, (bt n 7 + (bt n 5 + bt n 4)) % 2, (bt n 8 + (bt n 6 + bt n 4)) % 2, (bt n 9 + (bt n 6 + bt n 5)) % 2, (bt n 9 + (bt n 8 + bt n 7)) % 2]

/-- The colour of each tetrahedron of the cone colouring of the code `n` and of its four triangles. -/
def tetDataFB (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [((((bt n 4 + (bt n 1 + bt n 0)) % 2) + (bt n 1)) % 2, (bt n 4 + (bt n 1 + bt n 0)) % 2, bt n 4, bt n 1, bt n 0), ((((bt n 5 + (bt n 2 + bt n 0)) % 2) + (bt n 2)) % 2, (bt n 5 + (bt n 2 + bt n 0)) % 2, bt n 5, bt n 2, bt n 0), ((((bt n 6 + (bt n 3 + bt n 0)) % 2) + (bt n 3)) % 2, (bt n 6 + (bt n 3 + bt n 0)) % 2, bt n 6, bt n 3, bt n 0), ((((bt n 7 + (bt n 2 + bt n 1)) % 2) + (bt n 2)) % 2, (bt n 7 + (bt n 2 + bt n 1)) % 2, bt n 7, bt n 2, bt n 1), ((((bt n 8 + (bt n 3 + bt n 1)) % 2) + (bt n 3)) % 2, (bt n 8 + (bt n 3 + bt n 1)) % 2, bt n 8, bt n 3, bt n 1), ((((bt n 9 + (bt n 3 + bt n 2)) % 2) + (bt n 3)) % 2, (bt n 9 + (bt n 3 + bt n 2)) % 2, bt n 9, bt n 3, bt n 2), ((((bt n 7 + (bt n 5 + bt n 4)) % 2) + (bt n 5)) % 2, (bt n 7 + (bt n 5 + bt n 4)) % 2, bt n 7, bt n 5, bt n 4), ((((bt n 8 + (bt n 6 + bt n 4)) % 2) + (bt n 6)) % 2, (bt n 8 + (bt n 6 + bt n 4)) % 2, bt n 8, bt n 6, bt n 4), ((((bt n 9 + (bt n 6 + bt n 5)) % 2) + (bt n 6)) % 2, (bt n 9 + (bt n 6 + bt n 5)) % 2, bt n 9, bt n 6, bt n 5), ((((bt n 9 + (bt n 8 + bt n 7)) % 2) + (bt n 8)) % 2, (bt n 9 + (bt n 8 + bt n 7)) % 2, bt n 9, bt n 8, bt n 7), ((((bt n 7 + (bt n 5 + bt n 4)) % 2) + ((bt n 5 + (bt n 2 + bt n 0)) % 2)) % 2, (bt n 7 + (bt n 5 + bt n 4)) % 2, (bt n 7 + (bt n 2 + bt n 1)) % 2, (bt n 5 + (bt n 2 + bt n 0)) % 2, (bt n 4 + (bt n 1 + bt n 0)) % 2), ((((bt n 8 + (bt n 6 + bt n 4)) % 2) + ((bt n 6 + (bt n 3 + bt n 0)) % 2)) % 2, (bt n 8 + (bt n 6 + bt n 4)) % 2, (bt n 8 + (bt n 3 + bt n 1)) % 2, (bt n 6 + (bt n 3 + bt n 0)) % 2, (bt n 4 + (bt n 1 + bt n 0)) % 2), ((((bt n 9 + (bt n 6 + bt n 5)) % 2) + ((bt n 6 + (bt n 3 + bt n 0)) % 2)) % 2, (bt n 9 + (bt n 6 + bt n 5)) % 2, (bt n 9 + (bt n 3 + bt n 2)) % 2, (bt n 6 + (bt n 3 + bt n 0)) % 2, (bt n 5 + (bt n 2 + bt n 0)) % 2), ((((bt n 9 + (bt n 8 + bt n 7)) % 2) + ((bt n 8 + (bt n 3 + bt n 1)) % 2)) % 2, (bt n 9 + (bt n 8 + bt n 7)) % 2, (bt n 9 + (bt n 3 + bt n 2)) % 2, (bt n 8 + (bt n 3 + bt n 1)) % 2, (bt n 7 + (bt n 2 + bt n 1)) % 2), ((((bt n 9 + (bt n 8 + bt n 7)) % 2) + ((bt n 8 + (bt n 6 + bt n 4)) % 2)) % 2, (bt n 9 + (bt n 8 + bt n 7)) % 2, (bt n 9 + (bt n 6 + bt n 5)) % 2, (bt n 8 + (bt n 6 + bt n 4)) % 2, (bt n 7 + (bt n 5 + bt n 4)) % 2)]

/-- The bit index of each 4-simplex for the cone colouring of the code `n`, and the power `1` or `31` of `ζ` per
vertex step given by its orientation. -/
def simpDataFB (n : ℕ) : List (ℕ × ℕ) := [(bitIdx (bt n 0) (bt n 1) (bt n 2) (bt n 4) (bt n 5) (bt n 7), 31), (bitIdx (bt n 0) (bt n 1) (bt n 3) (bt n 4) (bt n 6) (bt n 8), 1), (bitIdx (bt n 0) (bt n 2) (bt n 3) (bt n 5) (bt n 6) (bt n 9), 31), (bitIdx (bt n 1) (bt n 2) (bt n 3) (bt n 7) (bt n 8) (bt n 9), 1), (bitIdx (bt n 4) (bt n 5) (bt n 6) (bt n 7) (bt n 8) (bt n 9), 31), (bitIdx ((bt n 4 + (bt n 1 + bt n 0)) % 2) ((bt n 5 + (bt n 2 + bt n 0)) % 2) ((bt n 6 + (bt n 3 + bt n 0)) % 2) ((bt n 7 + (bt n 2 + bt n 1)) % 2) ((bt n 8 + (bt n 3 + bt n 1)) % 2) ((bt n 9 + (bt n 3 + bt n 2)) % 2), 1)]

lemma oB_ite_S01234 : (if relSign S6in7 ({0, 1, 2, 3, 4} : Finset (Fin 7)) = 1 then 1 else 31 : ℕ) = 31 := by
  unfold S6in7; decide +kernel

lemma oB_ite_S01235 : (if relSign S6in7 ({0, 1, 2, 3, 5} : Finset (Fin 7)) = 1 then 1 else 31 : ℕ) = 1 := by
  unfold S6in7; decide +kernel

lemma oB_ite_S01245 : (if relSign S6in7 ({0, 1, 2, 4, 5} : Finset (Fin 7)) = 1 then 1 else 31 : ℕ) = 31 := by
  unfold S6in7; decide +kernel

lemma oB_ite_S01345 : (if relSign S6in7 ({0, 1, 3, 4, 5} : Finset (Fin 7)) = 1 then 1 else 31 : ℕ) = 1 := by
  unfold S6in7; decide +kernel

lemma oB_ite_S02345 : (if relSign S6in7 ({0, 2, 3, 4, 5} : Finset (Fin 7)) = 1 then 1 else 31 : ℕ) = 31 := by
  unfold S6in7; decide +kernel

lemma oB_ite_S12345 : (if relSign S6in7 ({1, 2, 3, 4, 5} : Finset (Fin 7)) = 1 then 1 else 31 : ℕ) = 1 := by
  unfold S6in7; decide +kernel

lemma trisMapB (n : ℕ) : trisLB.map (coneColB (gamB n)) = triColsFB n := by
  simp only [trisLB, List.map_cons, List.map_nil, triColsFB, coneColB_t012, coneColB_t013, coneColB_t014, coneColB_t015, coneColB_t023, coneColB_t024, coneColB_t025, coneColB_t034, coneColB_t035, coneColB_t045, coneColB_t123, coneColB_t124, coneColB_t125, coneColB_t134, coneColB_t135, coneColB_t145, coneColB_t234, coneColB_t235, coneColB_t245, coneColB_t345]

lemma tetsMapB (n : ℕ) : tetsLB.map (tetTup7 (coneColB (gamB n))) = tetDataFB n := by
  simp only [tetsLB, List.map_cons, List.map_nil, tetTup7, tetDataFB, erase_selB_T0123, erase_selB_T0124, erase_selB_T0125, erase_selB_T0134, erase_selB_T0135, erase_selB_T0145, erase_selB_T0234, erase_selB_T0235, erase_selB_T0245, erase_selB_T0345, erase_selB_T1234, erase_selB_T1235, erase_selB_T1245, erase_selB_T1345, erase_selB_T2345,
    coneColB_t012, coneColB_t013, coneColB_t014, coneColB_t015, coneColB_t023, coneColB_t024, coneColB_t025, coneColB_t034, coneColB_t035, coneColB_t045, coneColB_t123, coneColB_t124, coneColB_t125, coneColB_t134, coneColB_t135, coneColB_t145, coneColB_t234, coneColB_t235, coneColB_t245, coneColB_t345,
    coneColB_T0123, coneColB_T0124, coneColB_T0125, coneColB_T0134, coneColB_T0135, coneColB_T0145, coneColB_T0234, coneColB_T0235, coneColB_T0245, coneColB_T0345, coneColB_T1234, coneColB_T1235, coneColB_T1245, coneColB_T1345, coneColB_T2345]

/-- The bit index of a 4-simplex and its power of `ζ` per vertex step. -/
def simpTupB (col : Finset (Fin 7) → ℕ) (s : Finset (Fin 7)) : ℕ × ℕ :=
  (bits7 col s, if relSign S6in7 s = 1 then 1 else 31)

lemma simpsMapB (n : ℕ) : simpsLB.map (simpTupB (coneColB (gamB n))) = simpDataFB n := by
  simp only [simpsLB, List.map_cons, List.map_nil, simpTupB, bits7, simpDataFB, image_selB_S01234, image_selB_S01235, image_selB_S01245, image_selB_S01345, image_selB_S02345, image_selB_S12345,
    oB_ite_S01234, oB_ite_S01235, oB_ite_S01245, oB_ite_S01345, oB_ite_S02345, oB_ite_S12345,
    coneColB_t012, coneColB_t013, coneColB_t014, coneColB_t015, coneColB_t023, coneColB_t024, coneColB_t025, coneColB_t034, coneColB_t035, coneColB_t045, coneColB_t123, coneColB_t124, coneColB_t125, coneColB_t134, coneColB_t135, coneColB_t145]
end Lightlike.TV
