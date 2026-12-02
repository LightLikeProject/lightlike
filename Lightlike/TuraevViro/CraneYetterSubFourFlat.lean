import Mathlib
import Lightlike.TuraevViro.CraneYetterSubFourCoord

/-!
# The cone colourings of the 1-5 subdivision of `∂Δ⁵` by integer codes

A code `n < 2¹⁴` gives the datum `gam7 n` on the fourteen triangles through `0` (its binary digits, `bt n i`). The colours
of the cone colouring `coneCol7 (gam7 n)` on the thirty triangles and twenty-five tetrahedra of `sub7` are explicit bit
expressions (`coneCol7_t…`, proved once for all `n`), so that the sign, the power of `√2`, the power of `ζ` and the
theta parities of its weight are integer functions of `n` (`subSg7_gam7`, `subN7_gam7`, `subB7_gam7`, `parCoord7_gam7`),
which kernel `decide` evaluates cheaply. The file is machine-generated from the face lists of `sub7`; every lemma in it
is an ordinary proof checked by Lean.
-/

open Finset Lightlike.FourD

namespace Lightlike.TV

/-- The fourteen triangles of `sub7` through `0`, in the order of the binary digits of a code. -/
def tri07L : List (Finset (Fin 7)) := [({0, 1, 2} : Finset (Fin 7)), ({0, 1, 3} : Finset (Fin 7)), ({0, 1, 4} : Finset (Fin 7)), ({0, 1, 5} : Finset (Fin 7)), ({0, 1, 6} : Finset (Fin 7)), ({0, 2, 3} : Finset (Fin 7)), ({0, 2, 4} : Finset (Fin 7)), ({0, 2, 5} : Finset (Fin 7)), ({0, 2, 6} : Finset (Fin 7)), ({0, 3, 4} : Finset (Fin 7)), ({0, 3, 5} : Finset (Fin 7)), ({0, 3, 6} : Finset (Fin 7)), ({0, 4, 5} : Finset (Fin 7)), ({0, 4, 6} : Finset (Fin 7))]

/-- The position of a triangle through `0` in `tri07L`. -/
def idx7 (f : Finset (Fin 7)) : ℕ := tri07L.idxOf f

/-- The binary digit `i` of `n`. -/
def bt (n i : ℕ) : ℕ := n / 2 ^ i % 2

/-- The datum of the code `n` on the triangles through `0`. -/
def jcode7 (n : ℕ) : ∀ f ∈ tri07, ℕ := fun f _ => bt n (idx7 f)

/-- The datum of the code `n`, extended by `0`. -/
def gam7 (n : ℕ) : Finset (Fin 7) → ℕ := Lightlike.PR.extS tri07 (jcode7 n)

lemma gam7_at (n : ℕ) {f : Finset (Fin 7)} (hf : f ∈ tri07) : gam7 n f = bt n (idx7 f) := by
  unfold gam7; rw [extS_of_mem_gen _ hf]; rfl

lemma gam7_t012 (n : ℕ) : gam7 n ({0, 1, 2} : Finset (Fin 7)) = bt n 0 := by
  rw [gam7_at n (f := ({0, 1, 2} : Finset (Fin 7))) (by decide +kernel), show idx7 ({0, 1, 2} : Finset (Fin 7)) = 0 by decide +kernel]

lemma gam7_t013 (n : ℕ) : gam7 n ({0, 1, 3} : Finset (Fin 7)) = bt n 1 := by
  rw [gam7_at n (f := ({0, 1, 3} : Finset (Fin 7))) (by decide +kernel), show idx7 ({0, 1, 3} : Finset (Fin 7)) = 1 by decide +kernel]

lemma gam7_t014 (n : ℕ) : gam7 n ({0, 1, 4} : Finset (Fin 7)) = bt n 2 := by
  rw [gam7_at n (f := ({0, 1, 4} : Finset (Fin 7))) (by decide +kernel), show idx7 ({0, 1, 4} : Finset (Fin 7)) = 2 by decide +kernel]

lemma gam7_t015 (n : ℕ) : gam7 n ({0, 1, 5} : Finset (Fin 7)) = bt n 3 := by
  rw [gam7_at n (f := ({0, 1, 5} : Finset (Fin 7))) (by decide +kernel), show idx7 ({0, 1, 5} : Finset (Fin 7)) = 3 by decide +kernel]

lemma gam7_t016 (n : ℕ) : gam7 n ({0, 1, 6} : Finset (Fin 7)) = bt n 4 := by
  rw [gam7_at n (f := ({0, 1, 6} : Finset (Fin 7))) (by decide +kernel), show idx7 ({0, 1, 6} : Finset (Fin 7)) = 4 by decide +kernel]

lemma gam7_t023 (n : ℕ) : gam7 n ({0, 2, 3} : Finset (Fin 7)) = bt n 5 := by
  rw [gam7_at n (f := ({0, 2, 3} : Finset (Fin 7))) (by decide +kernel), show idx7 ({0, 2, 3} : Finset (Fin 7)) = 5 by decide +kernel]

lemma gam7_t024 (n : ℕ) : gam7 n ({0, 2, 4} : Finset (Fin 7)) = bt n 6 := by
  rw [gam7_at n (f := ({0, 2, 4} : Finset (Fin 7))) (by decide +kernel), show idx7 ({0, 2, 4} : Finset (Fin 7)) = 6 by decide +kernel]

lemma gam7_t025 (n : ℕ) : gam7 n ({0, 2, 5} : Finset (Fin 7)) = bt n 7 := by
  rw [gam7_at n (f := ({0, 2, 5} : Finset (Fin 7))) (by decide +kernel), show idx7 ({0, 2, 5} : Finset (Fin 7)) = 7 by decide +kernel]

lemma gam7_t026 (n : ℕ) : gam7 n ({0, 2, 6} : Finset (Fin 7)) = bt n 8 := by
  rw [gam7_at n (f := ({0, 2, 6} : Finset (Fin 7))) (by decide +kernel), show idx7 ({0, 2, 6} : Finset (Fin 7)) = 8 by decide +kernel]

lemma gam7_t034 (n : ℕ) : gam7 n ({0, 3, 4} : Finset (Fin 7)) = bt n 9 := by
  rw [gam7_at n (f := ({0, 3, 4} : Finset (Fin 7))) (by decide +kernel), show idx7 ({0, 3, 4} : Finset (Fin 7)) = 9 by decide +kernel]

lemma gam7_t035 (n : ℕ) : gam7 n ({0, 3, 5} : Finset (Fin 7)) = bt n 10 := by
  rw [gam7_at n (f := ({0, 3, 5} : Finset (Fin 7))) (by decide +kernel), show idx7 ({0, 3, 5} : Finset (Fin 7)) = 10 by decide +kernel]

lemma gam7_t036 (n : ℕ) : gam7 n ({0, 3, 6} : Finset (Fin 7)) = bt n 11 := by
  rw [gam7_at n (f := ({0, 3, 6} : Finset (Fin 7))) (by decide +kernel), show idx7 ({0, 3, 6} : Finset (Fin 7)) = 11 by decide +kernel]

lemma gam7_t045 (n : ℕ) : gam7 n ({0, 4, 5} : Finset (Fin 7)) = bt n 12 := by
  rw [gam7_at n (f := ({0, 4, 5} : Finset (Fin 7))) (by decide +kernel), show idx7 ({0, 4, 5} : Finset (Fin 7)) = 12 by decide +kernel]

lemma gam7_t046 (n : ℕ) : gam7 n ({0, 4, 6} : Finset (Fin 7)) = bt n 13 := by
  rw [gam7_at n (f := ({0, 4, 6} : Finset (Fin 7))) (by decide +kernel), show idx7 ({0, 4, 6} : Finset (Fin 7)) = 13 by decide +kernel]

lemma triCol7_t012 (n : ℕ) : triCol7 (gam7 n) ({0, 1, 2} : Finset (Fin 7)) = bt n 0 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 1, 2} : Finset (Fin 7)) by decide), gam7_t012]

lemma coneCol7_t012 (n : ℕ) : coneCol7 (gam7 n) ({0, 1, 2} : Finset (Fin 7)) = bt n 0 := by
  unfold coneCol7
  rw [ite_eq_left (show #({0, 1, 2} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 2} : Finset (Fin 7)) by decide), triCol7_t012]

lemma triCol7_t013 (n : ℕ) : triCol7 (gam7 n) ({0, 1, 3} : Finset (Fin 7)) = bt n 1 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 1, 3} : Finset (Fin 7)) by decide), gam7_t013]

lemma coneCol7_t013 (n : ℕ) : coneCol7 (gam7 n) ({0, 1, 3} : Finset (Fin 7)) = bt n 1 := by
  unfold coneCol7
  rw [ite_eq_left (show #({0, 1, 3} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 3} : Finset (Fin 7)) by decide), triCol7_t013]

lemma triCol7_t014 (n : ℕ) : triCol7 (gam7 n) ({0, 1, 4} : Finset (Fin 7)) = bt n 2 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 1, 4} : Finset (Fin 7)) by decide), gam7_t014]

lemma coneCol7_t014 (n : ℕ) : coneCol7 (gam7 n) ({0, 1, 4} : Finset (Fin 7)) = bt n 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({0, 1, 4} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 4} : Finset (Fin 7)) by decide), triCol7_t014]

lemma triCol7_t015 (n : ℕ) : triCol7 (gam7 n) ({0, 1, 5} : Finset (Fin 7)) = bt n 3 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 1, 5} : Finset (Fin 7)) by decide), gam7_t015]

lemma coneCol7_t015 (n : ℕ) : coneCol7 (gam7 n) ({0, 1, 5} : Finset (Fin 7)) = bt n 3 := by
  unfold coneCol7
  rw [ite_eq_left (show #({0, 1, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 5} : Finset (Fin 7)) by decide), triCol7_t015]

lemma triCol7_t016 (n : ℕ) : triCol7 (gam7 n) ({0, 1, 6} : Finset (Fin 7)) = bt n 4 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 1, 6} : Finset (Fin 7)) by decide), gam7_t016]

lemma coneCol7_t016 (n : ℕ) : coneCol7 (gam7 n) ({0, 1, 6} : Finset (Fin 7)) = bt n 4 := by
  unfold coneCol7
  rw [ite_eq_left (show #({0, 1, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 6} : Finset (Fin 7)) by decide), triCol7_t016]

lemma triCol7_t023 (n : ℕ) : triCol7 (gam7 n) ({0, 2, 3} : Finset (Fin 7)) = bt n 5 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 2, 3} : Finset (Fin 7)) by decide), gam7_t023]

lemma coneCol7_t023 (n : ℕ) : coneCol7 (gam7 n) ({0, 2, 3} : Finset (Fin 7)) = bt n 5 := by
  unfold coneCol7
  rw [ite_eq_left (show #({0, 2, 3} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 2, 3} : Finset (Fin 7)) by decide), triCol7_t023]

lemma triCol7_t024 (n : ℕ) : triCol7 (gam7 n) ({0, 2, 4} : Finset (Fin 7)) = bt n 6 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 2, 4} : Finset (Fin 7)) by decide), gam7_t024]

lemma coneCol7_t024 (n : ℕ) : coneCol7 (gam7 n) ({0, 2, 4} : Finset (Fin 7)) = bt n 6 := by
  unfold coneCol7
  rw [ite_eq_left (show #({0, 2, 4} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 2, 4} : Finset (Fin 7)) by decide), triCol7_t024]

lemma triCol7_t025 (n : ℕ) : triCol7 (gam7 n) ({0, 2, 5} : Finset (Fin 7)) = bt n 7 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 2, 5} : Finset (Fin 7)) by decide), gam7_t025]

lemma coneCol7_t025 (n : ℕ) : coneCol7 (gam7 n) ({0, 2, 5} : Finset (Fin 7)) = bt n 7 := by
  unfold coneCol7
  rw [ite_eq_left (show #({0, 2, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 2, 5} : Finset (Fin 7)) by decide), triCol7_t025]

lemma triCol7_t026 (n : ℕ) : triCol7 (gam7 n) ({0, 2, 6} : Finset (Fin 7)) = bt n 8 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 2, 6} : Finset (Fin 7)) by decide), gam7_t026]

lemma coneCol7_t026 (n : ℕ) : coneCol7 (gam7 n) ({0, 2, 6} : Finset (Fin 7)) = bt n 8 := by
  unfold coneCol7
  rw [ite_eq_left (show #({0, 2, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 2, 6} : Finset (Fin 7)) by decide), triCol7_t026]

lemma triCol7_t034 (n : ℕ) : triCol7 (gam7 n) ({0, 3, 4} : Finset (Fin 7)) = bt n 9 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 3, 4} : Finset (Fin 7)) by decide), gam7_t034]

lemma coneCol7_t034 (n : ℕ) : coneCol7 (gam7 n) ({0, 3, 4} : Finset (Fin 7)) = bt n 9 := by
  unfold coneCol7
  rw [ite_eq_left (show #({0, 3, 4} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 3, 4} : Finset (Fin 7)) by decide), triCol7_t034]

lemma triCol7_t035 (n : ℕ) : triCol7 (gam7 n) ({0, 3, 5} : Finset (Fin 7)) = bt n 10 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 3, 5} : Finset (Fin 7)) by decide), gam7_t035]

lemma coneCol7_t035 (n : ℕ) : coneCol7 (gam7 n) ({0, 3, 5} : Finset (Fin 7)) = bt n 10 := by
  unfold coneCol7
  rw [ite_eq_left (show #({0, 3, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 3, 5} : Finset (Fin 7)) by decide), triCol7_t035]

lemma triCol7_t036 (n : ℕ) : triCol7 (gam7 n) ({0, 3, 6} : Finset (Fin 7)) = bt n 11 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 3, 6} : Finset (Fin 7)) by decide), gam7_t036]

lemma coneCol7_t036 (n : ℕ) : coneCol7 (gam7 n) ({0, 3, 6} : Finset (Fin 7)) = bt n 11 := by
  unfold coneCol7
  rw [ite_eq_left (show #({0, 3, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 3, 6} : Finset (Fin 7)) by decide), triCol7_t036]

lemma triCol7_t045 (n : ℕ) : triCol7 (gam7 n) ({0, 4, 5} : Finset (Fin 7)) = bt n 12 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 4, 5} : Finset (Fin 7)) by decide), gam7_t045]

lemma coneCol7_t045 (n : ℕ) : coneCol7 (gam7 n) ({0, 4, 5} : Finset (Fin 7)) = bt n 12 := by
  unfold coneCol7
  rw [ite_eq_left (show #({0, 4, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 4, 5} : Finset (Fin 7)) by decide), triCol7_t045]

lemma triCol7_t046 (n : ℕ) : triCol7 (gam7 n) ({0, 4, 6} : Finset (Fin 7)) = bt n 13 := by
  unfold triCol7
  rw [ite_eq_left (show (0 : Fin 7) ∈ ({0, 4, 6} : Finset (Fin 7)) by decide), gam7_t046]

lemma coneCol7_t046 (n : ℕ) : coneCol7 (gam7 n) ({0, 4, 6} : Finset (Fin 7)) = bt n 13 := by
  unfold coneCol7
  rw [ite_eq_left (show #({0, 4, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 4, 6} : Finset (Fin 7)) by decide), triCol7_t046]

lemma triCol7_t123 (n : ℕ) : triCol7 (gam7 n) ({1, 2, 3} : Finset (Fin 7)) = (bt n 5 + (bt n 1 + bt n 0)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({1, 2, 3} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (1 : Fin 7) ∉ ({2, 3} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (2 : Fin 7) ∉ ({3} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({1, 2, 3} : Finset (Fin 7)).erase 1) = ({0, 2, 3} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 2, 3} : Finset (Fin 7)).erase 2) = ({0, 1, 3} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 2, 3} : Finset (Fin 7)).erase 3) = ({0, 1, 2} : Finset (Fin 7)) by decide +kernel,
    gam7_t023, gam7_t013, gam7_t012]

lemma coneCol7_t123 (n : ℕ) : coneCol7 (gam7 n) ({1, 2, 3} : Finset (Fin 7)) = (bt n 5 + (bt n 1 + bt n 0)) % 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({1, 2, 3} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 2, 3} : Finset (Fin 7)) by decide), triCol7_t123]

lemma triCol7_t124 (n : ℕ) : triCol7 (gam7 n) ({1, 2, 4} : Finset (Fin 7)) = (bt n 6 + (bt n 2 + bt n 0)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({1, 2, 4} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (1 : Fin 7) ∉ ({2, 4} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (2 : Fin 7) ∉ ({4} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({1, 2, 4} : Finset (Fin 7)).erase 1) = ({0, 2, 4} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 2, 4} : Finset (Fin 7)).erase 2) = ({0, 1, 4} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 2, 4} : Finset (Fin 7)).erase 4) = ({0, 1, 2} : Finset (Fin 7)) by decide +kernel,
    gam7_t024, gam7_t014, gam7_t012]

lemma coneCol7_t124 (n : ℕ) : coneCol7 (gam7 n) ({1, 2, 4} : Finset (Fin 7)) = (bt n 6 + (bt n 2 + bt n 0)) % 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({1, 2, 4} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 2, 4} : Finset (Fin 7)) by decide), triCol7_t124]

lemma triCol7_t125 (n : ℕ) : triCol7 (gam7 n) ({1, 2, 5} : Finset (Fin 7)) = (bt n 7 + (bt n 3 + bt n 0)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({1, 2, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (1 : Fin 7) ∉ ({2, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (2 : Fin 7) ∉ ({5} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({1, 2, 5} : Finset (Fin 7)).erase 1) = ({0, 2, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 2, 5} : Finset (Fin 7)).erase 2) = ({0, 1, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 2, 5} : Finset (Fin 7)).erase 5) = ({0, 1, 2} : Finset (Fin 7)) by decide +kernel,
    gam7_t025, gam7_t015, gam7_t012]

lemma coneCol7_t125 (n : ℕ) : coneCol7 (gam7 n) ({1, 2, 5} : Finset (Fin 7)) = (bt n 7 + (bt n 3 + bt n 0)) % 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({1, 2, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 2, 5} : Finset (Fin 7)) by decide), triCol7_t125]

lemma triCol7_t126 (n : ℕ) : triCol7 (gam7 n) ({1, 2, 6} : Finset (Fin 7)) = (bt n 8 + (bt n 4 + bt n 0)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({1, 2, 6} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (1 : Fin 7) ∉ ({2, 6} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (2 : Fin 7) ∉ ({6} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({1, 2, 6} : Finset (Fin 7)).erase 1) = ({0, 2, 6} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 2, 6} : Finset (Fin 7)).erase 2) = ({0, 1, 6} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 2, 6} : Finset (Fin 7)).erase 6) = ({0, 1, 2} : Finset (Fin 7)) by decide +kernel,
    gam7_t026, gam7_t016, gam7_t012]

lemma coneCol7_t126 (n : ℕ) : coneCol7 (gam7 n) ({1, 2, 6} : Finset (Fin 7)) = (bt n 8 + (bt n 4 + bt n 0)) % 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({1, 2, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 2, 6} : Finset (Fin 7)) by decide), triCol7_t126]

lemma triCol7_t134 (n : ℕ) : triCol7 (gam7 n) ({1, 3, 4} : Finset (Fin 7)) = (bt n 9 + (bt n 2 + bt n 1)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({1, 3, 4} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (1 : Fin 7) ∉ ({3, 4} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (3 : Fin 7) ∉ ({4} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({1, 3, 4} : Finset (Fin 7)).erase 1) = ({0, 3, 4} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 3, 4} : Finset (Fin 7)).erase 3) = ({0, 1, 4} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 3, 4} : Finset (Fin 7)).erase 4) = ({0, 1, 3} : Finset (Fin 7)) by decide +kernel,
    gam7_t034, gam7_t014, gam7_t013]

lemma coneCol7_t134 (n : ℕ) : coneCol7 (gam7 n) ({1, 3, 4} : Finset (Fin 7)) = (bt n 9 + (bt n 2 + bt n 1)) % 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({1, 3, 4} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 3, 4} : Finset (Fin 7)) by decide), triCol7_t134]

lemma triCol7_t135 (n : ℕ) : triCol7 (gam7 n) ({1, 3, 5} : Finset (Fin 7)) = (bt n 10 + (bt n 3 + bt n 1)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({1, 3, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (1 : Fin 7) ∉ ({3, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (3 : Fin 7) ∉ ({5} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({1, 3, 5} : Finset (Fin 7)).erase 1) = ({0, 3, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 3, 5} : Finset (Fin 7)).erase 3) = ({0, 1, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 3, 5} : Finset (Fin 7)).erase 5) = ({0, 1, 3} : Finset (Fin 7)) by decide +kernel,
    gam7_t035, gam7_t015, gam7_t013]

lemma coneCol7_t135 (n : ℕ) : coneCol7 (gam7 n) ({1, 3, 5} : Finset (Fin 7)) = (bt n 10 + (bt n 3 + bt n 1)) % 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({1, 3, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 3, 5} : Finset (Fin 7)) by decide), triCol7_t135]

lemma triCol7_t136 (n : ℕ) : triCol7 (gam7 n) ({1, 3, 6} : Finset (Fin 7)) = (bt n 11 + (bt n 4 + bt n 1)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({1, 3, 6} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (1 : Fin 7) ∉ ({3, 6} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (3 : Fin 7) ∉ ({6} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({1, 3, 6} : Finset (Fin 7)).erase 1) = ({0, 3, 6} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 3, 6} : Finset (Fin 7)).erase 3) = ({0, 1, 6} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 3, 6} : Finset (Fin 7)).erase 6) = ({0, 1, 3} : Finset (Fin 7)) by decide +kernel,
    gam7_t036, gam7_t016, gam7_t013]

lemma coneCol7_t136 (n : ℕ) : coneCol7 (gam7 n) ({1, 3, 6} : Finset (Fin 7)) = (bt n 11 + (bt n 4 + bt n 1)) % 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({1, 3, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 3, 6} : Finset (Fin 7)) by decide), triCol7_t136]

lemma triCol7_t145 (n : ℕ) : triCol7 (gam7 n) ({1, 4, 5} : Finset (Fin 7)) = (bt n 12 + (bt n 3 + bt n 2)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({1, 4, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (1 : Fin 7) ∉ ({4, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (4 : Fin 7) ∉ ({5} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({1, 4, 5} : Finset (Fin 7)).erase 1) = ({0, 4, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 4, 5} : Finset (Fin 7)).erase 4) = ({0, 1, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 4, 5} : Finset (Fin 7)).erase 5) = ({0, 1, 4} : Finset (Fin 7)) by decide +kernel,
    gam7_t045, gam7_t015, gam7_t014]

lemma coneCol7_t145 (n : ℕ) : coneCol7 (gam7 n) ({1, 4, 5} : Finset (Fin 7)) = (bt n 12 + (bt n 3 + bt n 2)) % 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({1, 4, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 4, 5} : Finset (Fin 7)) by decide), triCol7_t145]

lemma triCol7_t146 (n : ℕ) : triCol7 (gam7 n) ({1, 4, 6} : Finset (Fin 7)) = (bt n 13 + (bt n 4 + bt n 2)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({1, 4, 6} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (1 : Fin 7) ∉ ({4, 6} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (4 : Fin 7) ∉ ({6} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({1, 4, 6} : Finset (Fin 7)).erase 1) = ({0, 4, 6} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 4, 6} : Finset (Fin 7)).erase 4) = ({0, 1, 6} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({1, 4, 6} : Finset (Fin 7)).erase 6) = ({0, 1, 4} : Finset (Fin 7)) by decide +kernel,
    gam7_t046, gam7_t016, gam7_t014]

lemma coneCol7_t146 (n : ℕ) : coneCol7 (gam7 n) ({1, 4, 6} : Finset (Fin 7)) = (bt n 13 + (bt n 4 + bt n 2)) % 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({1, 4, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 4, 6} : Finset (Fin 7)) by decide), triCol7_t146]

lemma triCol7_t234 (n : ℕ) : triCol7 (gam7 n) ({2, 3, 4} : Finset (Fin 7)) = (bt n 9 + (bt n 6 + bt n 5)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({2, 3, 4} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (2 : Fin 7) ∉ ({3, 4} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (3 : Fin 7) ∉ ({4} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({2, 3, 4} : Finset (Fin 7)).erase 2) = ({0, 3, 4} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({2, 3, 4} : Finset (Fin 7)).erase 3) = ({0, 2, 4} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({2, 3, 4} : Finset (Fin 7)).erase 4) = ({0, 2, 3} : Finset (Fin 7)) by decide +kernel,
    gam7_t034, gam7_t024, gam7_t023]

lemma coneCol7_t234 (n : ℕ) : coneCol7 (gam7 n) ({2, 3, 4} : Finset (Fin 7)) = (bt n 9 + (bt n 6 + bt n 5)) % 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({2, 3, 4} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({2, 3, 4} : Finset (Fin 7)) by decide), triCol7_t234]

lemma triCol7_t235 (n : ℕ) : triCol7 (gam7 n) ({2, 3, 5} : Finset (Fin 7)) = (bt n 10 + (bt n 7 + bt n 5)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({2, 3, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (2 : Fin 7) ∉ ({3, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (3 : Fin 7) ∉ ({5} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({2, 3, 5} : Finset (Fin 7)).erase 2) = ({0, 3, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({2, 3, 5} : Finset (Fin 7)).erase 3) = ({0, 2, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({2, 3, 5} : Finset (Fin 7)).erase 5) = ({0, 2, 3} : Finset (Fin 7)) by decide +kernel,
    gam7_t035, gam7_t025, gam7_t023]

lemma coneCol7_t235 (n : ℕ) : coneCol7 (gam7 n) ({2, 3, 5} : Finset (Fin 7)) = (bt n 10 + (bt n 7 + bt n 5)) % 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({2, 3, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({2, 3, 5} : Finset (Fin 7)) by decide), triCol7_t235]

lemma triCol7_t236 (n : ℕ) : triCol7 (gam7 n) ({2, 3, 6} : Finset (Fin 7)) = (bt n 11 + (bt n 8 + bt n 5)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({2, 3, 6} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (2 : Fin 7) ∉ ({3, 6} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (3 : Fin 7) ∉ ({6} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({2, 3, 6} : Finset (Fin 7)).erase 2) = ({0, 3, 6} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({2, 3, 6} : Finset (Fin 7)).erase 3) = ({0, 2, 6} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({2, 3, 6} : Finset (Fin 7)).erase 6) = ({0, 2, 3} : Finset (Fin 7)) by decide +kernel,
    gam7_t036, gam7_t026, gam7_t023]

lemma coneCol7_t236 (n : ℕ) : coneCol7 (gam7 n) ({2, 3, 6} : Finset (Fin 7)) = (bt n 11 + (bt n 8 + bt n 5)) % 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({2, 3, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({2, 3, 6} : Finset (Fin 7)) by decide), triCol7_t236]

lemma triCol7_t245 (n : ℕ) : triCol7 (gam7 n) ({2, 4, 5} : Finset (Fin 7)) = (bt n 12 + (bt n 7 + bt n 6)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({2, 4, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (2 : Fin 7) ∉ ({4, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (4 : Fin 7) ∉ ({5} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({2, 4, 5} : Finset (Fin 7)).erase 2) = ({0, 4, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({2, 4, 5} : Finset (Fin 7)).erase 4) = ({0, 2, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({2, 4, 5} : Finset (Fin 7)).erase 5) = ({0, 2, 4} : Finset (Fin 7)) by decide +kernel,
    gam7_t045, gam7_t025, gam7_t024]

lemma coneCol7_t245 (n : ℕ) : coneCol7 (gam7 n) ({2, 4, 5} : Finset (Fin 7)) = (bt n 12 + (bt n 7 + bt n 6)) % 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({2, 4, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({2, 4, 5} : Finset (Fin 7)) by decide), triCol7_t245]

lemma triCol7_t246 (n : ℕ) : triCol7 (gam7 n) ({2, 4, 6} : Finset (Fin 7)) = (bt n 13 + (bt n 8 + bt n 6)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({2, 4, 6} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (2 : Fin 7) ∉ ({4, 6} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (4 : Fin 7) ∉ ({6} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({2, 4, 6} : Finset (Fin 7)).erase 2) = ({0, 4, 6} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({2, 4, 6} : Finset (Fin 7)).erase 4) = ({0, 2, 6} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({2, 4, 6} : Finset (Fin 7)).erase 6) = ({0, 2, 4} : Finset (Fin 7)) by decide +kernel,
    gam7_t046, gam7_t026, gam7_t024]

lemma coneCol7_t246 (n : ℕ) : coneCol7 (gam7 n) ({2, 4, 6} : Finset (Fin 7)) = (bt n 13 + (bt n 8 + bt n 6)) % 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({2, 4, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({2, 4, 6} : Finset (Fin 7)) by decide), triCol7_t246]

lemma triCol7_t345 (n : ℕ) : triCol7 (gam7 n) ({3, 4, 5} : Finset (Fin 7)) = (bt n 12 + (bt n 10 + bt n 9)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({3, 4, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (3 : Fin 7) ∉ ({4, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (4 : Fin 7) ∉ ({5} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({3, 4, 5} : Finset (Fin 7)).erase 3) = ({0, 4, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({3, 4, 5} : Finset (Fin 7)).erase 4) = ({0, 3, 5} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({3, 4, 5} : Finset (Fin 7)).erase 5) = ({0, 3, 4} : Finset (Fin 7)) by decide +kernel,
    gam7_t045, gam7_t035, gam7_t034]

lemma coneCol7_t345 (n : ℕ) : coneCol7 (gam7 n) ({3, 4, 5} : Finset (Fin 7)) = (bt n 12 + (bt n 10 + bt n 9)) % 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({3, 4, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({3, 4, 5} : Finset (Fin 7)) by decide), triCol7_t345]

lemma triCol7_t346 (n : ℕ) : triCol7 (gam7 n) ({3, 4, 6} : Finset (Fin 7)) = (bt n 13 + (bt n 11 + bt n 9)) % 2 := by
  unfold triCol7
  rw [ite_eq_right (show (0 : Fin 7) ∉ ({3, 4, 6} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (3 : Fin 7) ∉ ({4, 6} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (4 : Fin 7) ∉ ({6} : Finset (Fin 7)) by decide), Finset.sum_singleton,
    show insert (0 : Fin 7) (({3, 4, 6} : Finset (Fin 7)).erase 3) = ({0, 4, 6} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({3, 4, 6} : Finset (Fin 7)).erase 4) = ({0, 3, 6} : Finset (Fin 7)) by decide +kernel, show insert (0 : Fin 7) (({3, 4, 6} : Finset (Fin 7)).erase 6) = ({0, 3, 4} : Finset (Fin 7)) by decide +kernel,
    gam7_t046, gam7_t036, gam7_t034]

lemma coneCol7_t346 (n : ℕ) : coneCol7 (gam7 n) ({3, 4, 6} : Finset (Fin 7)) = (bt n 13 + (bt n 11 + bt n 9)) % 2 := by
  unfold coneCol7
  rw [ite_eq_left (show #({3, 4, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({3, 4, 6} : Finset (Fin 7)) by decide), triCol7_t346]

lemma erase_sel7_T0123 : ({0, 1, 2, 3} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 3} : Finset (Fin 7)) 0) = ({1, 2, 3} : Finset (Fin 7)) ∧ ({0, 1, 2, 3} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 3} : Finset (Fin 7)) 1) = ({0, 2, 3} : Finset (Fin 7)) ∧
    ({0, 1, 2, 3} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 3} : Finset (Fin 7)) 2) = ({0, 1, 3} : Finset (Fin 7)) ∧ ({0, 1, 2, 3} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 3} : Finset (Fin 7)) 3) = ({0, 1, 2} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T0123 (n : ℕ) : coneCol7 (gam7 n) ({0, 1, 2, 3} : Finset (Fin 7)) = (((bt n 5 + (bt n 1 + bt n 0)) % 2) + (bt n 1)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({0, 1, 2, 3} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 2, 3} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 1, 2, 3} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 2, 3} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T0123.1, erase_sel7_T0123.2.2.1, triCol7_t123, triCol7_t013]

lemma erase_sel7_T0124 : ({0, 1, 2, 4} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 4} : Finset (Fin 7)) 0) = ({1, 2, 4} : Finset (Fin 7)) ∧ ({0, 1, 2, 4} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 4} : Finset (Fin 7)) 1) = ({0, 2, 4} : Finset (Fin 7)) ∧
    ({0, 1, 2, 4} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 4} : Finset (Fin 7)) 2) = ({0, 1, 4} : Finset (Fin 7)) ∧ ({0, 1, 2, 4} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 4} : Finset (Fin 7)) 3) = ({0, 1, 2} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T0124 (n : ℕ) : coneCol7 (gam7 n) ({0, 1, 2, 4} : Finset (Fin 7)) = (((bt n 6 + (bt n 2 + bt n 0)) % 2) + (bt n 2)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({0, 1, 2, 4} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 2, 4} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 1, 2, 4} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 2, 4} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T0124.1, erase_sel7_T0124.2.2.1, triCol7_t124, triCol7_t014]

lemma erase_sel7_T0125 : ({0, 1, 2, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 5} : Finset (Fin 7)) 0) = ({1, 2, 5} : Finset (Fin 7)) ∧ ({0, 1, 2, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 5} : Finset (Fin 7)) 1) = ({0, 2, 5} : Finset (Fin 7)) ∧
    ({0, 1, 2, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 5} : Finset (Fin 7)) 2) = ({0, 1, 5} : Finset (Fin 7)) ∧ ({0, 1, 2, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 5} : Finset (Fin 7)) 3) = ({0, 1, 2} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T0125 (n : ℕ) : coneCol7 (gam7 n) ({0, 1, 2, 5} : Finset (Fin 7)) = (((bt n 7 + (bt n 3 + bt n 0)) % 2) + (bt n 3)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({0, 1, 2, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 2, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 1, 2, 5} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 2, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T0125.1, erase_sel7_T0125.2.2.1, triCol7_t125, triCol7_t015]

lemma erase_sel7_T0126 : ({0, 1, 2, 6} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 6} : Finset (Fin 7)) 0) = ({1, 2, 6} : Finset (Fin 7)) ∧ ({0, 1, 2, 6} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 6} : Finset (Fin 7)) 1) = ({0, 2, 6} : Finset (Fin 7)) ∧
    ({0, 1, 2, 6} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 6} : Finset (Fin 7)) 2) = ({0, 1, 6} : Finset (Fin 7)) ∧ ({0, 1, 2, 6} : Finset (Fin 7)).erase (sel7 ({0, 1, 2, 6} : Finset (Fin 7)) 3) = ({0, 1, 2} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T0126 (n : ℕ) : coneCol7 (gam7 n) ({0, 1, 2, 6} : Finset (Fin 7)) = (((bt n 8 + (bt n 4 + bt n 0)) % 2) + (bt n 4)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({0, 1, 2, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 2, 6} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 1, 2, 6} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 2, 6} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T0126.1, erase_sel7_T0126.2.2.1, triCol7_t126, triCol7_t016]

lemma erase_sel7_T0134 : ({0, 1, 3, 4} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 4} : Finset (Fin 7)) 0) = ({1, 3, 4} : Finset (Fin 7)) ∧ ({0, 1, 3, 4} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 4} : Finset (Fin 7)) 1) = ({0, 3, 4} : Finset (Fin 7)) ∧
    ({0, 1, 3, 4} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 4} : Finset (Fin 7)) 2) = ({0, 1, 4} : Finset (Fin 7)) ∧ ({0, 1, 3, 4} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 4} : Finset (Fin 7)) 3) = ({0, 1, 3} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T0134 (n : ℕ) : coneCol7 (gam7 n) ({0, 1, 3, 4} : Finset (Fin 7)) = (((bt n 9 + (bt n 2 + bt n 1)) % 2) + (bt n 2)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({0, 1, 3, 4} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 3, 4} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 1, 3, 4} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 3, 4} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T0134.1, erase_sel7_T0134.2.2.1, triCol7_t134, triCol7_t014]

lemma erase_sel7_T0135 : ({0, 1, 3, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 5} : Finset (Fin 7)) 0) = ({1, 3, 5} : Finset (Fin 7)) ∧ ({0, 1, 3, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 5} : Finset (Fin 7)) 1) = ({0, 3, 5} : Finset (Fin 7)) ∧
    ({0, 1, 3, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 5} : Finset (Fin 7)) 2) = ({0, 1, 5} : Finset (Fin 7)) ∧ ({0, 1, 3, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 5} : Finset (Fin 7)) 3) = ({0, 1, 3} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T0135 (n : ℕ) : coneCol7 (gam7 n) ({0, 1, 3, 5} : Finset (Fin 7)) = (((bt n 10 + (bt n 3 + bt n 1)) % 2) + (bt n 3)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({0, 1, 3, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 3, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 1, 3, 5} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 3, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T0135.1, erase_sel7_T0135.2.2.1, triCol7_t135, triCol7_t015]

lemma erase_sel7_T0136 : ({0, 1, 3, 6} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 6} : Finset (Fin 7)) 0) = ({1, 3, 6} : Finset (Fin 7)) ∧ ({0, 1, 3, 6} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 6} : Finset (Fin 7)) 1) = ({0, 3, 6} : Finset (Fin 7)) ∧
    ({0, 1, 3, 6} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 6} : Finset (Fin 7)) 2) = ({0, 1, 6} : Finset (Fin 7)) ∧ ({0, 1, 3, 6} : Finset (Fin 7)).erase (sel7 ({0, 1, 3, 6} : Finset (Fin 7)) 3) = ({0, 1, 3} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T0136 (n : ℕ) : coneCol7 (gam7 n) ({0, 1, 3, 6} : Finset (Fin 7)) = (((bt n 11 + (bt n 4 + bt n 1)) % 2) + (bt n 4)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({0, 1, 3, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 3, 6} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 1, 3, 6} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 3, 6} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T0136.1, erase_sel7_T0136.2.2.1, triCol7_t136, triCol7_t016]

lemma erase_sel7_T0145 : ({0, 1, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 4, 5} : Finset (Fin 7)) 0) = ({1, 4, 5} : Finset (Fin 7)) ∧ ({0, 1, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 4, 5} : Finset (Fin 7)) 1) = ({0, 4, 5} : Finset (Fin 7)) ∧
    ({0, 1, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 4, 5} : Finset (Fin 7)) 2) = ({0, 1, 5} : Finset (Fin 7)) ∧ ({0, 1, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 1, 4, 5} : Finset (Fin 7)) 3) = ({0, 1, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T0145 (n : ℕ) : coneCol7 (gam7 n) ({0, 1, 4, 5} : Finset (Fin 7)) = (((bt n 12 + (bt n 3 + bt n 2)) % 2) + (bt n 3)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({0, 1, 4, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 4, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 1, 4, 5} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 4, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T0145.1, erase_sel7_T0145.2.2.1, triCol7_t145, triCol7_t015]

lemma erase_sel7_T0146 : ({0, 1, 4, 6} : Finset (Fin 7)).erase (sel7 ({0, 1, 4, 6} : Finset (Fin 7)) 0) = ({1, 4, 6} : Finset (Fin 7)) ∧ ({0, 1, 4, 6} : Finset (Fin 7)).erase (sel7 ({0, 1, 4, 6} : Finset (Fin 7)) 1) = ({0, 4, 6} : Finset (Fin 7)) ∧
    ({0, 1, 4, 6} : Finset (Fin 7)).erase (sel7 ({0, 1, 4, 6} : Finset (Fin 7)) 2) = ({0, 1, 6} : Finset (Fin 7)) ∧ ({0, 1, 4, 6} : Finset (Fin 7)).erase (sel7 ({0, 1, 4, 6} : Finset (Fin 7)) 3) = ({0, 1, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T0146 (n : ℕ) : coneCol7 (gam7 n) ({0, 1, 4, 6} : Finset (Fin 7)) = (((bt n 13 + (bt n 4 + bt n 2)) % 2) + (bt n 4)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({0, 1, 4, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 4, 6} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 1, 4, 6} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 1, 4, 6} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T0146.1, erase_sel7_T0146.2.2.1, triCol7_t146, triCol7_t016]

lemma erase_sel7_T0234 : ({0, 2, 3, 4} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 4} : Finset (Fin 7)) 0) = ({2, 3, 4} : Finset (Fin 7)) ∧ ({0, 2, 3, 4} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 4} : Finset (Fin 7)) 1) = ({0, 3, 4} : Finset (Fin 7)) ∧
    ({0, 2, 3, 4} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 4} : Finset (Fin 7)) 2) = ({0, 2, 4} : Finset (Fin 7)) ∧ ({0, 2, 3, 4} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 4} : Finset (Fin 7)) 3) = ({0, 2, 3} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T0234 (n : ℕ) : coneCol7 (gam7 n) ({0, 2, 3, 4} : Finset (Fin 7)) = (((bt n 9 + (bt n 6 + bt n 5)) % 2) + (bt n 6)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({0, 2, 3, 4} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 2, 3, 4} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 2, 3, 4} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 2, 3, 4} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T0234.1, erase_sel7_T0234.2.2.1, triCol7_t234, triCol7_t024]

lemma erase_sel7_T0235 : ({0, 2, 3, 5} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 5} : Finset (Fin 7)) 0) = ({2, 3, 5} : Finset (Fin 7)) ∧ ({0, 2, 3, 5} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 5} : Finset (Fin 7)) 1) = ({0, 3, 5} : Finset (Fin 7)) ∧
    ({0, 2, 3, 5} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 5} : Finset (Fin 7)) 2) = ({0, 2, 5} : Finset (Fin 7)) ∧ ({0, 2, 3, 5} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 5} : Finset (Fin 7)) 3) = ({0, 2, 3} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T0235 (n : ℕ) : coneCol7 (gam7 n) ({0, 2, 3, 5} : Finset (Fin 7)) = (((bt n 10 + (bt n 7 + bt n 5)) % 2) + (bt n 7)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({0, 2, 3, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 2, 3, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 2, 3, 5} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 2, 3, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T0235.1, erase_sel7_T0235.2.2.1, triCol7_t235, triCol7_t025]

lemma erase_sel7_T0236 : ({0, 2, 3, 6} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 6} : Finset (Fin 7)) 0) = ({2, 3, 6} : Finset (Fin 7)) ∧ ({0, 2, 3, 6} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 6} : Finset (Fin 7)) 1) = ({0, 3, 6} : Finset (Fin 7)) ∧
    ({0, 2, 3, 6} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 6} : Finset (Fin 7)) 2) = ({0, 2, 6} : Finset (Fin 7)) ∧ ({0, 2, 3, 6} : Finset (Fin 7)).erase (sel7 ({0, 2, 3, 6} : Finset (Fin 7)) 3) = ({0, 2, 3} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T0236 (n : ℕ) : coneCol7 (gam7 n) ({0, 2, 3, 6} : Finset (Fin 7)) = (((bt n 11 + (bt n 8 + bt n 5)) % 2) + (bt n 8)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({0, 2, 3, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 2, 3, 6} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 2, 3, 6} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 2, 3, 6} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T0236.1, erase_sel7_T0236.2.2.1, triCol7_t236, triCol7_t026]

lemma erase_sel7_T0245 : ({0, 2, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 2, 4, 5} : Finset (Fin 7)) 0) = ({2, 4, 5} : Finset (Fin 7)) ∧ ({0, 2, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 2, 4, 5} : Finset (Fin 7)) 1) = ({0, 4, 5} : Finset (Fin 7)) ∧
    ({0, 2, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 2, 4, 5} : Finset (Fin 7)) 2) = ({0, 2, 5} : Finset (Fin 7)) ∧ ({0, 2, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 2, 4, 5} : Finset (Fin 7)) 3) = ({0, 2, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T0245 (n : ℕ) : coneCol7 (gam7 n) ({0, 2, 4, 5} : Finset (Fin 7)) = (((bt n 12 + (bt n 7 + bt n 6)) % 2) + (bt n 7)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({0, 2, 4, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 2, 4, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 2, 4, 5} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 2, 4, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T0245.1, erase_sel7_T0245.2.2.1, triCol7_t245, triCol7_t025]

lemma erase_sel7_T0246 : ({0, 2, 4, 6} : Finset (Fin 7)).erase (sel7 ({0, 2, 4, 6} : Finset (Fin 7)) 0) = ({2, 4, 6} : Finset (Fin 7)) ∧ ({0, 2, 4, 6} : Finset (Fin 7)).erase (sel7 ({0, 2, 4, 6} : Finset (Fin 7)) 1) = ({0, 4, 6} : Finset (Fin 7)) ∧
    ({0, 2, 4, 6} : Finset (Fin 7)).erase (sel7 ({0, 2, 4, 6} : Finset (Fin 7)) 2) = ({0, 2, 6} : Finset (Fin 7)) ∧ ({0, 2, 4, 6} : Finset (Fin 7)).erase (sel7 ({0, 2, 4, 6} : Finset (Fin 7)) 3) = ({0, 2, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T0246 (n : ℕ) : coneCol7 (gam7 n) ({0, 2, 4, 6} : Finset (Fin 7)) = (((bt n 13 + (bt n 8 + bt n 6)) % 2) + (bt n 8)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({0, 2, 4, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 2, 4, 6} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 2, 4, 6} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 2, 4, 6} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T0246.1, erase_sel7_T0246.2.2.1, triCol7_t246, triCol7_t026]

lemma erase_sel7_T0345 : ({0, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 3, 4, 5} : Finset (Fin 7)) 0) = ({3, 4, 5} : Finset (Fin 7)) ∧ ({0, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 3, 4, 5} : Finset (Fin 7)) 1) = ({0, 4, 5} : Finset (Fin 7)) ∧
    ({0, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 3, 4, 5} : Finset (Fin 7)) 2) = ({0, 3, 5} : Finset (Fin 7)) ∧ ({0, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({0, 3, 4, 5} : Finset (Fin 7)) 3) = ({0, 3, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T0345 (n : ℕ) : coneCol7 (gam7 n) ({0, 3, 4, 5} : Finset (Fin 7)) = (((bt n 12 + (bt n 10 + bt n 9)) % 2) + (bt n 10)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({0, 3, 4, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 3, 4, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 3, 4, 5} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 3, 4, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T0345.1, erase_sel7_T0345.2.2.1, triCol7_t345, triCol7_t035]

lemma erase_sel7_T0346 : ({0, 3, 4, 6} : Finset (Fin 7)).erase (sel7 ({0, 3, 4, 6} : Finset (Fin 7)) 0) = ({3, 4, 6} : Finset (Fin 7)) ∧ ({0, 3, 4, 6} : Finset (Fin 7)).erase (sel7 ({0, 3, 4, 6} : Finset (Fin 7)) 1) = ({0, 4, 6} : Finset (Fin 7)) ∧
    ({0, 3, 4, 6} : Finset (Fin 7)).erase (sel7 ({0, 3, 4, 6} : Finset (Fin 7)) 2) = ({0, 3, 6} : Finset (Fin 7)) ∧ ({0, 3, 4, 6} : Finset (Fin 7)).erase (sel7 ({0, 3, 4, 6} : Finset (Fin 7)) 3) = ({0, 3, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T0346 (n : ℕ) : coneCol7 (gam7 n) ({0, 3, 4, 6} : Finset (Fin 7)) = (((bt n 13 + (bt n 11 + bt n 9)) % 2) + (bt n 11)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({0, 3, 4, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 3, 4, 6} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({0, 3, 4, 6} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({0, 3, 4, 6} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T0346.1, erase_sel7_T0346.2.2.1, triCol7_t346, triCol7_t036]

lemma erase_sel7_T1234 : ({1, 2, 3, 4} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 4} : Finset (Fin 7)) 0) = ({2, 3, 4} : Finset (Fin 7)) ∧ ({1, 2, 3, 4} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 4} : Finset (Fin 7)) 1) = ({1, 3, 4} : Finset (Fin 7)) ∧
    ({1, 2, 3, 4} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 4} : Finset (Fin 7)) 2) = ({1, 2, 4} : Finset (Fin 7)) ∧ ({1, 2, 3, 4} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 4} : Finset (Fin 7)) 3) = ({1, 2, 3} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T1234 (n : ℕ) : coneCol7 (gam7 n) ({1, 2, 3, 4} : Finset (Fin 7)) = (((bt n 9 + (bt n 6 + bt n 5)) % 2) + ((bt n 6 + (bt n 2 + bt n 0)) % 2)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({1, 2, 3, 4} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 2, 3, 4} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({1, 2, 3, 4} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 2, 3, 4} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T1234.1, erase_sel7_T1234.2.2.1, triCol7_t234, triCol7_t124]

lemma erase_sel7_T1235 : ({1, 2, 3, 5} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 5} : Finset (Fin 7)) 0) = ({2, 3, 5} : Finset (Fin 7)) ∧ ({1, 2, 3, 5} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 5} : Finset (Fin 7)) 1) = ({1, 3, 5} : Finset (Fin 7)) ∧
    ({1, 2, 3, 5} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 5} : Finset (Fin 7)) 2) = ({1, 2, 5} : Finset (Fin 7)) ∧ ({1, 2, 3, 5} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 5} : Finset (Fin 7)) 3) = ({1, 2, 3} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T1235 (n : ℕ) : coneCol7 (gam7 n) ({1, 2, 3, 5} : Finset (Fin 7)) = (((bt n 10 + (bt n 7 + bt n 5)) % 2) + ((bt n 7 + (bt n 3 + bt n 0)) % 2)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({1, 2, 3, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 2, 3, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({1, 2, 3, 5} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 2, 3, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T1235.1, erase_sel7_T1235.2.2.1, triCol7_t235, triCol7_t125]

lemma erase_sel7_T1236 : ({1, 2, 3, 6} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 6} : Finset (Fin 7)) 0) = ({2, 3, 6} : Finset (Fin 7)) ∧ ({1, 2, 3, 6} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 6} : Finset (Fin 7)) 1) = ({1, 3, 6} : Finset (Fin 7)) ∧
    ({1, 2, 3, 6} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 6} : Finset (Fin 7)) 2) = ({1, 2, 6} : Finset (Fin 7)) ∧ ({1, 2, 3, 6} : Finset (Fin 7)).erase (sel7 ({1, 2, 3, 6} : Finset (Fin 7)) 3) = ({1, 2, 3} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T1236 (n : ℕ) : coneCol7 (gam7 n) ({1, 2, 3, 6} : Finset (Fin 7)) = (((bt n 11 + (bt n 8 + bt n 5)) % 2) + ((bt n 8 + (bt n 4 + bt n 0)) % 2)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({1, 2, 3, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 2, 3, 6} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({1, 2, 3, 6} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 2, 3, 6} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T1236.1, erase_sel7_T1236.2.2.1, triCol7_t236, triCol7_t126]

lemma erase_sel7_T1245 : ({1, 2, 4, 5} : Finset (Fin 7)).erase (sel7 ({1, 2, 4, 5} : Finset (Fin 7)) 0) = ({2, 4, 5} : Finset (Fin 7)) ∧ ({1, 2, 4, 5} : Finset (Fin 7)).erase (sel7 ({1, 2, 4, 5} : Finset (Fin 7)) 1) = ({1, 4, 5} : Finset (Fin 7)) ∧
    ({1, 2, 4, 5} : Finset (Fin 7)).erase (sel7 ({1, 2, 4, 5} : Finset (Fin 7)) 2) = ({1, 2, 5} : Finset (Fin 7)) ∧ ({1, 2, 4, 5} : Finset (Fin 7)).erase (sel7 ({1, 2, 4, 5} : Finset (Fin 7)) 3) = ({1, 2, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T1245 (n : ℕ) : coneCol7 (gam7 n) ({1, 2, 4, 5} : Finset (Fin 7)) = (((bt n 12 + (bt n 7 + bt n 6)) % 2) + ((bt n 7 + (bt n 3 + bt n 0)) % 2)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({1, 2, 4, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 2, 4, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({1, 2, 4, 5} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 2, 4, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T1245.1, erase_sel7_T1245.2.2.1, triCol7_t245, triCol7_t125]

lemma erase_sel7_T1246 : ({1, 2, 4, 6} : Finset (Fin 7)).erase (sel7 ({1, 2, 4, 6} : Finset (Fin 7)) 0) = ({2, 4, 6} : Finset (Fin 7)) ∧ ({1, 2, 4, 6} : Finset (Fin 7)).erase (sel7 ({1, 2, 4, 6} : Finset (Fin 7)) 1) = ({1, 4, 6} : Finset (Fin 7)) ∧
    ({1, 2, 4, 6} : Finset (Fin 7)).erase (sel7 ({1, 2, 4, 6} : Finset (Fin 7)) 2) = ({1, 2, 6} : Finset (Fin 7)) ∧ ({1, 2, 4, 6} : Finset (Fin 7)).erase (sel7 ({1, 2, 4, 6} : Finset (Fin 7)) 3) = ({1, 2, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T1246 (n : ℕ) : coneCol7 (gam7 n) ({1, 2, 4, 6} : Finset (Fin 7)) = (((bt n 13 + (bt n 8 + bt n 6)) % 2) + ((bt n 8 + (bt n 4 + bt n 0)) % 2)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({1, 2, 4, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 2, 4, 6} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({1, 2, 4, 6} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 2, 4, 6} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T1246.1, erase_sel7_T1246.2.2.1, triCol7_t246, triCol7_t126]

lemma erase_sel7_T1345 : ({1, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({1, 3, 4, 5} : Finset (Fin 7)) 0) = ({3, 4, 5} : Finset (Fin 7)) ∧ ({1, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({1, 3, 4, 5} : Finset (Fin 7)) 1) = ({1, 4, 5} : Finset (Fin 7)) ∧
    ({1, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({1, 3, 4, 5} : Finset (Fin 7)) 2) = ({1, 3, 5} : Finset (Fin 7)) ∧ ({1, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({1, 3, 4, 5} : Finset (Fin 7)) 3) = ({1, 3, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T1345 (n : ℕ) : coneCol7 (gam7 n) ({1, 3, 4, 5} : Finset (Fin 7)) = (((bt n 12 + (bt n 10 + bt n 9)) % 2) + ((bt n 10 + (bt n 3 + bt n 1)) % 2)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({1, 3, 4, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 3, 4, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({1, 3, 4, 5} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 3, 4, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T1345.1, erase_sel7_T1345.2.2.1, triCol7_t345, triCol7_t135]

lemma erase_sel7_T1346 : ({1, 3, 4, 6} : Finset (Fin 7)).erase (sel7 ({1, 3, 4, 6} : Finset (Fin 7)) 0) = ({3, 4, 6} : Finset (Fin 7)) ∧ ({1, 3, 4, 6} : Finset (Fin 7)).erase (sel7 ({1, 3, 4, 6} : Finset (Fin 7)) 1) = ({1, 4, 6} : Finset (Fin 7)) ∧
    ({1, 3, 4, 6} : Finset (Fin 7)).erase (sel7 ({1, 3, 4, 6} : Finset (Fin 7)) 2) = ({1, 3, 6} : Finset (Fin 7)) ∧ ({1, 3, 4, 6} : Finset (Fin 7)).erase (sel7 ({1, 3, 4, 6} : Finset (Fin 7)) 3) = ({1, 3, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T1346 (n : ℕ) : coneCol7 (gam7 n) ({1, 3, 4, 6} : Finset (Fin 7)) = (((bt n 13 + (bt n 11 + bt n 9)) % 2) + ((bt n 11 + (bt n 4 + bt n 1)) % 2)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({1, 3, 4, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 3, 4, 6} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({1, 3, 4, 6} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({1, 3, 4, 6} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T1346.1, erase_sel7_T1346.2.2.1, triCol7_t346, triCol7_t136]

lemma erase_sel7_T2345 : ({2, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({2, 3, 4, 5} : Finset (Fin 7)) 0) = ({3, 4, 5} : Finset (Fin 7)) ∧ ({2, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({2, 3, 4, 5} : Finset (Fin 7)) 1) = ({2, 4, 5} : Finset (Fin 7)) ∧
    ({2, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({2, 3, 4, 5} : Finset (Fin 7)) 2) = ({2, 3, 5} : Finset (Fin 7)) ∧ ({2, 3, 4, 5} : Finset (Fin 7)).erase (sel7 ({2, 3, 4, 5} : Finset (Fin 7)) 3) = ({2, 3, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T2345 (n : ℕ) : coneCol7 (gam7 n) ({2, 3, 4, 5} : Finset (Fin 7)) = (((bt n 12 + (bt n 10 + bt n 9)) % 2) + ((bt n 10 + (bt n 7 + bt n 5)) % 2)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({2, 3, 4, 5} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({2, 3, 4, 5} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({2, 3, 4, 5} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({2, 3, 4, 5} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T2345.1, erase_sel7_T2345.2.2.1, triCol7_t345, triCol7_t235]

lemma erase_sel7_T2346 : ({2, 3, 4, 6} : Finset (Fin 7)).erase (sel7 ({2, 3, 4, 6} : Finset (Fin 7)) 0) = ({3, 4, 6} : Finset (Fin 7)) ∧ ({2, 3, 4, 6} : Finset (Fin 7)).erase (sel7 ({2, 3, 4, 6} : Finset (Fin 7)) 1) = ({2, 4, 6} : Finset (Fin 7)) ∧
    ({2, 3, 4, 6} : Finset (Fin 7)).erase (sel7 ({2, 3, 4, 6} : Finset (Fin 7)) 2) = ({2, 3, 6} : Finset (Fin 7)) ∧ ({2, 3, 4, 6} : Finset (Fin 7)).erase (sel7 ({2, 3, 4, 6} : Finset (Fin 7)) 3) = ({2, 3, 4} : Finset (Fin 7)) := by
  decide +kernel

lemma coneCol7_T2346 (n : ℕ) : coneCol7 (gam7 n) ({2, 3, 4, 6} : Finset (Fin 7)) = (((bt n 13 + (bt n 11 + bt n 9)) % 2) + ((bt n 11 + (bt n 8 + bt n 5)) % 2)) % 2 := by
  unfold coneCol7
  rw [ite_eq_right (show ¬ (#({2, 3, 4, 6} : Finset (Fin 7)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({2, 3, 4, 6} : Finset (Fin 7))) by decide),
    ite_eq_left (show #({2, 3, 4, 6} : Finset (Fin 7)) = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ ({2, 3, 4, 6} : Finset (Fin 7)) by decide)]
  unfold tetCol7
  rw [erase_sel7_T2346.1, erase_sel7_T2346.2.2.1, triCol7_t346, triCol7_t236]

lemma image_sel7_S01235 : (({0, 1, 2} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 5} : Finset (Fin 7)))) = ({0, 1, 2} : Finset (Fin 7)) ∧
    (({0, 1, 3} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 5} : Finset (Fin 7)))) = ({0, 1, 3} : Finset (Fin 7)) ∧
    (({0, 1, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 5} : Finset (Fin 7)))) = ({0, 1, 5} : Finset (Fin 7)) ∧
    (({0, 2, 3} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 5} : Finset (Fin 7)))) = ({0, 2, 3} : Finset (Fin 7)) ∧
    (({0, 2, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 5} : Finset (Fin 7)))) = ({0, 2, 5} : Finset (Fin 7)) ∧
    (({0, 3, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 5} : Finset (Fin 7)))) = ({0, 3, 5} : Finset (Fin 7)) := by
  decide +kernel

lemma image_sel7_S01236 : (({0, 1, 2} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 6} : Finset (Fin 7)))) = ({0, 1, 2} : Finset (Fin 7)) ∧
    (({0, 1, 3} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 6} : Finset (Fin 7)))) = ({0, 1, 3} : Finset (Fin 7)) ∧
    (({0, 1, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 6} : Finset (Fin 7)))) = ({0, 1, 6} : Finset (Fin 7)) ∧
    (({0, 2, 3} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 6} : Finset (Fin 7)))) = ({0, 2, 3} : Finset (Fin 7)) ∧
    (({0, 2, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 6} : Finset (Fin 7)))) = ({0, 2, 6} : Finset (Fin 7)) ∧
    (({0, 3, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 3, 6} : Finset (Fin 7)))) = ({0, 3, 6} : Finset (Fin 7)) := by
  decide +kernel

lemma image_sel7_S01245 : (({0, 1, 2} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 5} : Finset (Fin 7)))) = ({0, 1, 2} : Finset (Fin 7)) ∧
    (({0, 1, 3} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 5} : Finset (Fin 7)))) = ({0, 1, 4} : Finset (Fin 7)) ∧
    (({0, 1, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 5} : Finset (Fin 7)))) = ({0, 1, 5} : Finset (Fin 7)) ∧
    (({0, 2, 3} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 5} : Finset (Fin 7)))) = ({0, 2, 4} : Finset (Fin 7)) ∧
    (({0, 2, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 5} : Finset (Fin 7)))) = ({0, 2, 5} : Finset (Fin 7)) ∧
    (({0, 3, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 5} : Finset (Fin 7)))) = ({0, 4, 5} : Finset (Fin 7)) := by
  decide +kernel

lemma image_sel7_S01246 : (({0, 1, 2} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 6} : Finset (Fin 7)))) = ({0, 1, 2} : Finset (Fin 7)) ∧
    (({0, 1, 3} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 6} : Finset (Fin 7)))) = ({0, 1, 4} : Finset (Fin 7)) ∧
    (({0, 1, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 6} : Finset (Fin 7)))) = ({0, 1, 6} : Finset (Fin 7)) ∧
    (({0, 2, 3} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 6} : Finset (Fin 7)))) = ({0, 2, 4} : Finset (Fin 7)) ∧
    (({0, 2, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 6} : Finset (Fin 7)))) = ({0, 2, 6} : Finset (Fin 7)) ∧
    (({0, 3, 4} : Finset ℕ).image (sel7 ({0, 1, 2, 4, 6} : Finset (Fin 7)))) = ({0, 4, 6} : Finset (Fin 7)) := by
  decide +kernel

lemma image_sel7_S01345 : (({0, 1, 2} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 5} : Finset (Fin 7)))) = ({0, 1, 3} : Finset (Fin 7)) ∧
    (({0, 1, 3} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 5} : Finset (Fin 7)))) = ({0, 1, 4} : Finset (Fin 7)) ∧
    (({0, 1, 4} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 5} : Finset (Fin 7)))) = ({0, 1, 5} : Finset (Fin 7)) ∧
    (({0, 2, 3} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 5} : Finset (Fin 7)))) = ({0, 3, 4} : Finset (Fin 7)) ∧
    (({0, 2, 4} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 5} : Finset (Fin 7)))) = ({0, 3, 5} : Finset (Fin 7)) ∧
    (({0, 3, 4} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 5} : Finset (Fin 7)))) = ({0, 4, 5} : Finset (Fin 7)) := by
  decide +kernel

lemma image_sel7_S01346 : (({0, 1, 2} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 6} : Finset (Fin 7)))) = ({0, 1, 3} : Finset (Fin 7)) ∧
    (({0, 1, 3} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 6} : Finset (Fin 7)))) = ({0, 1, 4} : Finset (Fin 7)) ∧
    (({0, 1, 4} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 6} : Finset (Fin 7)))) = ({0, 1, 6} : Finset (Fin 7)) ∧
    (({0, 2, 3} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 6} : Finset (Fin 7)))) = ({0, 3, 4} : Finset (Fin 7)) ∧
    (({0, 2, 4} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 6} : Finset (Fin 7)))) = ({0, 3, 6} : Finset (Fin 7)) ∧
    (({0, 3, 4} : Finset ℕ).image (sel7 ({0, 1, 3, 4, 6} : Finset (Fin 7)))) = ({0, 4, 6} : Finset (Fin 7)) := by
  decide +kernel

lemma image_sel7_S02345 : (({0, 1, 2} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 5} : Finset (Fin 7)))) = ({0, 2, 3} : Finset (Fin 7)) ∧
    (({0, 1, 3} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 5} : Finset (Fin 7)))) = ({0, 2, 4} : Finset (Fin 7)) ∧
    (({0, 1, 4} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 5} : Finset (Fin 7)))) = ({0, 2, 5} : Finset (Fin 7)) ∧
    (({0, 2, 3} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 5} : Finset (Fin 7)))) = ({0, 3, 4} : Finset (Fin 7)) ∧
    (({0, 2, 4} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 5} : Finset (Fin 7)))) = ({0, 3, 5} : Finset (Fin 7)) ∧
    (({0, 3, 4} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 5} : Finset (Fin 7)))) = ({0, 4, 5} : Finset (Fin 7)) := by
  decide +kernel

lemma image_sel7_S02346 : (({0, 1, 2} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 6} : Finset (Fin 7)))) = ({0, 2, 3} : Finset (Fin 7)) ∧
    (({0, 1, 3} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 6} : Finset (Fin 7)))) = ({0, 2, 4} : Finset (Fin 7)) ∧
    (({0, 1, 4} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 6} : Finset (Fin 7)))) = ({0, 2, 6} : Finset (Fin 7)) ∧
    (({0, 2, 3} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 6} : Finset (Fin 7)))) = ({0, 3, 4} : Finset (Fin 7)) ∧
    (({0, 2, 4} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 6} : Finset (Fin 7)))) = ({0, 3, 6} : Finset (Fin 7)) ∧
    (({0, 3, 4} : Finset ℕ).image (sel7 ({0, 2, 3, 4, 6} : Finset (Fin 7)))) = ({0, 4, 6} : Finset (Fin 7)) := by
  decide +kernel

lemma image_sel7_S12345 : (({0, 1, 2} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 5} : Finset (Fin 7)))) = ({1, 2, 3} : Finset (Fin 7)) ∧
    (({0, 1, 3} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 5} : Finset (Fin 7)))) = ({1, 2, 4} : Finset (Fin 7)) ∧
    (({0, 1, 4} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 5} : Finset (Fin 7)))) = ({1, 2, 5} : Finset (Fin 7)) ∧
    (({0, 2, 3} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 5} : Finset (Fin 7)))) = ({1, 3, 4} : Finset (Fin 7)) ∧
    (({0, 2, 4} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 5} : Finset (Fin 7)))) = ({1, 3, 5} : Finset (Fin 7)) ∧
    (({0, 3, 4} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 5} : Finset (Fin 7)))) = ({1, 4, 5} : Finset (Fin 7)) := by
  decide +kernel

lemma image_sel7_S12346 : (({0, 1, 2} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 6} : Finset (Fin 7)))) = ({1, 2, 3} : Finset (Fin 7)) ∧
    (({0, 1, 3} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 6} : Finset (Fin 7)))) = ({1, 2, 4} : Finset (Fin 7)) ∧
    (({0, 1, 4} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 6} : Finset (Fin 7)))) = ({1, 2, 6} : Finset (Fin 7)) ∧
    (({0, 2, 3} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 6} : Finset (Fin 7)))) = ({1, 3, 4} : Finset (Fin 7)) ∧
    (({0, 2, 4} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 6} : Finset (Fin 7)))) = ({1, 3, 6} : Finset (Fin 7)) ∧
    (({0, 3, 4} : Finset ℕ).image (sel7 ({1, 2, 3, 4, 6} : Finset (Fin 7)))) = ({1, 4, 6} : Finset (Fin 7)) := by
  decide +kernel

/-- The triangles of `sub7`. -/
def trisL7 : List (Finset (Fin 7)) := [({0, 1, 2} : Finset (Fin 7)), ({0, 1, 3} : Finset (Fin 7)), ({0, 1, 4} : Finset (Fin 7)), ({0, 1, 5} : Finset (Fin 7)), ({0, 1, 6} : Finset (Fin 7)), ({0, 2, 3} : Finset (Fin 7)), ({0, 2, 4} : Finset (Fin 7)), ({0, 2, 5} : Finset (Fin 7)), ({0, 2, 6} : Finset (Fin 7)), ({0, 3, 4} : Finset (Fin 7)), ({0, 3, 5} : Finset (Fin 7)), ({0, 3, 6} : Finset (Fin 7)), ({0, 4, 5} : Finset (Fin 7)), ({0, 4, 6} : Finset (Fin 7)), ({1, 2, 3} : Finset (Fin 7)), ({1, 2, 4} : Finset (Fin 7)), ({1, 2, 5} : Finset (Fin 7)), ({1, 2, 6} : Finset (Fin 7)), ({1, 3, 4} : Finset (Fin 7)), ({1, 3, 5} : Finset (Fin 7)), ({1, 3, 6} : Finset (Fin 7)), ({1, 4, 5} : Finset (Fin 7)), ({1, 4, 6} : Finset (Fin 7)), ({2, 3, 4} : Finset (Fin 7)), ({2, 3, 5} : Finset (Fin 7)), ({2, 3, 6} : Finset (Fin 7)), ({2, 4, 5} : Finset (Fin 7)), ({2, 4, 6} : Finset (Fin 7)), ({3, 4, 5} : Finset (Fin 7)), ({3, 4, 6} : Finset (Fin 7))]

/-- The tetrahedra of `sub7`. -/
def tetsL7 : List (Finset (Fin 7)) := [({0, 1, 2, 3} : Finset (Fin 7)), ({0, 1, 2, 4} : Finset (Fin 7)), ({0, 1, 2, 5} : Finset (Fin 7)), ({0, 1, 2, 6} : Finset (Fin 7)), ({0, 1, 3, 4} : Finset (Fin 7)), ({0, 1, 3, 5} : Finset (Fin 7)), ({0, 1, 3, 6} : Finset (Fin 7)), ({0, 1, 4, 5} : Finset (Fin 7)), ({0, 1, 4, 6} : Finset (Fin 7)), ({0, 2, 3, 4} : Finset (Fin 7)), ({0, 2, 3, 5} : Finset (Fin 7)), ({0, 2, 3, 6} : Finset (Fin 7)), ({0, 2, 4, 5} : Finset (Fin 7)), ({0, 2, 4, 6} : Finset (Fin 7)), ({0, 3, 4, 5} : Finset (Fin 7)), ({0, 3, 4, 6} : Finset (Fin 7)), ({1, 2, 3, 4} : Finset (Fin 7)), ({1, 2, 3, 5} : Finset (Fin 7)), ({1, 2, 3, 6} : Finset (Fin 7)), ({1, 2, 4, 5} : Finset (Fin 7)), ({1, 2, 4, 6} : Finset (Fin 7)), ({1, 3, 4, 5} : Finset (Fin 7)), ({1, 3, 4, 6} : Finset (Fin 7)), ({2, 3, 4, 5} : Finset (Fin 7)), ({2, 3, 4, 6} : Finset (Fin 7))]

/-- The 4-simplices of `sub7`. -/
def simpsL7 : List (Finset (Fin 7)) := [({0, 1, 2, 3, 5} : Finset (Fin 7)), ({0, 1, 2, 3, 6} : Finset (Fin 7)), ({0, 1, 2, 4, 5} : Finset (Fin 7)), ({0, 1, 2, 4, 6} : Finset (Fin 7)), ({0, 1, 3, 4, 5} : Finset (Fin 7)), ({0, 1, 3, 4, 6} : Finset (Fin 7)), ({0, 2, 3, 4, 5} : Finset (Fin 7)), ({0, 2, 3, 4, 6} : Finset (Fin 7)), ({1, 2, 3, 4, 5} : Finset (Fin 7)), ({1, 2, 3, 4, 6} : Finset (Fin 7))]

lemma tris_sub7_eq : sub7.tris = trisL7.toFinset ∧ trisL7.Nodup := by
  refine ⟨?_, by decide +kernel⟩
  ext f; rw [mem_tris_sub7, List.mem_toFinset]; revert f; decide +kernel

lemma tets_sub7_eq : sub7.tets = tetsL7.toFinset ∧ tetsL7.Nodup := by
  refine ⟨?_, by decide +kernel⟩
  ext f; rw [mem_tets_sub7, List.mem_toFinset]; revert f; decide +kernel

lemma simps_sub7_eq : sub7.simps = simpsL7.toFinset ∧ simpsL7.Nodup := by
  refine ⟨?_, by decide +kernel⟩
  rw [simps_sub7]; decide +kernel

/-- The colours of the triangles of the cone colouring of the code `n`. -/
def triColsF (n : ℕ) : List ℕ := [bt n 0, bt n 1, bt n 2, bt n 3, bt n 4, bt n 5, bt n 6, bt n 7, bt n 8, bt n 9, bt n 10, bt n 11, bt n 12, bt n 13, (bt n 5 + (bt n 1 + bt n 0)) % 2, (bt n 6 + (bt n 2 + bt n 0)) % 2, (bt n 7 + (bt n 3 + bt n 0)) % 2, (bt n 8 + (bt n 4 + bt n 0)) % 2, (bt n 9 + (bt n 2 + bt n 1)) % 2, (bt n 10 + (bt n 3 + bt n 1)) % 2, (bt n 11 + (bt n 4 + bt n 1)) % 2, (bt n 12 + (bt n 3 + bt n 2)) % 2, (bt n 13 + (bt n 4 + bt n 2)) % 2, (bt n 9 + (bt n 6 + bt n 5)) % 2, (bt n 10 + (bt n 7 + bt n 5)) % 2, (bt n 11 + (bt n 8 + bt n 5)) % 2, (bt n 12 + (bt n 7 + bt n 6)) % 2, (bt n 13 + (bt n 8 + bt n 6)) % 2, (bt n 12 + (bt n 10 + bt n 9)) % 2, (bt n 13 + (bt n 11 + bt n 9)) % 2]

/-- The colour of each tetrahedron of the cone colouring of the code `n` and of its four triangles. -/
def tetDataF (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [((((bt n 5 + (bt n 1 + bt n 0)) % 2) + (bt n 1)) % 2, (bt n 5 + (bt n 1 + bt n 0)) % 2, bt n 5, bt n 1, bt n 0), ((((bt n 6 + (bt n 2 + bt n 0)) % 2) + (bt n 2)) % 2, (bt n 6 + (bt n 2 + bt n 0)) % 2, bt n 6, bt n 2, bt n 0), ((((bt n 7 + (bt n 3 + bt n 0)) % 2) + (bt n 3)) % 2, (bt n 7 + (bt n 3 + bt n 0)) % 2, bt n 7, bt n 3, bt n 0), ((((bt n 8 + (bt n 4 + bt n 0)) % 2) + (bt n 4)) % 2, (bt n 8 + (bt n 4 + bt n 0)) % 2, bt n 8, bt n 4, bt n 0), ((((bt n 9 + (bt n 2 + bt n 1)) % 2) + (bt n 2)) % 2, (bt n 9 + (bt n 2 + bt n 1)) % 2, bt n 9, bt n 2, bt n 1), ((((bt n 10 + (bt n 3 + bt n 1)) % 2) + (bt n 3)) % 2, (bt n 10 + (bt n 3 + bt n 1)) % 2, bt n 10, bt n 3, bt n 1), ((((bt n 11 + (bt n 4 + bt n 1)) % 2) + (bt n 4)) % 2, (bt n 11 + (bt n 4 + bt n 1)) % 2, bt n 11, bt n 4, bt n 1), ((((bt n 12 + (bt n 3 + bt n 2)) % 2) + (bt n 3)) % 2, (bt n 12 + (bt n 3 + bt n 2)) % 2, bt n 12, bt n 3, bt n 2), ((((bt n 13 + (bt n 4 + bt n 2)) % 2) + (bt n 4)) % 2, (bt n 13 + (bt n 4 + bt n 2)) % 2, bt n 13, bt n 4, bt n 2), ((((bt n 9 + (bt n 6 + bt n 5)) % 2) + (bt n 6)) % 2, (bt n 9 + (bt n 6 + bt n 5)) % 2, bt n 9, bt n 6, bt n 5), ((((bt n 10 + (bt n 7 + bt n 5)) % 2) + (bt n 7)) % 2, (bt n 10 + (bt n 7 + bt n 5)) % 2, bt n 10, bt n 7, bt n 5), ((((bt n 11 + (bt n 8 + bt n 5)) % 2) + (bt n 8)) % 2, (bt n 11 + (bt n 8 + bt n 5)) % 2, bt n 11, bt n 8, bt n 5), ((((bt n 12 + (bt n 7 + bt n 6)) % 2) + (bt n 7)) % 2, (bt n 12 + (bt n 7 + bt n 6)) % 2, bt n 12, bt n 7, bt n 6), ((((bt n 13 + (bt n 8 + bt n 6)) % 2) + (bt n 8)) % 2, (bt n 13 + (bt n 8 + bt n 6)) % 2, bt n 13, bt n 8, bt n 6), ((((bt n 12 + (bt n 10 + bt n 9)) % 2) + (bt n 10)) % 2, (bt n 12 + (bt n 10 + bt n 9)) % 2, bt n 12, bt n 10, bt n 9), ((((bt n 13 + (bt n 11 + bt n 9)) % 2) + (bt n 11)) % 2, (bt n 13 + (bt n 11 + bt n 9)) % 2, bt n 13, bt n 11, bt n 9), ((((bt n 9 + (bt n 6 + bt n 5)) % 2) + ((bt n 6 + (bt n 2 + bt n 0)) % 2)) % 2, (bt n 9 + (bt n 6 + bt n 5)) % 2, (bt n 9 + (bt n 2 + bt n 1)) % 2, (bt n 6 + (bt n 2 + bt n 0)) % 2, (bt n 5 + (bt n 1 + bt n 0)) % 2), ((((bt n 10 + (bt n 7 + bt n 5)) % 2) + ((bt n 7 + (bt n 3 + bt n 0)) % 2)) % 2, (bt n 10 + (bt n 7 + bt n 5)) % 2, (bt n 10 + (bt n 3 + bt n 1)) % 2, (bt n 7 + (bt n 3 + bt n 0)) % 2, (bt n 5 + (bt n 1 + bt n 0)) % 2), ((((bt n 11 + (bt n 8 + bt n 5)) % 2) + ((bt n 8 + (bt n 4 + bt n 0)) % 2)) % 2, (bt n 11 + (bt n 8 + bt n 5)) % 2, (bt n 11 + (bt n 4 + bt n 1)) % 2, (bt n 8 + (bt n 4 + bt n 0)) % 2, (bt n 5 + (bt n 1 + bt n 0)) % 2), ((((bt n 12 + (bt n 7 + bt n 6)) % 2) + ((bt n 7 + (bt n 3 + bt n 0)) % 2)) % 2, (bt n 12 + (bt n 7 + bt n 6)) % 2, (bt n 12 + (bt n 3 + bt n 2)) % 2, (bt n 7 + (bt n 3 + bt n 0)) % 2, (bt n 6 + (bt n 2 + bt n 0)) % 2), ((((bt n 13 + (bt n 8 + bt n 6)) % 2) + ((bt n 8 + (bt n 4 + bt n 0)) % 2)) % 2, (bt n 13 + (bt n 8 + bt n 6)) % 2, (bt n 13 + (bt n 4 + bt n 2)) % 2, (bt n 8 + (bt n 4 + bt n 0)) % 2, (bt n 6 + (bt n 2 + bt n 0)) % 2), ((((bt n 12 + (bt n 10 + bt n 9)) % 2) + ((bt n 10 + (bt n 3 + bt n 1)) % 2)) % 2, (bt n 12 + (bt n 10 + bt n 9)) % 2, (bt n 12 + (bt n 3 + bt n 2)) % 2, (bt n 10 + (bt n 3 + bt n 1)) % 2, (bt n 9 + (bt n 2 + bt n 1)) % 2), ((((bt n 13 + (bt n 11 + bt n 9)) % 2) + ((bt n 11 + (bt n 4 + bt n 1)) % 2)) % 2, (bt n 13 + (bt n 11 + bt n 9)) % 2, (bt n 13 + (bt n 4 + bt n 2)) % 2, (bt n 11 + (bt n 4 + bt n 1)) % 2, (bt n 9 + (bt n 2 + bt n 1)) % 2), ((((bt n 12 + (bt n 10 + bt n 9)) % 2) + ((bt n 10 + (bt n 7 + bt n 5)) % 2)) % 2, (bt n 12 + (bt n 10 + bt n 9)) % 2, (bt n 12 + (bt n 7 + bt n 6)) % 2, (bt n 10 + (bt n 7 + bt n 5)) % 2, (bt n 9 + (bt n 6 + bt n 5)) % 2), ((((bt n 13 + (bt n 11 + bt n 9)) % 2) + ((bt n 11 + (bt n 8 + bt n 5)) % 2)) % 2, (bt n 13 + (bt n 11 + bt n 9)) % 2, (bt n 13 + (bt n 8 + bt n 6)) % 2, (bt n 11 + (bt n 8 + bt n 5)) % 2, (bt n 9 + (bt n 6 + bt n 5)) % 2)]

/-- The bit index of each 4-simplex for the cone colouring of the code `n`, and the power `1` or `31` of `ζ` per
vertex step given by its orientation. -/
def simpDataF (n : ℕ) : List (ℕ × ℕ) := [(bitIdx (bt n 0) (bt n 1) (bt n 3) (bt n 5) (bt n 7) (bt n 10), 1), (bitIdx (bt n 0) (bt n 1) (bt n 4) (bt n 5) (bt n 8) (bt n 11), 31), (bitIdx (bt n 0) (bt n 2) (bt n 3) (bt n 6) (bt n 7) (bt n 12), 31), (bitIdx (bt n 0) (bt n 2) (bt n 4) (bt n 6) (bt n 8) (bt n 13), 1), (bitIdx (bt n 1) (bt n 2) (bt n 3) (bt n 9) (bt n 10) (bt n 12), 1), (bitIdx (bt n 1) (bt n 2) (bt n 4) (bt n 9) (bt n 11) (bt n 13), 31), (bitIdx (bt n 5) (bt n 6) (bt n 7) (bt n 9) (bt n 10) (bt n 12), 31), (bitIdx (bt n 5) (bt n 6) (bt n 8) (bt n 9) (bt n 11) (bt n 13), 1), (bitIdx ((bt n 5 + (bt n 1 + bt n 0)) % 2) ((bt n 6 + (bt n 2 + bt n 0)) % 2) ((bt n 7 + (bt n 3 + bt n 0)) % 2) ((bt n 9 + (bt n 2 + bt n 1)) % 2) ((bt n 10 + (bt n 3 + bt n 1)) % 2) ((bt n 12 + (bt n 3 + bt n 2)) % 2), 1), (bitIdx ((bt n 5 + (bt n 1 + bt n 0)) % 2) ((bt n 6 + (bt n 2 + bt n 0)) % 2) ((bt n 8 + (bt n 4 + bt n 0)) % 2) ((bt n 9 + (bt n 2 + bt n 1)) % 2) ((bt n 11 + (bt n 4 + bt n 1)) % 2) ((bt n 13 + (bt n 4 + bt n 2)) % 2), 31)]

lemma o7_ite_S01235 : (if o7 ({0, 1, 2, 3, 5} : Finset (Fin 7)) = 1 then 1 else 31 : ℕ) = 1 := by
  unfold o7 S6in7; decide +kernel

lemma o7_ite_S01236 : (if o7 ({0, 1, 2, 3, 6} : Finset (Fin 7)) = 1 then 1 else 31 : ℕ) = 31 := by
  unfold o7 S6in7; decide +kernel

lemma o7_ite_S01245 : (if o7 ({0, 1, 2, 4, 5} : Finset (Fin 7)) = 1 then 1 else 31 : ℕ) = 31 := by
  unfold o7 S6in7; decide +kernel

lemma o7_ite_S01246 : (if o7 ({0, 1, 2, 4, 6} : Finset (Fin 7)) = 1 then 1 else 31 : ℕ) = 1 := by
  unfold o7 S6in7; decide +kernel

lemma o7_ite_S01345 : (if o7 ({0, 1, 3, 4, 5} : Finset (Fin 7)) = 1 then 1 else 31 : ℕ) = 1 := by
  unfold o7 S6in7; decide +kernel

lemma o7_ite_S01346 : (if o7 ({0, 1, 3, 4, 6} : Finset (Fin 7)) = 1 then 1 else 31 : ℕ) = 31 := by
  unfold o7 S6in7; decide +kernel

lemma o7_ite_S02345 : (if o7 ({0, 2, 3, 4, 5} : Finset (Fin 7)) = 1 then 1 else 31 : ℕ) = 31 := by
  unfold o7 S6in7; decide +kernel

lemma o7_ite_S02346 : (if o7 ({0, 2, 3, 4, 6} : Finset (Fin 7)) = 1 then 1 else 31 : ℕ) = 1 := by
  unfold o7 S6in7; decide +kernel

lemma o7_ite_S12345 : (if o7 ({1, 2, 3, 4, 5} : Finset (Fin 7)) = 1 then 1 else 31 : ℕ) = 1 := by
  unfold o7 S6in7; decide +kernel

lemma o7_ite_S12346 : (if o7 ({1, 2, 3, 4, 6} : Finset (Fin 7)) = 1 then 1 else 31 : ℕ) = 31 := by
  unfold o7 S6in7; decide +kernel

lemma trisMap7 (n : ℕ) : trisL7.map (coneCol7 (gam7 n)) = triColsF n := by
  simp only [trisL7, List.map_cons, List.map_nil, triColsF, coneCol7_t012, coneCol7_t013, coneCol7_t014, coneCol7_t015, coneCol7_t016, coneCol7_t023, coneCol7_t024, coneCol7_t025, coneCol7_t026, coneCol7_t034, coneCol7_t035, coneCol7_t036, coneCol7_t045, coneCol7_t046, coneCol7_t123, coneCol7_t124, coneCol7_t125, coneCol7_t126, coneCol7_t134, coneCol7_t135, coneCol7_t136, coneCol7_t145, coneCol7_t146, coneCol7_t234, coneCol7_t235, coneCol7_t236, coneCol7_t245, coneCol7_t246, coneCol7_t345, coneCol7_t346]

/-- The colours of a tetrahedron and of its four triangles. -/
def tetTup7 (col : Finset (Fin 7) → ℕ) (t : Finset (Fin 7)) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (col t, col (t.erase (sel7 t 0)), col (t.erase (sel7 t 1)), col (t.erase (sel7 t 2)), col (t.erase (sel7 t 3)))

lemma tetsMap7 (n : ℕ) : tetsL7.map (tetTup7 (coneCol7 (gam7 n))) = tetDataF n := by
  simp only [tetsL7, List.map_cons, List.map_nil, tetTup7, tetDataF, erase_sel7_T0123, erase_sel7_T0124, erase_sel7_T0125, erase_sel7_T0126, erase_sel7_T0134, erase_sel7_T0135, erase_sel7_T0136, erase_sel7_T0145, erase_sel7_T0146, erase_sel7_T0234, erase_sel7_T0235, erase_sel7_T0236, erase_sel7_T0245, erase_sel7_T0246, erase_sel7_T0345, erase_sel7_T0346, erase_sel7_T1234, erase_sel7_T1235, erase_sel7_T1236, erase_sel7_T1245, erase_sel7_T1246, erase_sel7_T1345, erase_sel7_T1346, erase_sel7_T2345, erase_sel7_T2346,
    coneCol7_t012, coneCol7_t013, coneCol7_t014, coneCol7_t015, coneCol7_t016, coneCol7_t023, coneCol7_t024, coneCol7_t025, coneCol7_t026, coneCol7_t034, coneCol7_t035, coneCol7_t036, coneCol7_t045, coneCol7_t046, coneCol7_t123, coneCol7_t124, coneCol7_t125, coneCol7_t126, coneCol7_t134, coneCol7_t135, coneCol7_t136, coneCol7_t145, coneCol7_t146, coneCol7_t234, coneCol7_t235, coneCol7_t236, coneCol7_t245, coneCol7_t246, coneCol7_t345, coneCol7_t346,
    coneCol7_T0123, coneCol7_T0124, coneCol7_T0125, coneCol7_T0126, coneCol7_T0134, coneCol7_T0135, coneCol7_T0136, coneCol7_T0145, coneCol7_T0146, coneCol7_T0234, coneCol7_T0235, coneCol7_T0236, coneCol7_T0245, coneCol7_T0246, coneCol7_T0345, coneCol7_T0346, coneCol7_T1234, coneCol7_T1235, coneCol7_T1236, coneCol7_T1245, coneCol7_T1246, coneCol7_T1345, coneCol7_T1346, coneCol7_T2345, coneCol7_T2346]

/-- The bit index of a 4-simplex and its power of `ζ` per vertex step. -/
def simpTup7 (col : Finset (Fin 7) → ℕ) (s : Finset (Fin 7)) : ℕ × ℕ :=
  (bits7 col s, if o7 s = 1 then 1 else 31)

lemma simpsMap7 (n : ℕ) : simpsL7.map (simpTup7 (coneCol7 (gam7 n))) = simpDataF n := by
  simp only [simpsL7, List.map_cons, List.map_nil, simpTup7, bits7, simpDataF, image_sel7_S01235, image_sel7_S01236, image_sel7_S01245, image_sel7_S01246, image_sel7_S01345, image_sel7_S01346, image_sel7_S02345, image_sel7_S02346, image_sel7_S12345, image_sel7_S12346,
    o7_ite_S01235, o7_ite_S01236, o7_ite_S01245, o7_ite_S01246, o7_ite_S01345, o7_ite_S01346, o7_ite_S02345, o7_ite_S02346, o7_ite_S12345, o7_ite_S12346,
    coneCol7_t012, coneCol7_t013, coneCol7_t014, coneCol7_t015, coneCol7_t016, coneCol7_t023, coneCol7_t024, coneCol7_t025, coneCol7_t026, coneCol7_t034, coneCol7_t035, coneCol7_t036, coneCol7_t045, coneCol7_t046, coneCol7_t123, coneCol7_t124, coneCol7_t125, coneCol7_t126, coneCol7_t134, coneCol7_t135, coneCol7_t136, coneCol7_t145, coneCol7_t146]
end Lightlike.TV
