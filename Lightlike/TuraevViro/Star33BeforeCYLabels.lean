import Lightlike.TuraevViro.Star33AfterCYLabels
import Lightlike.TuraevViro.Star33AfterCYUnfold

/-!
# Labels of the 3-3 star around `012`

Before the move around `σ = 012` the star has the triangle `012`, the tetrahedra `0123, 0124, 0125` and the 4-simplices
`01245, 01235, 01234` (`starCol_012`; `p.succAbove` is their vertex map for `p = 3, 4, 5`). The tetrahedra `0125`
and `0124` are the tetrahedra `3̂`, `4̂` of `01245` and `3̂` of `01235`, `01234` (`locTet_*`), the tetrahedra `1̂`, `0̂` of
the reversed colourings (`revI_update_three`, `revI_update_four`). Admissibility splits at them (`net15jQAdm_iff_off3`,
`net15jQAdm_iff_off34`), and their weights in the vertex order are `Δ / (θ θ')` (`cyTetWeight_0125`,
`cyTetWeight_0124`).
-/

open Finset

namespace Lightlike.TV

variable {r : ℕ}

lemma starCol_012 :
    starCol ({0, 1, 2} : Finset (Fin 6)) {0, 1, 2}ᶜ =
      insert {0, 1, 2} (insert {0, 1, 2, 5} (insert {0, 1, 2, 4} (insert {0, 1, 2, 3} ∅))) := by
  decide

lemma compl_012 : ({0, 1, 2} : Finset (Fin 6))ᶜ = {3, 4, 5} := by decide

lemma succAbove_three_eq : (Fin.succAbove (3 : Fin 6)) = v01245 := by funext a; fin_cases a <;> rfl

lemma succAbove_four_eq : (Fin.succAbove (4 : Fin 6)) = v01235 := by funext a; fin_cases a <;> rfl

lemma succAbove_five_eq : (Fin.succAbove (5 : Fin 6)) = v01234 := by funext a; fin_cases a <;> rfl

/-- The eight triads of a coloured 4-simplex away from its tetrahedron `3̂`. -/
def Net15jQAdmOff3 (r : ℕ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Prop :=
  qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0) ∧ qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1) ∧
  qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0) ∧ qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1) ∧
  qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2) ∧ qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2) ∧
  qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4) ∧ qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4)

/-- The six triads of a coloured 4-simplex away from its tetrahedra `3̂` and `4̂`. -/
def Net15jQAdmOff34 (r : ℕ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Prop :=
  qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0) ∧ qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1) ∧
  qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0) ∧ qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1) ∧
  qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2) ∧ qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2)

theorem net15jQAdm_iff_off3 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    Net15jQAdm r J I ↔ Net15jQAdmOff3 r J I ∧
      qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3) ∧ qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3) := by
  unfold Net15jQAdm Net15jQAdmOff3; tauto

theorem net15jQAdm_iff_off34 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    Net15jQAdm r J I ↔ Net15jQAdmOff34 r J I ∧
      (qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3) ∧ qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3)) ∧
      qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4) ∧ qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4) := by
  unfold Net15jQAdm Net15jQAdmOff34; tauto

lemma net15jQAdmOff3_update (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (x : ℕ) :
    Net15jQAdmOff3 r J (Function.update I 3 x) ↔ Net15jQAdmOff3 r J I := by
  simp [Net15jQAdmOff3, Function.update_apply]

lemma net15jQAdmOff34_update (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (x y : ℕ) :
    Net15jQAdmOff34 r J (Function.update (Function.update I 4 x) 3 y) ↔ Net15jQAdmOff34 r J I := by
  simp [Net15jQAdmOff34, Function.update_apply]

lemma locTet_01245_0125 (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    locTet v01245 (Function.update c {0, 1, 2, 5} x) = Function.update (locTet v01245 c) 3 x := by
  funext m; simp only [locTet, Function.update_apply]; fin_cases m <;> simp (config := {decide := true}) [v01245]

lemma locTet_01245_0124 (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    locTet v01245 (Function.update c {0, 1, 2, 4} x) = Function.update (locTet v01245 c) 4 x := by
  funext m; simp only [locTet, Function.update_apply]; fin_cases m <;> simp (config := {decide := true}) [v01245]

lemma locTet_01235_0125 (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    locTet v01235 (Function.update c {0, 1, 2, 5} x) = Function.update (locTet v01235 c) 3 x := by
  funext m; simp only [locTet, Function.update_apply]; fin_cases m <;> simp (config := {decide := true}) [v01235]

lemma locTet_01235_0124 (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    locTet v01235 (Function.update c {0, 1, 2, 4} x) = locTet v01235 c := by
  funext m; simp only [locTet, Function.update_apply]; fin_cases m <;> simp (config := {decide := true}) [v01235]

lemma locTet_01234_0124 (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    locTet v01234 (Function.update c {0, 1, 2, 4} x) = Function.update (locTet v01234 c) 3 x := by
  funext m; simp only [locTet, Function.update_apply]; fin_cases m <;> simp (config := {decide := true}) [v01234]

lemma locTet_01234_0125 (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    locTet v01234 (Function.update c {0, 1, 2, 5} x) = locTet v01234 c := by
  funext m; simp only [locTet, Function.update_apply]; fin_cases m <;> simp (config := {decide := true}) [v01234]

lemma revI_update_three (L : Fin 5 → ℕ) (x : ℕ) :
    revI (Function.update L 3 x) = Function.update (revI L) 1 x := by
  funext m; simp only [revI, Function.update_apply]; fin_cases m <;> simp (config := {decide := true})

lemma revI_update_four (L : Fin 5 → ℕ) (x : ℕ) :
    revI (Function.update L 4 x) = Function.update (revI L) 0 x := by
  funext m; simp only [revI, Function.update_apply]; fin_cases m <;> simp (config := {decide := true})

/-- The weight of the tetrahedron `0125` in the vertex order. -/
theorem cyTetWeight_0125 (col : Finset (Fin 6) → ℕ) :
    cyTetWeight r col {0, 1, 2, 5} = tlDelta r (col {0, 1, 2, 5}) /
      (tlTheta r (col {0, 1, 2, 5}) (col {1, 2, 5}) (col {0, 1, 5}) *
        tlTheta r (col {0, 1, 2, 5}) (col {0, 2, 5}) (col {0, 1, 2})) := by
  have hc : #({0, 1, 2, 5} : Finset (Fin 6)) = 4 := by decide
  have hv : ∀ i, ({0, 1, 2, 5} : Finset (Fin 6)).orderEmbOfFin hc i = (![0, 1, 2, 5] : Fin 4 → Fin 6) i := fun i =>
    (congrFun (orderEmbOfFin_unique hc (f := ![0, 1, 2, 5]) (by intro x; fin_cases x <;> decide) (by decide)) i).symm
  have e0 : ({0, 1, 2, 5} : Finset (Fin 6)).erase ((![0, 1, 2, 5] : Fin 4 → Fin 6) 0) = {1, 2, 5} := by decide
  have e2 : ({0, 1, 2, 5} : Finset (Fin 6)).erase ((![0, 1, 2, 5] : Fin 4 → Fin 6) 2) = {0, 1, 5} := by decide
  have e1 : ({0, 1, 2, 5} : Finset (Fin 6)).erase ((![0, 1, 2, 5] : Fin 4 → Fin 6) 1) = {0, 2, 5} := by decide
  have e3 : ({0, 1, 2, 5} : Finset (Fin 6)).erase ((![0, 1, 2, 5] : Fin 4 → Fin 6) 3) = {0, 1, 2} := by decide
  unfold cyTetWeight
  rw [dif_pos hc]
  simp only [hv, e0, e1, e2, e3]

/-- The weight of the tetrahedron `0124` in the vertex order. -/
theorem cyTetWeight_0124 (col : Finset (Fin 6) → ℕ) :
    cyTetWeight r col {0, 1, 2, 4} = tlDelta r (col {0, 1, 2, 4}) /
      (tlTheta r (col {0, 1, 2, 4}) (col {1, 2, 4}) (col {0, 1, 4}) *
        tlTheta r (col {0, 1, 2, 4}) (col {0, 2, 4}) (col {0, 1, 2})) := by
  have hc : #({0, 1, 2, 4} : Finset (Fin 6)) = 4 := by decide
  have hv : ∀ i, ({0, 1, 2, 4} : Finset (Fin 6)).orderEmbOfFin hc i = (![0, 1, 2, 4] : Fin 4 → Fin 6) i := fun i =>
    (congrFun (orderEmbOfFin_unique hc (f := ![0, 1, 2, 4]) (by intro x; fin_cases x <;> decide) (by decide)) i).symm
  have e0 : ({0, 1, 2, 4} : Finset (Fin 6)).erase ((![0, 1, 2, 4] : Fin 4 → Fin 6) 0) = {1, 2, 4} := by decide
  have e2 : ({0, 1, 2, 4} : Finset (Fin 6)).erase ((![0, 1, 2, 4] : Fin 4 → Fin 6) 2) = {0, 1, 4} := by decide
  have e1 : ({0, 1, 2, 4} : Finset (Fin 6)).erase ((![0, 1, 2, 4] : Fin 4 → Fin 6) 1) = {0, 2, 4} := by decide
  have e3 : ({0, 1, 2, 4} : Finset (Fin 6)).erase ((![0, 1, 2, 4] : Fin 4 → Fin 6) 3) = {0, 1, 2} := by decide
  unfold cyTetWeight
  rw [dif_pos hc]
  simp only [hv, e0, e1, e2, e3]

end Lightlike.TV
