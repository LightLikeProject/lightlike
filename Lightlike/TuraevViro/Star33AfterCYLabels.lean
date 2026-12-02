import Lightlike.TuraevViro.Star33AfterCYParts
import Lightlike.TuraevViro.Star33AfterCYVertex

/-!
# Labels of the 3-3 star around `345`

The closed form of the vertex and the admissibility of a coloured 4-simplex read the face colouring only on its ten
triangles (`cyVertexLoc_congr`, `net15jQAdm_congr`). Changing the colour of one tetrahedron changes only the two triads
at it (`net15jQAdm_update_one`, `net15jQAdm_update_zero_one`). The tetrahedra `0345` and `1345` of the star are the
tetrahedra `1̂`, `0̂` of the 4-simplices `01345`, `02345`, `12345` along their vertex maps, and `3̂`, `4̂` of their reversed
colourings (`locTet_update_*`, `star33RevI_update`). The weights of `0345` and `1345` in the vertex order of the
complex are `Δ / (θ θ')` with the theta nets of their two pairs of faces (`cyTetWeight_0345`, `cyTetWeight_1345`).
-/

open Finset

namespace Lightlike.TV

variable {r : ℕ}

/-- The closed form of the vertex reads the face colouring only on the ten triangles. -/
theorem cyVertexLoc_congr {J J' : Finset (Fin 5) → ℕ} (I : Fin 5 → ℕ)
    (h : ∀ F : Finset (Fin 5), #F = 3 → J F = J' F) : cyVertexLoc r J I = cyVertexLoc r J' I := by
  unfold cyVertexLoc
  simp only [h {2, 3, 4} (by decide), h {1, 2, 3} (by decide), h {0, 1, 2} (by decide), h {0, 1, 4} (by decide),
    h {0, 3, 4} (by decide), h {1, 2, 4} (by decide), h {1, 3, 4} (by decide), h {0, 1, 3} (by decide),
    h {0, 2, 3} (by decide), h {0, 2, 4} (by decide)]

/-- Admissibility reads the face colouring only on the ten triangles. -/
theorem net15jQAdm_congr {J J' : Finset (Fin 5) → ℕ} (I : Fin 5 → ℕ)
    (h : ∀ F : Finset (Fin 5), #F = 3 → J F = J' F) : Net15jQAdm r J I ↔ Net15jQAdm r J' I := by
  unfold Net15jQAdm
  rw [h {2, 3, 4} (by decide), h {1, 2, 3} (by decide), h {0, 1, 2} (by decide), h {0, 1, 4} (by decide),
    h {0, 3, 4} (by decide), h {1, 2, 4} (by decide), h {1, 3, 4} (by decide), h {0, 1, 3} (by decide),
    h {0, 2, 3} (by decide), h {0, 2, 4} (by decide)]

/-- The eight triads of a coloured 4-simplex away from its tetrahedron `1̂`. -/
def Net15jQAdmOff1 (r : ℕ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Prop :=
  qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3) ∧ qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0) ∧
  qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3) ∧ qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0) ∧
  qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2) ∧ qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2) ∧
  qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4) ∧ qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4)

/-- The six triads of a coloured 4-simplex away from its tetrahedra `0̂` and `1̂`. -/
def Net15jQAdmOff01 (r : ℕ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Prop :=
  qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3) ∧ qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3) ∧
  qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2) ∧ qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2) ∧
  qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4) ∧ qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4)

/-- **Admissibility at the tetrahedron `1̂`**: the eight triads away from it and its two triads. -/
theorem net15jQAdm_iff_off1 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    Net15jQAdm r J I ↔ Net15jQAdmOff1 r J I ∧
      qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1) ∧ qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1) := by
  unfold Net15jQAdm Net15jQAdmOff1; tauto

/-- **Admissibility at the tetrahedra `0̂` and `1̂`**: the six triads away from them and their four triads. -/
theorem net15jQAdm_iff_off01 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    Net15jQAdm r J I ↔ Net15jQAdmOff01 r J I ∧
      (qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0) ∧ qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) ∧
      qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1) ∧ qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1) := by
  unfold Net15jQAdm Net15jQAdmOff01; tauto

lemma net15jQAdmOff1_update (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (x : ℕ) :
    Net15jQAdmOff1 r J (Function.update I 1 x) ↔ Net15jQAdmOff1 r J I := by
  simp [Net15jQAdmOff1, Function.update_apply]

lemma net15jQAdmOff01_update (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (x y : ℕ) :
    Net15jQAdmOff01 r J (Function.update (Function.update I 0 x) 1 y) ↔ Net15jQAdmOff01 r J I := by
  simp [Net15jQAdmOff01, Function.update_apply]

lemma locTet_01345_0345 (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    locTet v01345 (Function.update c {0, 3, 4, 5} x) = Function.update (locTet v01345 c) 1 x := by
  funext m; simp only [locTet, Function.update_apply]; fin_cases m <;> simp (config := {decide := true}) [v01345]

lemma locTet_01345_1345 (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    locTet v01345 (Function.update c {1, 3, 4, 5} x) = Function.update (locTet v01345 c) 0 x := by
  funext m; simp only [locTet, Function.update_apply]; fin_cases m <;> simp (config := {decide := true}) [v01345]

lemma locTet_02345_0345 (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    locTet v02345 (Function.update c {0, 3, 4, 5} x) = Function.update (locTet v02345 c) 1 x := by
  funext m; simp only [locTet, Function.update_apply]; fin_cases m <;> simp (config := {decide := true}) [v02345]

lemma locTet_02345_1345 (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    locTet v02345 (Function.update c {1, 3, 4, 5} x) = locTet v02345 c := by
  funext m; simp only [locTet, Function.update_apply]; fin_cases m <;> simp (config := {decide := true}) [v02345]

lemma locTet_12345_1345 (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    locTet v12345 (Function.update c {1, 3, 4, 5} x) = Function.update (locTet v12345 c) 1 x := by
  funext m; simp only [locTet, Function.update_apply]; fin_cases m <;> simp (config := {decide := true}) [v12345]

lemma locTet_12345_0345 (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    locTet v12345 (Function.update c {0, 3, 4, 5} x) = locTet v12345 c := by
  funext m; simp only [locTet, Function.update_apply]; fin_cases m <;> simp (config := {decide := true}) [v12345]

lemma revI_update_one (L : Fin 5 → ℕ) (x : ℕ) : revI (Function.update L 1 x) = Function.update (revI L) 3 x := by
  funext m; simp only [revI, Function.update_apply]; fin_cases m <;> simp (config := {decide := true})

lemma revI_update_zero (L : Fin 5 → ℕ) (x : ℕ) : revI (Function.update L 0 x) = Function.update (revI L) 4 x := by
  funext m; simp only [revI, Function.update_apply]; fin_cases m <;> simp (config := {decide := true})

/-- A tetrahedron colour does not change the face colouring on the triangles. -/
lemma locCol_update_tet (v : Fin 5 → Fin 6) (hv : Function.Injective v) (c : Finset (Fin 6) → ℕ)
    {T : Finset (Fin 6)} (hT : #T = 4) (x : ℕ) (F : Finset (Fin 5)) (hF : #F = 3) :
    locCol v (Function.update c T x) F = locCol v c F := by
  simp only [locCol, Function.update_apply]
  rw [if_neg]
  intro h
  have := congrArg Finset.card h
  rw [card_image_of_injective _ hv, hF, hT] at this
  omega

/-- The weight of the tetrahedron `0345` in the vertex order. -/
theorem cyTetWeight_0345 (col : Finset (Fin 6) → ℕ) :
    cyTetWeight r col {0, 3, 4, 5} = tlDelta r (col {0, 3, 4, 5}) /
      (tlTheta r (col {0, 3, 4, 5}) (col {3, 4, 5}) (col {0, 3, 5}) *
        tlTheta r (col {0, 3, 4, 5}) (col {0, 4, 5}) (col {0, 3, 4})) := by
  have hc : #({0, 3, 4, 5} : Finset (Fin 6)) = 4 := by decide
  have hv : ∀ i, ({0, 3, 4, 5} : Finset (Fin 6)).orderEmbOfFin hc i = (![0, 3, 4, 5] : Fin 4 → Fin 6) i := fun i =>
    (congrFun (orderEmbOfFin_unique hc (f := ![0, 3, 4, 5]) (by intro x; fin_cases x <;> decide) (by decide)) i).symm
  have e0 : ({0, 3, 4, 5} : Finset (Fin 6)).erase ((![0, 3, 4, 5] : Fin 4 → Fin 6) 0) = {3, 4, 5} := by decide
  have e2 : ({0, 3, 4, 5} : Finset (Fin 6)).erase ((![0, 3, 4, 5] : Fin 4 → Fin 6) 2) = {0, 3, 5} := by decide
  have e1 : ({0, 3, 4, 5} : Finset (Fin 6)).erase ((![0, 3, 4, 5] : Fin 4 → Fin 6) 1) = {0, 4, 5} := by decide
  have e3 : ({0, 3, 4, 5} : Finset (Fin 6)).erase ((![0, 3, 4, 5] : Fin 4 → Fin 6) 3) = {0, 3, 4} := by decide
  unfold cyTetWeight
  rw [dif_pos hc]
  simp only [hv, e0, e1, e2, e3]

/-- The weight of the tetrahedron `1345` in the vertex order. -/
theorem cyTetWeight_1345 (col : Finset (Fin 6) → ℕ) :
    cyTetWeight r col {1, 3, 4, 5} = tlDelta r (col {1, 3, 4, 5}) /
      (tlTheta r (col {1, 3, 4, 5}) (col {3, 4, 5}) (col {1, 3, 5}) *
        tlTheta r (col {1, 3, 4, 5}) (col {1, 4, 5}) (col {1, 3, 4})) := by
  have hc : #({1, 3, 4, 5} : Finset (Fin 6)) = 4 := by decide
  have hv : ∀ i, ({1, 3, 4, 5} : Finset (Fin 6)).orderEmbOfFin hc i = (![1, 3, 4, 5] : Fin 4 → Fin 6) i := fun i =>
    (congrFun (orderEmbOfFin_unique hc (f := ![1, 3, 4, 5]) (by intro x; fin_cases x <;> decide) (by decide)) i).symm
  have e0 : ({1, 3, 4, 5} : Finset (Fin 6)).erase ((![1, 3, 4, 5] : Fin 4 → Fin 6) 0) = {3, 4, 5} := by decide
  have e2 : ({1, 3, 4, 5} : Finset (Fin 6)).erase ((![1, 3, 4, 5] : Fin 4 → Fin 6) 2) = {1, 3, 5} := by decide
  have e1 : ({1, 3, 4, 5} : Finset (Fin 6)).erase ((![1, 3, 4, 5] : Fin 4 → Fin 6) 1) = {1, 4, 5} := by decide
  have e3 : ({1, 3, 4, 5} : Finset (Fin 6)).erase ((![1, 3, 4, 5] : Fin 4 → Fin 6) 3) = {1, 3, 4} := by decide
  unfold cyTetWeight
  rw [dif_pos hc]
  simp only [hv, e0, e1, e2, e3]

end Lightlike.TV
