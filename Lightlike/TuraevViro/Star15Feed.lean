import Lightlike.TuraevViro.Star33H33Feed
import Lightlike.TuraevViro.CraneYetterVertexZero

/-!
# The 1-5 move around the vertex `4`: the faces both local sums read

On a complex on `Fin 6`, the 1-5 move with core `{4}` (`craneYetter_move15_of_local`) replaces the star of the vertex
`4` (the five 4-simplices `univ.erase v`, `v ≠ 4`) by the single 4-simplex `univ.erase 4`, the move with core
`{0, 1, 2, 3, 5}`. The faces of the star of `{4}` are the triangles and tetrahedra containing `4` (`starCol_4`); the star
of `{0, 1, 2, 3, 5}` has none (`starCol_01235`). So both local sums read the outer colouring exactly on the triangles and
tetrahedra of `univ.erase 4` (`star15_relevant_iff`, `star15_relevant_four`, `star15_relevant_01235`), and two outer
colourings that agree there give the same local sums on both sides (`star15Sum_congr`). The local sum around
`{0, 1, 2, 3, 5}` is the vertex of `univ.erase 4` (`star15Sum_01235_unfold`).

The admissibility of the outer colouring (`star4OutAdm`) is the condition on the triads with no face containing `4`: the
two triads of each tetrahedron `{0, 1, 2, 3, 5}.erase v` (`tetQAdm`), the pairs of its faces opposite its sorted vertices
`t₀, t₂` and `t₁, t₃` (the pairing of `Net15jQAdm` and of the weight `cyTetWeight`).
-/

open Finset Lightlike.FourD Complex4

namespace Lightlike.TV

variable {r : ℕ}

/-- **The faces of the star of the vertex `4`**: the triangles and tetrahedra containing `4`. -/
lemma starCol_4 :
    starCol ({4} : Finset (Fin 6)) {4}ᶜ = univ.filter (fun F : Finset (Fin 6) => 4 ∈ F ∧ (#F = 3 ∨ #F = 4)) := by
  decide

/-- **The star of `{0, 1, 2, 3, 5}` has no triangle or tetrahedron as a face**: every face of it contains five vertices. -/
lemma starCol_01235 : starCol ({0, 1, 2, 3, 5} : Finset (Fin 6)) {0, 1, 2, 3, 5}ᶜ = ∅ := by
  decide

/-- **The relevant faces of the two sides of the 1-5 move agree**: a triangle or tetrahedron of a 4-simplex of the star
of `4` that is not a face of that star is a triangle or tetrahedron of the 4-simplex `univ.erase 4` (not a face of its
star), and conversely. -/
lemma star15_relevant_iff : ∀ F : Finset (Fin 6),
    ((∃ v ∉ ({4} : Finset (Fin 6)), F ⊆ univ.erase v) ∧ F ∉ starCol ({4} : Finset (Fin 6)) {4}ᶜ ↔
      (∃ v ∉ ({0, 1, 2, 3, 5} : Finset (Fin 6)), F ⊆ univ.erase v) ∧
        F ∉ starCol ({0, 1, 2, 3, 5} : Finset (Fin 6)) {0, 1, 2, 3, 5}ᶜ) ∨ ¬ (#F = 3 ∨ #F = 4) := by
  rw [starCol_4, starCol_01235]
  decide

/-- A relevant face of the star of `4` lies in `{0, 1, 2, 3, 5}`. -/
lemma star15_relevant_four : ∀ F : Finset (Fin 6), (#F = 3 ∨ #F = 4) →
    (∃ v ∉ ({4} : Finset (Fin 6)), F ⊆ univ.erase v) → F ∉ starCol ({4} : Finset (Fin 6)) {4}ᶜ →
      F ⊆ ({0, 1, 2, 3, 5} : Finset (Fin 6)) := by
  rw [starCol_4]
  decide

/-- A relevant face of the star of `{0, 1, 2, 3, 5}` lies in `{0, 1, 2, 3, 5}`. -/
lemma star15_relevant_01235 : ∀ F : Finset (Fin 6), (#F = 3 ∨ #F = 4) →
    (∃ v ∉ ({0, 1, 2, 3, 5} : Finset (Fin 6)), F ⊆ univ.erase v) →
      F ∉ starCol ({0, 1, 2, 3, 5} : Finset (Fin 6)) {0, 1, 2, 3, 5}ᶜ → F ⊆ ({0, 1, 2, 3, 5} : Finset (Fin 6)) := by
  rw [starCol_01235]
  decide

/-- **Both local sums of the 1-5 move read the outer colouring only on the triangles and tetrahedra of `univ.erase 4`**:
two colourings agreeing there give the same local sum around `4` and the same local sum around `{0, 1, 2, 3, 5}`, in
any orientation `o33 ε`. -/
theorem star15Sum_congr (ε : ℤˣ) {c c' : Finset (Fin 6) → ℕ}
    (h : ∀ F ⊆ ({0, 1, 2, 3, 5} : Finset (Fin 6)), (#F = 3 ∨ #F = 4) → c F = c' F) :
    star33Sum r {4} ε c = star33Sum r {4} ε c' ∧
      star33Sum r {0, 1, 2, 3, 5} ε c = star33Sum r {0, 1, 2, 3, 5} ε c' :=
  ⟨star33Sum_congr34 _ ε fun F h34 hv hnot => h F (star15_relevant_four F h34 hv hnot) h34,
    star33Sum_congr34 _ ε fun F h34 hv hnot => h F (star15_relevant_01235 F h34 hv hnot) h34⟩

/-- **The local sum around `{0, 1, 2, 3, 5}` is the vertex of the single 4-simplex `univ.erase 4`**: its star has no
triangle or tetrahedron to sum over (`starCol_01235`), and its one 4-simplex is oriented by `o33 ε`. -/
theorem star15Sum_01235_unfold (ε : ℤˣ) (c : Finset (Fin 6) → ℕ) :
    star33Sum r {0, 1, 2, 3, 5} ε c = cyVertexAt r c (univ.erase 4) (o33 ε (univ.erase 4)) := by
  have h3 : starFaces ({0, 1, 2, 3, 5} : Finset (Fin 6)) {0, 1, 2, 3, 5}ᶜ 3 = ∅ := by decide
  have h4 : starFaces ({0, 1, 2, 3, 5} : Finset (Fin 6)) {0, 1, 2, 3, 5}ᶜ 4 = ∅ := by decide
  have hc : ({0, 1, 2, 3, 5} : Finset (Fin 6))ᶜ = {4} := by decide
  have hg : ∀ d, glueCol ∅ ∅ c d = c := fun d => by funext F; simp [glueCol]
  rw [star33Sum, cyStarLocal, starCol_01235, pi_empty, sum_singleton, cyStarW, h3, h4, prod_empty, prod_empty,
    one_mul, one_mul, union_compl, hc, prod_singleton, hg]

/-- **The two triads of a coloured tetrahedron** `T = {t₀ < t₁ < t₂ < t₃}`: the faces opposite `t₀` and `t₂` with `T`,
and the faces opposite `t₁` and `t₃` with `T`, admissible within the level. This is the pairing of the triads of
`Net15jQAdm` (two at each tetrahedron of a 4-simplex, in its sorted frame) and of the weight `cyTetWeight`. -/
def tetQAdm (r : ℕ) (c : Finset (Fin 6) → ℕ) (T : Finset (Fin 6)) (hT : #T = 4) : Prop :=
  qAdm r (c (T.erase (T.orderEmbOfFin hT 0))) (c (T.erase (T.orderEmbOfFin hT 2))) (c T) ∧
    qAdm r (c (T.erase (T.orderEmbOfFin hT 1))) (c (T.erase (T.orderEmbOfFin hT 3))) (c T)

/-- **The outer triads of the star of `4` are admissible within the level**: the triads with no face containing `4`,
the two triads of each tetrahedron `{0, 1, 2, 3, 5}.erase v` of the 4-simplex `univ.erase 4`. -/
def star4OutAdm (r : ℕ) (c : Finset (Fin 6) → ℕ) : Prop :=
  ∀ v (hv : v ∈ ({0, 1, 2, 3, 5} : Finset (Fin 6))),
    tetQAdm r c (({0, 1, 2, 3, 5} : Finset (Fin 6)).erase v) (by rw [card_erase_of_mem hv]; decide)

/-- Non-vacuity: the zero colouring is outer-admissible at every level. -/
example : star4OutAdm r (fun _ => 0) := by
  intro v hv
  unfold tetQAdm qAdm Lightlike.Pentagon.Tri
  beta_reduce
  omega

end Lightlike.TV
