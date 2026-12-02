import Lightlike.TuraevViro.Star24BeforeUnfold

/-!
# The local sum of the 2-4 star around `45`, unfolded

After the 2-4 move with core `σ = 0123` the star of `τ = 45` has the triangles `045, 145, 245, 345`, the tetrahedra
`0145, 0245, 0345, 1245, 1345, 2345` and the 4-simplices `12345, 02345, 01345, 01245`. The local sum
`star33Sum r {4, 5} (-1) c` (orientation `o33 (-1)`, the one under which the local 2-4 identity holds) is the tenfold
sum over the colours of these faces of their loop values, their weights and the four vertices, those of `12345` and
`01345` conjugated (`star24Sum_after_unfold`). This is an unfolding only: it says nothing about the move.
-/

open Finset

namespace Lightlike.TV

/-- The colouring `c` with the triangles `045, 145, 245, 345` coloured `a, b, d, e` and the tetrahedra
`0145, 0245, 0345, 1245, 1345, 2345` coloured `t₁, …, t₆`. -/
def star24Col (c : Finset (Fin 6) → ℕ) (a b d e t₁ t₂ t₃ t₄ t₅ t₆ : ℕ) : Finset (Fin 6) → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update c
      {2, 3, 4, 5} t₆) {1, 3, 4, 5} t₅) {1, 2, 4, 5} t₄) {0, 3, 4, 5} t₃) {0, 2, 4, 5} t₂) {0, 1, 4, 5} t₁)
      {3, 4, 5} e) {2, 4, 5} d) {1, 4, 5} b) {0, 4, 5} a

lemma starCol_45 :
    starCol ({4, 5} : Finset (Fin 6)) {4, 5}ᶜ =
      insert {0, 4, 5} (insert {1, 4, 5} (insert {2, 4, 5} (insert {3, 4, 5} (insert {0, 1, 4, 5}
        (insert {0, 2, 4, 5} (insert {0, 3, 4, 5} (insert {1, 2, 4, 5} (insert {1, 3, 4, 5}
          (insert {2, 3, 4, 5} ∅))))))))) := by
  decide

lemma compl_45 : ({4, 5} : Finset (Fin 6))ᶜ = {0, 1, 2, 3} := by decide

lemma starFaces_45_three :
    starFaces ({4, 5} : Finset (Fin 6)) {4, 5}ᶜ 3 = {{0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}} := by decide

lemma starFaces_45_four :
    starFaces ({4, 5} : Finset (Fin 6)) {4, 5}ᶜ 4 =
      {{0, 1, 4, 5}, {0, 2, 4, 5}, {0, 3, 4, 5}, {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}} := by decide

section pi

variable {V : Type*} [LinearOrder V]

lemma sum_pi_insert2_gen {M : Type*} [AddCommMonoid M] {S : Finset (Finset V)} {a b : Finset V}
    (ha : a ∉ insert b S) (hb : b ∉ S) (t : Finset V → Finset ℕ) (F : (Finset V → ℕ) → M) :
    ∑ σ ∈ (insert a (insert b S)).pi t, F (Lightlike.PR.extS _ σ) =
      ∑ σ ∈ S.pi t, ∑ x ∈ t b, ∑ y ∈ t a, F (Function.update (Function.update (Lightlike.PR.extS S σ) b x) a y) := by
  rw [sum_pi_insert_gen ha, sum_pi_insert_gen hb (F := fun g => ∑ y ∈ t a, F (Function.update g a y))]

lemma sum_pi_insert10_gen {M : Type*} [AddCommMonoid M] {S : Finset (Finset V)}
    {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : Finset V}
    (h₁ : a₁ ∉ insert a₂ (insert a₃ (insert a₄ (insert a₅ (insert a₆ (insert a₇ (insert a₈ (insert a₉
      (insert a₁₀ S)))))))))
    (h₂ : a₂ ∉ insert a₃ (insert a₄ (insert a₅ (insert a₆ (insert a₇ (insert a₈ (insert a₉ (insert a₁₀ S))))))))
    (h₃ : a₃ ∉ insert a₄ (insert a₅ (insert a₆ (insert a₇ (insert a₈ (insert a₉ (insert a₁₀ S)))))))
    (h₄ : a₄ ∉ insert a₅ (insert a₆ (insert a₇ (insert a₈ (insert a₉ (insert a₁₀ S))))))
    (h₅ : a₅ ∉ insert a₆ (insert a₇ (insert a₈ (insert a₉ (insert a₁₀ S)))))
    (h₆ : a₆ ∉ insert a₇ (insert a₈ (insert a₉ (insert a₁₀ S))))
    (h₇ : a₇ ∉ insert a₈ (insert a₉ (insert a₁₀ S))) (h₈ : a₈ ∉ insert a₉ (insert a₁₀ S))
    (h₉ : a₉ ∉ insert a₁₀ S) (h₁₀ : a₁₀ ∉ S) (t : Finset V → Finset ℕ) (F : (Finset V → ℕ) → M) :
    ∑ σ ∈ (insert a₁ (insert a₂ (insert a₃ (insert a₄ (insert a₅ (insert a₆ (insert a₇ (insert a₈ (insert a₉
      (insert a₁₀ S)))))))))).pi t, F (Lightlike.PR.extS _ σ) =
      ∑ σ ∈ S.pi t, ∑ x₁₀ ∈ t a₁₀, ∑ x₉ ∈ t a₉, ∑ x₈ ∈ t a₈, ∑ x₇ ∈ t a₇, ∑ x₆ ∈ t a₆, ∑ x₅ ∈ t a₅,
        ∑ x₄ ∈ t a₄, ∑ x₃ ∈ t a₃, ∑ x₂ ∈ t a₂, ∑ x₁ ∈ t a₁,
          F (Function.update (Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update (Function.update (Function.update (Function.update
              (Lightlike.PR.extS S σ) a₁₀ x₁₀) a₉ x₉) a₈ x₈) a₇ x₇) a₆ x₆) a₅ x₅) a₄ x₄) a₃ x₃) a₂ x₂) a₁ x₁) := by
  rw [sum_pi_insert4_gen h₁ h₂ h₃ h₄,
    sum_pi_insert4_gen h₅ h₆ h₇ h₈ (F := fun g => ∑ x₄ ∈ t a₄, ∑ x₃ ∈ t a₃, ∑ x₂ ∈ t a₂, ∑ x₁ ∈ t a₁,
      F (Function.update (Function.update (Function.update (Function.update g a₄ x₄) a₃ x₃) a₂ x₂) a₁ x₁)),
    sum_pi_insert2_gen h₉ h₁₀ (F := fun g => ∑ x₈ ∈ t a₈, ∑ x₇ ∈ t a₇, ∑ x₆ ∈ t a₆, ∑ x₅ ∈ t a₅,
      ∑ x₄ ∈ t a₄, ∑ x₃ ∈ t a₃, ∑ x₂ ∈ t a₂, ∑ x₁ ∈ t a₁,
        F (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update g a₈ x₈) a₇ x₇) a₆ x₆) a₅ x₅) a₄ x₄) a₃ x₃) a₂ x₂)
          a₁ x₁))]

end pi

lemma glueCol_star24 (c g : Finset (Fin 6) → ℕ) (a b d e t₁ t₂ t₃ t₄ t₅ t₆ : ℕ) :
    glueCol ∅ ((insert {0, 4, 5} (insert {1, 4, 5} (insert {2, 4, 5} (insert {3, 4, 5} (insert {0, 1, 4, 5}
        (insert {0, 2, 4, 5} (insert {0, 3, 4, 5} (insert {1, 2, 4, 5} (insert {1, 3, 4, 5}
          (insert {2, 3, 4, 5} ∅)))))))))) : Finset (Finset (Fin 6))) c
        (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update g
            {2, 3, 4, 5} t₆) {1, 3, 4, 5} t₅) {1, 2, 4, 5} t₄) {0, 3, 4, 5} t₃) {0, 2, 4, 5} t₂) {0, 1, 4, 5} t₁)
            {3, 4, 5} e) {2, 4, 5} d) {1, 4, 5} b) {0, 4, 5} a) =
      star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆ := by
  funext F
  unfold glueCol star24Col
  by_cases hF : F = {0, 4, 5} ∨ F = {1, 4, 5} ∨ F = {2, 4, 5} ∨ F = {3, 4, 5} ∨ F = {0, 1, 4, 5} ∨
      F = {0, 2, 4, 5} ∨ F = {0, 3, 4, 5} ∨ F = {1, 2, 4, 5} ∨ F = {1, 3, 4, 5} ∨ F = {2, 3, 4, 5}
  · have hm : F ∈ ((insert {0, 4, 5} (insert {1, 4, 5} (insert {2, 4, 5} (insert {3, 4, 5} (insert {0, 1, 4, 5}
        (insert {0, 2, 4, 5} (insert {0, 3, 4, 5} (insert {1, 2, 4, 5} (insert {1, 3, 4, 5}
          (insert {2, 3, 4, 5} ∅)))))))))) : Finset (Finset (Fin 6))) := by
      simp only [mem_insert, Finset.notMem_empty, or_false]; exact hF
    rw [if_pos hm]
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [Function.update_apply, if_true, if_false]
  · have hm : F ∉ ((insert {0, 4, 5} (insert {1, 4, 5} (insert {2, 4, 5} (insert {3, 4, 5} (insert {0, 1, 4, 5}
        (insert {0, 2, 4, 5} (insert {0, 3, 4, 5} (insert {1, 2, 4, 5} (insert {1, 3, 4, 5}
          (insert {2, 3, 4, 5} ∅)))))))))) : Finset (Finset (Fin 6))) := by
      simp only [mem_insert, Finset.notMem_empty, or_false]; exact hF
    rw [if_neg hm]
    push_neg at hF
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hF
    simp only [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
      Function.update_of_ne h4, Function.update_of_ne h5, Function.update_of_ne h6, Function.update_of_ne h7,
      Function.update_of_ne h8, Function.update_of_ne h9, Function.update_of_ne h10]

set_option maxHeartbeats 1600000 in
/-- **The local sum of the 2-4 star around `45`, unfolded**, in the orientation `o33 (-1)`. -/
theorem star24Sum_after_unfold (r : ℕ) (c : Finset (Fin 6) → ℕ) :
    star33Sum r {4, 5} (-1) c =
      ∑ t₆ ∈ range (r - 1), ∑ t₅ ∈ range (r - 1), ∑ t₄ ∈ range (r - 1), ∑ t₃ ∈ range (r - 1),
      ∑ t₂ ∈ range (r - 1), ∑ t₁ ∈ range (r - 1), ∑ e ∈ range (r - 1), ∑ d ∈ range (r - 1),
      ∑ b ∈ range (r - 1), ∑ a ∈ range (r - 1),
        cyStarW r {4, 5} {4, 5}ᶜ (o33 (-1)) (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) := by
  have key := sum_pi_insert10_gen (M := ℂ) (S := ∅) (a₁ := ({0, 4, 5} : Finset (Fin 6))) (a₂ := {1, 4, 5})
    (a₃ := {2, 4, 5}) (a₄ := {3, 4, 5}) (a₅ := {0, 1, 4, 5}) (a₆ := {0, 2, 4, 5}) (a₇ := {0, 3, 4, 5})
    (a₈ := {1, 2, 4, 5}) (a₉ := {1, 3, 4, 5}) (a₁₀ := {2, 3, 4, 5}) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Finset.notMem_empty _)
    (fun _ => range (r - 1)) (fun g => cyStarW r {4, 5} {4, 5}ᶜ (o33 (-1))
      (glueCol ∅ ((insert {0, 4, 5} (insert {1, 4, 5} (insert {2, 4, 5} (insert {3, 4, 5} (insert {0, 1, 4, 5}
        (insert {0, 2, 4, 5} (insert {0, 3, 4, 5} (insert {1, 2, 4, 5} (insert {1, 3, 4, 5}
          (insert {2, 3, 4, 5} ∅)))))))))) : Finset (Finset (Fin 6))) c g))
  rw [star33Sum, cyStarLocal, starCol_45, key, pi_empty, sum_singleton]
  simp only [glueCol_star24]

end Lightlike.TV
