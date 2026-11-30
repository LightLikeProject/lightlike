import Lightlike.TuraevViro.CraneYetter
import Lightlike.SpinFoam.Move33

/-!
# The Crane–Yetter state sum under a Pachner move: the global bookkeeping

For a move `IsMove K σ τ`: the weight of a colouring is the weight `cyOuterW` of the faces not containing `σ` times the
weights around `σ` (`craneYetterWeight_eq_outer`), and the outer weight is the same before and after the move for
orientations that agree away from the star (`cyOuterW_move`). `sum_pi_union_gen` splits a sum over the colourings of
`S ∪ A` (disjoint) into the colourings of `S` and of `A` (`glueCol`), for any value monoid.
-/

open Finset Lightlike.FourD Complex4

namespace Lightlike.TV

variable {V : Type*} [LinearOrder V] {K : Complex4 V} {σ τ : Finset V}

/-- The weight of the faces of `K` that do not contain `σ`. -/
noncomputable def cyOuterW (r : ℕ) (K : Complex4 V) (σ : Finset V) (o : Finset V → ℤ) (col : Finset V → ℕ) : ℂ :=
  (∏ f ∈ K.tris.filter (fun f => ¬ σ ⊆ f), (tlDelta r (col f) : ℂ)) *
    (∏ t ∈ K.tets.filter (fun t => ¬ σ ⊆ t), (cyTetWeight r col t : ℂ)) *
    ∏ s ∈ K.simps.filter (fun s => ¬ σ ⊆ s), cyVertexAt r col s (o s)

/-- **The Crane–Yetter weight around a shared simplex `σ`**: the weight away from `σ`, times the loop values of the
triangles and the weights of the tetrahedra containing `σ`, times the vertices of the 4-simplices `(σ ∪ τ) \ {v}`. -/
theorem craneYetterWeight_eq_outer (r : ℕ) (h : IsMove K σ τ) (o : Finset V → ℤ) (col : Finset V → ℕ) :
    craneYetterWeight r K o col = cyOuterW r K σ o col *
      ((∏ f ∈ K.tris.filter (σ ⊆ ·), (tlDelta r (col f) : ℂ)) *
        (∏ t ∈ K.tets.filter (σ ⊆ ·), (cyTetWeight r col t : ℂ)) *
        ∏ v ∈ τ, cyVertexAt r col ((σ ∪ τ).erase v) (o ((σ ∪ τ).erase v))) := by
  rw [craneYetterWeight, cyOuterW, ← prod_filter_mul_prod_filter_not K.tris (σ ⊆ ·),
    ← prod_filter_mul_prod_filter_not K.tets (σ ⊆ ·), ← prod_filter_mul_prod_filter_not K.simps (σ ⊆ ·),
    h.filter_simps, prod_image fun x hx y hy hxy =>
      erase_injOn_union (mem_union_right σ hx) (mem_union_right σ hy) hxy]
  ring

/-- **The outer weight is unchanged by the move**, for orientations that agree away from the star. -/
theorem cyOuterW_move (r : ℕ) (h : IsMove K σ τ) {o o' : Finset V → ℤ}
    (ho : ∀ s ∈ K.simps, ¬ σ ⊆ s → o' s = o s) (col : Finset V → ℕ) :
    cyOuterW r (move K h) τ o' col = cyOuterW r K σ o col := by
  unfold cyOuterW
  rw [Lightlike.SpinFoam.faces_filter_move h 2, Lightlike.SpinFoam.faces_filter_move h 3, h.filter_move]
  congr 1
  refine prod_congr rfl fun s hs => ?_
  obtain ⟨hs, hσ⟩ := mem_filter.mp hs
  rw [ho s hs hσ]

/-- Summing over the colourings of `insert a S` is summing over `S`, then over the colour of `a` (any value monoid). -/
lemma sum_pi_insert_gen {M : Type*} [AddCommMonoid M] {S : Finset (Finset V)} {a : Finset V} (ha : a ∉ S)
    (t : Finset V → Finset ℕ) (F : (Finset V → ℕ) → M) :
    ∑ c ∈ (insert a S).pi t, F (Lightlike.PR.extS (insert a S) c) =
      ∑ c ∈ S.pi t, ∑ x ∈ t a, F (Function.update (Lightlike.PR.extS S c) a x) := by
  have hdisj : (t a : Set ℕ).PairwiseDisjoint fun b => (S.pi t).image (Pi.cons S a b) := by
    intro x _ y _ hxy
    simp only [Function.onFun]
    rw [disjoint_left]
    intro f hf hf'
    obtain ⟨σ, _, rfl⟩ := mem_image.mp hf
    obtain ⟨σ', _, h⟩ := mem_image.mp hf'
    have := congrFun (congrFun h a) (mem_insert_self a S)
    simp only [Pi.cons_same] at this
    exact hxy this.symm
  rw [pi_insert ha, sum_biUnion hdisj, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_image (fun σ _ σ' _ h => Pi.cons_injective ha h)]
  exact sum_congr rfl fun σ _ => by rw [Lightlike.PR.extS_cons ha]

/-- The colouring of `S ∪ A` (disjoint) built from colourings of `S` and of `A`. -/
def glueCol (S A : Finset (Finset V)) (c : Finset V → ℕ) (d : Finset V → ℕ) : Finset V → ℕ :=
  fun f => if f ∈ A then d f else c f

/-- **Splitting a colouring sum** into the colourings of `S` and those of a disjoint set `A`. -/
theorem sum_pi_union_gen {M : Type*} [AddCommMonoid M] (t : Finset V → Finset ℕ) (F : (Finset V → ℕ) → M)
    (S : Finset (Finset V)) :
    ∀ A : Finset (Finset V), Disjoint S A →
      ∑ c ∈ (S ∪ A).pi t, F (Lightlike.PR.extS (S ∪ A) c) =
        ∑ c ∈ S.pi t, ∑ d ∈ A.pi t, F (glueCol S A (Lightlike.PR.extS S c) (Lightlike.PR.extS A d)) := by
  intro A
  induction A using Finset.induction_on generalizing F with
  | empty =>
    intro _
    rw [union_empty]
    refine sum_congr rfl fun c _ => ?_
    simp only [pi_empty, sum_singleton]
    congr 1
  | insert a A haA ih =>
    intro hd
    have haS : a ∉ S := fun h => disjoint_left.mp hd h (mem_insert_self a A)
    have hd' : Disjoint S A := disjoint_of_subset_right (subset_insert a A) hd
    rw [union_insert, sum_pi_insert_gen (by simp [haS, haA]),
      ih (fun g => ∑ x ∈ t a, F (Function.update g a x)) hd']
    refine sum_congr rfl fun c _ => ?_
    rw [sum_pi_insert_gen haA (F := fun g => F (glueCol S (insert a A) (Lightlike.PR.extS S c) g))]
    refine sum_congr rfl fun d _ => sum_congr rfl fun x _ => ?_
    congr 1
    ext f
    by_cases hfa : f = a
    · subst hfa; simp [glueCol, Function.update]
    · simp [glueCol, Function.update, hfa]

end Lightlike.TV
