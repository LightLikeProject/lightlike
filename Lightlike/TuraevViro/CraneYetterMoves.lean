import Lightlike.TuraevViro.CraneYetter
import Lightlike.SpinFoam.Move33

/-!
# The Crane–Yetter state sum under a Pachner move: the global bookkeeping

For a move `IsMove K σ τ`: the weight of a colouring is the weight `cyOuterW` of the faces not containing `σ` times the
weights around `σ` (`craneYetterWeight_eq_outer`), and the outer weight is the same before and after the move for
orientations that agree away from the star (`cyOuterW_move`). `sum_pi_union_gen` splits a sum over the colourings of
`S ∪ A` (disjoint) into the colourings of `S` and of `A` (`glueCol`), for any value monoid. Hence the state sum is the sum
over the outer colourings of `cyOuterW` times the local sum `cyLocal` of the star (`craneYetter_eq_outer_sum`), and a
local identity for every outer colouring gives the invariance under the move (`craneYetter_move_of_local`); for the 3-3 move the vertices and edges are
unchanged (`SpinFoam.faces_move_of_lt`), so equal local sums suffice (`craneYetter_move33_of_local`). In general the `k`-faces containing `σ` are
`C(#τ, k + 1 - #σ)` (`card_faces_filter_subset`), so the 2-4 move needs `L' = N L` (`craneYetter_move24_of_local`) and
the 1-5 move `N⁴ L' = L` (`craneYetter_move15_of_local`); with 4-2 and 5-1 from the inverse move this gives every move
from the local identities (`craneYetter_move_of_locals`; the local identities are hypotheses here).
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

/-- The vertex of `s` depends only on the colours of the faces of `s`. -/
lemma cyVertexAt_congr (r : ℕ) {col col' : Finset V → ℕ} {s : Finset V} (o : ℤ) (hcol : ∀ f ⊆ s, col f = col' f) :
    cyVertexAt r col s o = cyVertexAt r col' s o := by
  by_cases h : #s = 5
  · have e1 : (fun F : Finset (Fin 5) => col (F.map (s.orderEmbOfFin h).toEmbedding)) =
        fun F => col' (F.map (s.orderEmbOfFin h).toEmbedding) := by
      funext F
      refine hcol _ fun x hx => ?_
      obtain ⟨y, -, rfl⟩ := mem_map.mp hx
      exact s.orderEmbOfFin_mem h y
    have e2 : (fun m : Fin 5 => col (s.erase (s.orderEmbOfFin h m))) =
        fun m => col' (s.erase (s.orderEmbOfFin h m)) := funext fun m => hcol _ (erase_subset _ _)
    simp only [cyVertexAt, dif_pos h, e1, e2]
  · simp only [cyVertexAt, dif_neg h]

/-- The weight of a tetrahedron depends only on the colours of its faces. -/
lemma cyTetWeight_congr (r : ℕ) {col col' : Finset V → ℕ} {t : Finset V} (hcol : ∀ f ⊆ t, col f = col' f) :
    cyTetWeight r col t = cyTetWeight r col' t := by
  unfold cyTetWeight
  split_ifs with h
  · simp only [hcol t subset_rfl, hcol _ (erase_subset _ t)]
  · rfl

/-- The outer weight depends only on the colours of the faces not containing `σ`. -/
lemma cyOuterW_congr (r : ℕ) (K : Complex4 V) (σ : Finset V) (o : Finset V → ℤ) {col col' : Finset V → ℕ}
    (hcol : ∀ f, ¬ σ ⊆ f → col f = col' f) : cyOuterW r K σ o col = cyOuterW r K σ o col' := by
  have hsub : ∀ {s : Finset V}, ¬ σ ⊆ s → ∀ f ⊆ s, col f = col' f :=
    fun hs f hf => hcol f fun h => hs (h.trans hf)
  unfold cyOuterW
  congr 1
  · congr 1
    · exact prod_congr rfl fun f hf => by rw [hcol f (mem_filter.mp hf).2]
    · exact prod_congr rfl fun t ht => by rw [cyTetWeight_congr r (hsub (mem_filter.mp ht).2)]
  · exact prod_congr rfl fun s hs => cyVertexAt_congr r _ (hsub (mem_filter.mp hs).2)

/-- The weight of the faces containing `σ` (the star of the move). -/
noncomputable def cyInnerW (r : ℕ) (K : Complex4 V) (σ τ : Finset V) (o : Finset V → ℤ) (col : Finset V → ℕ) : ℂ :=
  (∏ f ∈ K.tris.filter (σ ⊆ ·), (tlDelta r (col f) : ℂ)) *
    (∏ t ∈ K.tets.filter (σ ⊆ ·), (cyTetWeight r col t : ℂ)) *
    ∏ v ∈ τ, cyVertexAt r col ((σ ∪ τ).erase v) (o ((σ ∪ τ).erase v))

/-- **The local sum of a move**: for an outer colouring `c`, the sum over the colours of the faces containing `σ` of the
weight of the star. -/
noncomputable def cyLocal (r : ℕ) (K : Complex4 V) (σ τ : Finset V) (o : Finset V → ℤ) (c : Finset V → ℕ) : ℂ :=
  ∑ d ∈ ((Lightlike.SpinFoam.colFaces K).filter (σ ⊆ ·)).pi (fun _ => range (r - 1)),
    cyInnerW r K σ τ o (glueCol ((Lightlike.SpinFoam.colFaces K).filter (¬ σ ⊆ ·))
      ((Lightlike.SpinFoam.colFaces K).filter (σ ⊆ ·)) c
      (Lightlike.PR.extS ((Lightlike.SpinFoam.colFaces K).filter (σ ⊆ ·)) d))

/-- **The state sum around a move**: the sum over the outer colourings of the outer weight times the local sum. -/
theorem craneYetter_eq_outer_sum (r : ℕ) (h : IsMove K σ τ) (o : Finset V → ℤ) :
    craneYetter r K o = (cyN r : ℂ) ^ (((K.faces 0).card : ℤ) - (K.faces 1).card) *
      ∑ c ∈ ((Lightlike.SpinFoam.colFaces K).filter (¬ σ ⊆ ·)).pi (fun _ => range (r - 1)),
        cyOuterW r K σ o (Lightlike.PR.extS ((Lightlike.SpinFoam.colFaces K).filter (¬ σ ⊆ ·)) c) *
          cyLocal r K σ τ o (Lightlike.PR.extS ((Lightlike.SpinFoam.colFaces K).filter (¬ σ ⊆ ·)) c) := by
  set O := (Lightlike.SpinFoam.colFaces K).filter (¬ σ ⊆ ·) with hO
  set A := (Lightlike.SpinFoam.colFaces K).filter (σ ⊆ ·) with hA
  have hOA : Lightlike.SpinFoam.colFaces K = O ∪ A := by
    rw [hO, hA, union_comm, filter_union_filter_not_eq]
  have hdisj : Disjoint O A := by
    rw [hO, hA]; exact disjoint_filter.mpr fun f _ h1 h2 => h1 h2
  unfold craneYetter
  congr 1
  rw [hOA, sum_pi_union_gen _ _ O A hdisj]
  refine sum_congr rfl fun c _ => ?_
  unfold cyLocal
  rw [← hO, ← hA, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [craneYetterWeight_eq_outer r h]
  congr 1
  refine cyOuterW_congr r K σ o fun f hf => ?_
  have hfA : f ∉ A := fun hm => hf (mem_filter.mp hm).2
  simp only [glueCol, if_neg hfA]

/-- **A local identity gives the invariance under the move**: if for every outer colouring the local sums before and
after the move agree up to the powers of `N` of the two state sums, and the orientations agree away from the star, then
the state sum is unchanged by the move. -/
theorem craneYetter_move_of_local (r : ℕ) (h : IsMove K σ τ) {o o' : Finset V → ℤ}
    (ho : ∀ s ∈ K.simps, ¬ σ ⊆ s → o' s = o s)
    (hloc : ∀ c : Finset V → ℕ,
      (cyN r : ℂ) ^ ((((move K h).faces 0).card : ℤ) - ((move K h).faces 1).card) * cyLocal r (move K h) τ σ o' c =
        (cyN r : ℂ) ^ (((K.faces 0).card : ℤ) - (K.faces 1).card) * cyLocal r K σ τ o c) :
    craneYetter r (move K h) o' = craneYetter r K o := by
  rw [craneYetter_eq_outer_sum r h.symm o', craneYetter_eq_outer_sum r h o,
    Lightlike.SpinFoam.colFaces_filter_move h, mul_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [cyOuterW_move r h ho, mul_left_comm, hloc, mul_left_comm]

/-- **The 3-3 move from its local identity**: with `#σ = #τ = 3` the vertices and edges are unchanged, so the local sums
must agree. -/
theorem craneYetter_move33_of_local (r : ℕ) (h : IsMove K σ τ) (hσ : #σ = 3) {o o' : Finset V → ℤ}
    (ho : ∀ s ∈ K.simps, ¬ σ ⊆ s → o' s = o s)
    (hloc : ∀ c : Finset V → ℕ, cyLocal r (move K h) τ σ o' c = cyLocal r K σ τ o c) :
    craneYetter r (move K h) o' = craneYetter r K o := by
  have hτ : #τ = 3 := by have := h.card; omega
  refine craneYetter_move_of_local r h ho fun c => ?_
  rw [Lightlike.SpinFoam.faces_move_of_lt h (k := 0) (by omega) (by omega),
    Lightlike.SpinFoam.faces_move_of_lt h (k := 1) (by omega) (by omega), hloc]

/-- **The `k`-faces containing `σ`** are the `σ ∪ τ'` with `τ' ⊆ τ` of size `k + 1 - #σ`; there are
`C(#τ, k + 1 - #σ)` of them. -/
lemma card_faces_filter_subset (h : IsMove K σ τ) {k : ℕ} (h1 : #σ ≤ k + 1) (h2 : k + 1 < #σ + #τ) :
    #((K.faces k).filter (σ ⊆ ·)) = (#τ).choose (k + 1 - #σ) := by
  have e : (K.faces k).filter (σ ⊆ ·) = (τ.powersetCard (k + 1 - #σ)).image (σ ∪ ·) := by
    ext f
    have key := congrArg (f ∈ ·) h.filter_allFaces_eq_image
    simp only [mem_filter, mem_image, mem_erase, mem_powerset, eq_iff_iff] at key
    simp only [mem_filter, Lightlike.SpinFoam.mem_faces_iff, mem_image, mem_powersetCard]
    constructor
    · rintro ⟨⟨hf, hc⟩, hσf⟩
      obtain ⟨τ', ⟨-, hτ'⟩, rfl⟩ := key.mp ⟨hf, hσf⟩
      refine ⟨τ', ⟨hτ', ?_⟩, rfl⟩
      rw [card_union_of_disjoint (h.disj.mono_right hτ')] at hc
      omega
    · rintro ⟨τ', ⟨hτ', hc⟩, rfl⟩
      have hcu : #(σ ∪ τ') = k + 1 := by rw [card_union_of_disjoint (h.disj.mono_right hτ')]; omega
      refine ⟨⟨(key.mpr ⟨τ', ⟨fun he => ?_, hτ'⟩, rfl⟩).1, hcu⟩, subset_union_left⟩
      rw [he] at hc; omega
  rw [e, card_image_of_injOn, card_powersetCard]
  intro a ha b hb hab
  have ha' := (mem_powersetCard.mp ha).1
  have hb' := (mem_powersetCard.mp hb).1
  have hab : σ ∪ a = σ ∪ b := hab
  ext x
  constructor
  · intro hx
    rcases mem_union.mp (hab ▸ mem_union_right σ hx : x ∈ σ ∪ b) with hxσ | hxb
    · exact absurd (ha' hx) (disjoint_left.mp h.disj hxσ)
    · exact hxb
  · intro hx
    rcases mem_union.mp (hab ▸ mem_union_right σ hx : x ∈ σ ∪ a) with hxσ | hxa
    · exact absurd (hb' hx) (disjoint_left.mp h.disj hxσ)
    · exact hxa

/-- No `k`-face contains `σ` when `σ` has more than `k + 1` vertices. -/
lemma faces_filter_subset_eq_empty {K : Complex4 V} {σ : Finset V} {k : ℕ} (h1 : k + 1 < #σ) :
    (K.faces k).filter (σ ⊆ ·) = ∅ :=
  filter_false_of_mem fun f hf hσf => by have := card_le_card hσf; rw [card_of_mem_faces hf] at this; omega

/-- The number of `k`-faces before and after the move. -/
lemma card_faces_move (h : IsMove K σ τ) (k : ℕ) :
    #((move K h).faces k) + #((K.faces k).filter (σ ⊆ ·)) =
      #(K.faces k) + #(((move K h).faces k).filter (τ ⊆ ·)) := by
  have e := Lightlike.SpinFoam.faces_filter_move h k
  have a := card_filter_add_card_filter_not (s := (move K h).faces k) (p := fun f => τ ⊆ f)
  have b := card_filter_add_card_filter_not (s := K.faces k) (p := fun f => σ ⊆ f)
  rw [e] at a
  omega

lemma cyN_pos {r : ℕ} (hr : 2 ≤ r) : 0 < cyN r := by
  unfold cyN
  have := sin_pi_div_pos hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  positivity

/-- **The 2-4 move from its local identity**: the move adds the edge `τ`, so the local sum after the move must be `N`
times the one before. -/
theorem craneYetter_move24_of_local {r : ℕ} (hr : 2 ≤ r) (h : IsMove K σ τ) (hσ : #σ = 4) {o o' : Finset V → ℤ}
    (ho : ∀ s ∈ K.simps, ¬ σ ⊆ s → o' s = o s)
    (hloc : ∀ c : Finset V → ℕ, cyLocal r (move K h) τ σ o' c = (cyN r : ℂ) * cyLocal r K σ τ o c) :
    craneYetter r (move K h) o' = craneYetter r K o := by
  have hτ : #τ = 2 := by have := h.card; omega
  have c0 := card_faces_move h 0
  have c1 := card_faces_move h 1
  rw [faces_filter_subset_eq_empty (by omega), card_empty,
    faces_filter_subset_eq_empty (K := move K h) (σ := τ) (by omega), card_empty] at c0
  rw [faces_filter_subset_eq_empty (by omega), card_empty,
    card_faces_filter_subset h.symm (by omega) (by omega), hσ, hτ] at c1
  have hN : (cyN r : ℂ) ≠ 0 := by exact_mod_cast (cyN_pos hr).ne'
  refine craneYetter_move_of_local r h ho fun c => ?_
  have he : (((move K h).faces 0).card : ℤ) - ((move K h).faces 1).card =
      (((K.faces 0).card : ℤ) - (K.faces 1).card) - 1 := by
    simp only [Nat.choose_zero_right, show 1 + 1 - 2 = 0 from rfl] at c1
    omega
  rw [he, hloc, zpow_sub_one₀ hN]
  field_simp

/-- **The 1-5 move from its local identity**: the move removes the vertex `σ` and the five edges at it, so `N⁴` times
the local sum after the move must be the one before. -/
theorem craneYetter_move15_of_local {r : ℕ} (hr : 2 ≤ r) (h : IsMove K σ τ) (hσ : #σ = 1) {o o' : Finset V → ℤ}
    (ho : ∀ s ∈ K.simps, ¬ σ ⊆ s → o' s = o s)
    (hloc : ∀ c : Finset V → ℕ, (cyN r : ℂ) ^ 4 * cyLocal r (move K h) τ σ o' c = cyLocal r K σ τ o c) :
    craneYetter r (move K h) o' = craneYetter r K o := by
  have hτ : #τ = 5 := by have := h.card; omega
  have c0 := card_faces_move h 0
  have c1 := card_faces_move h 1
  rw [card_faces_filter_subset h (by omega) (by omega), hσ, hτ,
    faces_filter_subset_eq_empty (K := move K h) (σ := τ) (by omega), card_empty] at c0
  rw [card_faces_filter_subset h (by omega) (by omega), hσ, hτ,
    faces_filter_subset_eq_empty (K := move K h) (σ := τ) (by omega), card_empty] at c1
  have hN : (cyN r : ℂ) ≠ 0 := by exact_mod_cast (cyN_pos hr).ne'
  refine craneYetter_move_of_local r h ho fun c => ?_
  have he : (((move K h).faces 0).card : ℤ) - ((move K h).faces 1).card =
      (((K.faces 0).card : ℤ) - (K.faces 1).card) + 4 := by
    norm_num at c0 c1
    omega
  rw [he, zpow_add₀ hN, ← hloc, zpow_ofNat]
  ring

/-- **Every Pachner move from its local identity**: the five moves (3-3, 2-4, 4-2, 1-5, 5-1, by `#σ`) of the
Crane–Yetter state sum, given the local identities of the star for every outer colouring; 4-2 and 5-1 are 2-4 and 1-5 for
the inverse move (`IsMove.symm`, `move_move`). -/
theorem craneYetter_move_of_locals {r : ℕ} (hr : 2 ≤ r) (h : IsMove K σ τ) {o o' : Finset V → ℤ}
    (ho : ∀ s ∈ K.simps, ¬ σ ⊆ s → o' s = o s)
    (h33 : #σ = 3 → ∀ c, cyLocal r (move K h) τ σ o' c = cyLocal r K σ τ o c)
    (h24 : #σ = 4 → ∀ c, cyLocal r (move K h) τ σ o' c = (cyN r : ℂ) * cyLocal r K σ τ o c)
    (h42 : #σ = 2 → ∀ c, cyLocal r K σ τ o c = (cyN r : ℂ) * cyLocal r (move K h) τ σ o' c)
    (h15 : #σ = 1 → ∀ c, (cyN r : ℂ) ^ 4 * cyLocal r (move K h) τ σ o' c = cyLocal r K σ τ o c)
    (h51 : #σ = 5 → ∀ c, (cyN r : ℂ) ^ 4 * cyLocal r K σ τ o c = cyLocal r (move K h) τ σ o' c) :
    craneYetter r (move K h) o' = craneYetter r K o := by
  have hσ1 : 1 ≤ #σ := card_pos.mpr h.nonempty_left
  have hτ1 : 1 ≤ #τ := card_pos.mpr h.nonempty_right
  have hc := h.card
  -- the orientations agree away from the star after the move as well
  have ho' : ∀ s ∈ (move K h).simps, ¬ τ ⊆ s → o s = o' s := by
    intro s hs hτ
    have hm : s ∈ (move K h).simps.filter (¬ τ ⊆ ·) := mem_filter.mpr ⟨hs, hτ⟩
    rw [h.filter_move] at hm
    exact (ho s (mem_filter.mp hm).1 (mem_filter.mp hm).2).symm
  have hK : move (move K h) h.symm = K := move_move h
  rcases (show #σ = 1 ∨ #σ = 2 ∨ #σ = 3 ∨ #σ = 4 ∨ #σ = 5 by omega) with h1 | h2 | h3 | h4 | h5
  · exact craneYetter_move15_of_local hr h h1 ho (h15 h1)
  · have e := craneYetter_move24_of_local hr h.symm (by omega) ho' (o' := o) fun c => by
      rw [hK]; exact h42 h2 c
    rw [hK] at e
    exact e.symm
  · exact craneYetter_move33_of_local r h h3 ho (h33 h3)
  · exact craneYetter_move24_of_local hr h h4 ho (h24 h4)
  · have e := craneYetter_move15_of_local hr h.symm (by omega) ho' (o' := o) fun c => by
      rw [hK]; exact h51 h5 c
    rw [hK] at e
    exact e.symm

end Lightlike.TV
