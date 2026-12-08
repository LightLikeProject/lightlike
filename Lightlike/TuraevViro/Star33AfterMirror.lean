import Lightlike.TuraevViro.Star33BeforeJoinFinal
import Lightlike.TuraevViro.CraneYetterVertexReversal

/-!
# The 3-3 star around `345` is the mirror image of the 3-3 star around `012`

The reversal `v ↦ 5 - v` of the six vertices (`Fin.rev`) maps the core `345` of the star after the 3-3 move to the core
`012` of the star before it, the tetrahedra `0345`, `1345`, `2345` to `0125`, `0124`, `0123`, the 4-simplices `12345`,
`02345`, `01345` to `01234`, `01235`, `01245`, and it reverses the order of the local vertices of each 4-simplex. A
colouring `c` of the faces is mapped to the colouring `star33Mirror c = c ∘ rev` of the mirror faces.

The weight of a tetrahedron is the same on the mirror colouring (`cyTetWeight_mirror`: the order of its four vertices is
reversed and the two pairs `{v₀, v₂}`, `{v₁, v₃}` of faces are kept), and the vertex of a 4-simplex is the same on the
mirror colouring (`cyVertex_mirror`: the local colouring is the reversed colouring, and the vertex is invariant under
the reversal, `cyVertexLoc_rev`). So the gated glued host `01345` after the move is the gated glued host `01245` before
the move at the mirror colouring (`star33GAfter_eq_star33GBefore_mirror`), and the sum around `345` is the sum around
`012` at the mirror colouring (`star33Sum_345_eq_mirror`); the joined word after the move is defined as the joined word
before it at the mirror colouring (`star33JoinAfter`).

## Main results

* `star33Mirror`: the mirror colouring `c ∘ rev`.
* `cyTetWeight_mirror`, `cyVertex_mirror`: the weight of a tetrahedron and the vertex of a 4-simplex at the mirror colouring.
* `star33GAfter_eq_star33GBefore_mirror`: the glued host after the move is the glued host before it at the mirror
  colouring.
* `star33JoinAfter`: the joined word after the move.
* `star33After_join`: the sum around `345` over the colours of `2345` and `345` is the joined word after the move.
* `star33Sum_345_eq_mirror`: `star33Sum r {3, 4, 5} 1 c = star33Sum r {0, 1, 2} (-1) (star33Mirror c)`.
-/

open Finset

namespace Lightlike.TV

/-- **The mirror colouring**: the colour of a face of the mirror image is the colour of the face with its vertices
`v` replaced by `5 - v`. -/
def star33Mirror (c : Finset (Fin 6) → ℕ) : Finset (Fin 6) → ℕ := fun F => c (F.image Fin.rev)

/-- The mirror of the mirror of a face is the face. -/
lemma image_rev_image_rev (F : Finset (Fin 6)) : (F.image Fin.rev).image Fin.rev = F := by
  have e : (Fin.rev ∘ Fin.rev : Fin 6 → Fin 6) = id := funext Fin.rev_rev
  rw [Finset.image_image, e, Finset.image_id]

/-- The mirror colouring of the mirror colouring is the colouring. -/
lemma star33Mirror_mirror (c : Finset (Fin 6) → ℕ) : star33Mirror (star33Mirror c) = c := by
  funext F
  simp only [star33Mirror, image_rev_image_rev]

/-- A colouring within the level has its mirror within the level. -/
lemma star33Mirror_le {r : ℕ} {c : Finset (Fin 6) → ℕ} (hc : ∀ F, c F ≤ r - 2) :
    ∀ F, star33Mirror c F ≤ r - 2 := fun _ => hc _

/-- The mirror of a colouring with the colour of a face changed is the mirror colouring with the colour of the mirror
face changed. -/
lemma star33Mirror_update (c : Finset (Fin 6) → ℕ) (s : Finset (Fin 6)) (a : ℕ) :
    star33Mirror (Function.update c s a) = Function.update (star33Mirror c) (s.image Fin.rev) a := by
  funext F
  have key : F.image Fin.rev = s ↔ F = s.image Fin.rev :=
    ⟨fun e => by rw [← e, image_rev_image_rev], fun e => by rw [e, image_rev_image_rev]⟩
  simp only [star33Mirror, Function.update_apply, key]

/-- The mirror of the colouring with `0345` coloured `z` and `1345` coloured `y` is the mirror colouring with `0125`
coloured `z` and `0124` coloured `y`. -/
lemma star33Mirror_colT (c : Finset (Fin 6) → ℕ) (z y : ℕ) :
    star33Mirror (star33ColT c z y) = star33ColB (star33Mirror c) z y := by
  unfold star33ColT star33ColB
  rw [star33Mirror_update, star33Mirror_update]
  have e1 : ({0, 3, 4, 5} : Finset (Fin 6)).image Fin.rev = {0, 1, 2, 5} := by decide
  have e2 : ({1, 3, 4, 5} : Finset (Fin 6)).image Fin.rev = {0, 1, 2, 4} := by decide
  rw [e1, e2]

/-- The mirror of the colouring with `2345` coloured `x` and `345` coloured `w` is the mirror colouring with `0123`
coloured `x` and `012` coloured `w`. -/
lemma star33Mirror_col1 (c : Finset (Fin 6) → ℕ) (x w : ℕ) :
    star33Mirror (star33Col1 c x w) = star33ColB1 (star33Mirror c) x w := by
  unfold star33Col1 star33ColB1
  rw [star33Mirror_update, star33Mirror_update]
  have e1 : ({2, 3, 4, 5} : Finset (Fin 6)).image Fin.rev = {0, 1, 2, 3} := by decide
  have e2 : ({3, 4, 5} : Finset (Fin 6)).image Fin.rev = {0, 1, 2} := by decide
  rw [e1, e2]

/-- The mirror of a face with a vertex removed is the mirror face with the mirror vertex removed. -/
lemma image_rev_erase (t : Finset (Fin 6)) (a : Fin 6) :
    (t.erase a).image Fin.rev = (t.image Fin.rev).erase (Fin.rev a) :=
  Finset.image_erase Fin.rev_injective t a

/-- The vertices of the mirror of a tetrahedron, in increasing order, are the mirrors of its vertices in decreasing
order. -/
lemma orderEmbOfFin_image_rev (t : Finset (Fin 6)) (h : #t = 4) (h' : #(t.image Fin.rev) = 4) (k : Fin 4) :
    (t.image Fin.rev).orderEmbOfFin h' k = Fin.rev (t.orderEmbOfFin h (Fin.rev k)) := by
  have hu := Finset.orderEmbOfFin_unique h' (f := fun k => Fin.rev (t.orderEmbOfFin h (Fin.rev k)))
    (fun x => Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem t h _))
    (fun a b hab => by
      have h1 : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.mpr hab
      exact Fin.rev_lt_rev.mpr ((t.orderEmbOfFin h).strictMono h1))
  exact (congrFun hu k).symm

/-- The two pairs of faces of the weight of a tetrahedron are exchanged and swapped within the pairs by the reversal
of the four vertices. -/
lemma tetWeight_pairs (r : ℕ) (d a0 a1 a2 a3 : ℕ) :
    tlDelta r d / (tlTheta r d a3 a1 * tlTheta r d a2 a0) = tlDelta r d / (tlTheta r d a0 a2 * tlTheta r d a1 a3) := by
  rw [mul_comm, tlTheta_swap23 r d a0 a2, tlTheta_swap23 r d a1 a3]

/-- **The weight of a tetrahedron at the mirror colouring** is the weight of the mirror tetrahedron at the colouring:
the order of the four vertices is reversed, which exchanges the two faces of each of the two pairs of faces of the
weight. -/
lemma cyTetWeight_mirror (r : ℕ) (c : Finset (Fin 6) → ℕ) (t : Finset (Fin 6)) :
    cyTetWeight r (star33Mirror c) (t.image Fin.rev) = cyTetWeight r c t := by
  by_cases h : #t = 4
  · have h' : #(t.image Fin.rev) = 4 := by rw [Finset.card_image_of_injective _ Fin.rev_injective, h]
    simp only [cyTetWeight, h, h', ↓reduceDIte]
    simp only [star33Mirror, orderEmbOfFin_image_rev t h h', image_rev_image_rev, image_rev_erase, Fin.rev_rev]
    exact tetWeight_pairs r _ _ _ _ _
  · have h' : ¬ #(t.image Fin.rev) = 4 := by rwa [Finset.card_image_of_injective _ Fin.rev_injective]
    simp only [cyTetWeight, h, h', ↓reduceDIte]

/-- **The mirror of a 4-simplex**: the vertices `v 0 < … < v 4` become `5 - v 4 < … < 5 - v 0`. -/
def star33MirrorSimp (v : Fin 5 → Fin 6) : Fin 5 → Fin 6 := fun k => Fin.rev (v (Fin.rev k))

/-- The reversal after the mirror vertex map is the vertex map after the reversal. -/
lemma rev_comp_mirrorSimp (v : Fin 5 → Fin 6) : (Fin.rev ∘ star33MirrorSimp v) = v ∘ Fin.rev := by
  funext k
  simp [star33MirrorSimp]

/-- The local face colours of the mirror 4-simplex at the mirror colouring are the reversed local face colours. -/
lemma locCol_mirror (v : Fin 5 → Fin 6) (c : Finset (Fin 6) → ℕ) :
    locCol (star33MirrorSimp v) (star33Mirror c) = revJ (locCol v c) := by
  funext F
  simp only [locCol, star33Mirror, revJ, Finset.image_image, Finset.map_eq_image, rev_comp_mirrorSimp]
  rfl

/-- The local tetrahedron colours of the mirror 4-simplex at the mirror colouring are the reversed local tetrahedron
colours. -/
lemma locTet_mirror (v : Fin 5 → Fin 6) (c : Finset (Fin 6) → ℕ) :
    locTet (star33MirrorSimp v) (star33Mirror c) = revI (locTet v c) := by
  funext m
  have e : (Finset.univ.erase m).image Fin.rev = Finset.univ.erase (Fin.rev m) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact fun h => ha (Fin.rev_injective h)
    · intro hi
      exact ⟨Fin.rev i, fun h => hi (by rw [← h, Fin.rev_rev]), Fin.rev_rev i⟩
  simp only [locTet, star33Mirror, revI, Finset.image_image, rev_comp_mirrorSimp]
  rw [← Finset.image_image, e]

/-- **The vertex of a 4-simplex at the mirror colouring** is the vertex of the mirror 4-simplex at the colouring: the
reversal of the local vertices does not change the closed form of the vertex (`cyVertexLoc_rev`). -/
lemma cyVertex_mirror {r : ℕ} (hr : 2 ≤ r) (v : Fin 5 → Fin 6) (c : Finset (Fin 6) → ℕ) :
    cyVertexLoc r (locCol (star33MirrorSimp v) (star33Mirror c)) (locTet (star33MirrorSimp v) (star33Mirror c)) =
      cyVertexLoc r (locCol v c) (locTet v c) := by
  rw [locCol_mirror, locTet_mirror, cyVertexLoc_rev hr]

/-- The mirror of the colouring `0` is `0`. -/
lemma star33Mirror_zero : star33Mirror (fun _ => 0) = fun _ => 0 := rfl

/-- **The glued host `01345` after the move at the colouring `0` is `1`**. -/
lemma star33GAfter_zero (r : ℕ) : star33GAfter r (fun _ => 0) = 1 := by
  have hadm : star33AfterAdm r (fun _ => 0) := by
    have q : qAdm r 0 0 0 := by unfold qAdm Lightlike.Pentagon.Tri; omega
    exact ⟨⟨q, q, q, q, q, q⟩, ⟨q, q, q, q, q, q, q, q⟩, ⟨q, q, q, q, q, q, q, q⟩, ⟨0, q, q⟩, ⟨0, q, q⟩⟩
  simp only [star33GAfter, hadm, ↓reduceIte, star33AfterWord_zero, Lightlike.TemperleyLieb.closedVal_one]

/-- **The glued host `01245` before the move at the colouring `0` is `1`**. -/
lemma star33GBefore_zero (r : ℕ) : star33GBefore r (fun _ => 0) = 1 := by
  have hadm : star33BeforeAdm r (fun _ => 0) := by
    have q : qAdm r 0 0 0 := by unfold qAdm Lightlike.Pentagon.Tri; omega
    exact ⟨⟨q, q, q, q, q, q⟩, ⟨q, q, q, q, q, q, q, q⟩, ⟨q, q, q, q, q, q, q, q⟩, ⟨0, q, q⟩, ⟨0, q, q⟩⟩
  simp only [star33GBefore, hadm, ↓reduceIte, star33BeforeWord_zero, Lightlike.TemperleyLieb.closedVal_one]

/-- **The gated glued host `01345` after the move is the gated glued host `01245` before the move at the mirror
colouring**, for every colouring within the level: the sums over the colours of `0345` and `1345` of their weights and
the three vertices (`star33After_core`, `star33Before_core`) agree term by term. -/
theorem star33GAfter_eq_star33GBefore_mirror {r : ℕ} (hr : 2 ≤ r) (c₁ : Finset (Fin 6) → ℕ)
    (hc₁ : ∀ F, c₁ F ≤ r - 2) : star33GAfter r c₁ = star33GBefore r (star33Mirror c₁) := by
  by_cases hr3 : 3 ≤ r
  · rw [← star33After_core hr3 c₁ hc₁, ← star33Before_core hr3 _ (star33Mirror_le hc₁)]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← star33Mirror_colT]
    have e1 : ({0, 3, 4, 5} : Finset (Fin 6)).image Fin.rev = {0, 1, 2, 5} := by decide
    have e2 : ({1, 3, 4, 5} : Finset (Fin 6)).image Fin.rev = {0, 1, 2, 4} := by decide
    have w1 := cyTetWeight_mirror r (star33ColT c₁ z y) {0, 3, 4, 5}
    have w2 := cyTetWeight_mirror r (star33ColT c₁ z y) {1, 3, 4, 5}
    rw [e1] at w1
    rw [e2] at w2
    have m1 := cyVertex_mirror hr v01345 (star33ColT c₁ z y)
    have m2 := cyVertex_mirror hr v02345 (star33ColT c₁ z y)
    have m3 := cyVertex_mirror hr v12345 (star33ColT c₁ z y)
    have f1 : star33MirrorSimp v01345 = v01245 := by funext k; fin_cases k <;> rfl
    have f2 : star33MirrorSimp v02345 = v01235 := by funext k; fin_cases k <;> rfl
    have f3 : star33MirrorSimp v12345 = v01234 := by funext k; fin_cases k <;> rfl
    rw [f1] at m1
    rw [f2] at m2
    rw [f3] at m3
    rw [w1, w2, m1, m2, m3]
    ring
  · have hr2 : r = 2 := by omega
    have h0 : c₁ = fun _ => 0 := funext fun F => by have := hc₁ F; omega
    rw [h0, star33Mirror_zero, star33GAfter_zero, star33GBefore_zero]

/-- **The joined word after the 3-3 move**, gated: the joined word before the move (`star33JoinBefore`: the glued host
`01245` with the two dumbbells of `0123` and the band of `012` removed and their legs joined) at the mirror colouring.
By the mirror (`v ↦ 5 - v`) it is the glued host `01345` with the two dumbbells of `2345` and the band of `345` removed
and their legs joined, gated by the mirror of the gate of `star33JoinBefore`. -/
noncomputable def star33JoinAfter (r : ℕ) (c : Finset (Fin 6) → ℕ) : ℂ := star33JoinBefore r (star33Mirror c)

/-- **The sum around `345` after the move is the joined word after the move**, for every colouring within the level:
the sum over the colours of `2345` and `345` of the loop value of `345`, the weight of `2345` and the gated glued host
`01345` is the sum over the colours of `0123` and `012` before the move at the mirror colouring
(`star33GAfter_eq_star33GBefore_mirror`, `cyTetWeight_mirror`), which is the joined word before the move there
(`star33Before_join`). -/
theorem star33After_join (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2) :
    ∑ x ∈ range (r - 1), ∑ w ∈ range (r - 1),
        (tlDelta r w : ℂ) * (cyTetWeight r (star33Col1 c x w) {2, 3, 4, 5} : ℂ) * star33GAfter r (star33Col1 c x w) =
      star33JoinAfter r c := by
  rw [star33JoinAfter, ← star33Before_join r (star33Mirror c) (star33Mirror_le hc)]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun w hw => ?_
  have hx' : x ≤ r - 2 := by simp only [mem_range] at hx; omega
  have hw' : w ≤ r - 2 := by simp only [mem_range] at hw; omega
  have hr : 2 ≤ r := by simp only [mem_range] at hx; omega
  have e : ({2, 3, 4, 5} : Finset (Fin 6)).image Fin.rev = {0, 1, 2, 3} := by decide
  have wt := cyTetWeight_mirror r (star33Col1 c x w) {2, 3, 4, 5}
  rw [e] at wt
  rw [← star33Mirror_col1, wt, ← star33GAfter_eq_star33GBefore_mirror hr _ (star33Col1_le hc hx' hw')]

/-- **The local sum around `345` after the move is the local sum around `012` before it at the mirror colouring**, for
every colouring within the level: `star33Sum r {3, 4, 5} 1 c = star33Sum r {0, 1, 2} (-1) (star33Mirror c)`. -/
theorem star33Sum_345_eq_mirror (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2) :
    star33Sum r {3, 4, 5} 1 c = star33Sum r {0, 1, 2} (-1) (star33Mirror c) := by
  rw [star33Sum_after r c hc, star33After_join r c hc, star33JoinAfter,
    star33Sum_before r _ (star33Mirror_le hc), star33Before_join r _ (star33Mirror_le hc)]

end Lightlike.TV
