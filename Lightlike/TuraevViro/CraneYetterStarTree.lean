import Lightlike.TuraevViro.CraneYetterGlueFlat
import Lightlike.TuraevViro.CraneYetterNodeVertex

/-!
# The slots of the node of a 4-simplex, in the labels of the complex

The node of a 4-simplex `s` of a coloured complex carries the reversed local colouring of `s`
(`NodeKind.closedVal_word_colDumb_cyVertexAt`). Its slot `m̂` is the tetrahedron `t = s ∖ {v (rev m)}` of `s`, and its
leg pairs are faces of `t` named by the order of the vertices of `t` alone (`tetFace_eq`): the lower legs are the faces
opposite the second and the fourth vertex of `t`, the upper legs those opposite the first and the third, in this order
for `m` even and both swapped for `m` odd (`slotLow_vert`, `slotUp_vert`). So two 4-simplices through `t` have the same
leg pairs at `t`, crossed exactly when their slot indices differ in parity.
-/

open Finset

namespace Lightlike.TV

variable {V : Type*} [LinearOrder V]

section starLegs

variable (col : Finset V → ℕ) (s : Finset V) (h : #s = 5)

/-- **The sorted vertices of a tetrahedron of a 4-simplex**: those of the 4-simplex, the removed one skipped. -/
lemma orderEmbOfFin_erase (k : Fin 5) (ht : #(s.erase (s.orderEmbOfFin h k)) = 4) :
    ⇑((s.erase (s.orderEmbOfFin h k)).orderEmbOfFin ht) = fun j => s.orderEmbOfFin h (k.succAbove j) := by
  symm
  refine Finset.orderEmbOfFin_unique ht (fun j => ?_) ((s.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove k))
  refine Finset.mem_erase.2 ⟨fun he => Fin.succAbove_ne k j ((s.orderEmbOfFin h).injective he), ?_⟩
  exact Finset.orderEmbOfFin_mem s h _

/-- The face opposite the vertex `j` of the tetrahedron of the slot `m̂` of `s`, in the labels of the complex. -/
def tetFace (m : Fin 5) (j : Fin 4) : Finset V :=
  ((Finset.univ.erase (Fin.rev m)).erase ((Fin.rev m).succAbove j)).map (s.orderEmbOfFin h).toEmbedding

/-- The tetrahedron of the slot `m̂` of `s`. -/
def slotTet (m : Fin 5) : Finset V := s.erase (s.orderEmbOfFin h (Fin.rev m))

/-- The tetrahedron of a slot has four vertices. -/
lemma card_slotTet (m : Fin 5) : #(slotTet s h m) = 4 := by
  unfold slotTet
  rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s h _), h]

/-- **The face of a slot is named by the tetrahedron alone**: the face of the tetrahedron opposite its `j`-th vertex in
its own order. -/
theorem tetFace_eq (m : Fin 5) (j : Fin 4) :
    tetFace s h m j = (slotTet s h m).erase ((slotTet s h m).orderEmbOfFin (card_slotTet s h m) j) := by
  have e := orderEmbOfFin_erase s h (Fin.rev m) (card_slotTet s h m)
  unfold slotTet at e ⊢
  rw [show ((s.erase (s.orderEmbOfFin h (Fin.rev m))).orderEmbOfFin _ j) =
    s.orderEmbOfFin h ((Fin.rev m).succAbove j) from congrFun e j]
  unfold tetFace
  set v := s.orderEmbOfFin h with hv
  have hs : s = Finset.univ.map v.toEmbedding := by rw [hv, Finset.map_orderEmbOfFin_univ]
  clear_value v
  conv_rhs => rw [hs]
  rw [← RelEmbedding.coe_toEmbedding, ← Finset.map_erase, ← Finset.map_erase]

/-- A face of the reversed local colouring is the colour of its image under the reversed sorted vertices. -/
lemma revJ_vertJ_apply (F : Finset (Fin 5)) :
    revJ (vertJ col s h) F = col ((F.map Fin.revPerm.toEmbedding).map (s.orderEmbOfFin h).toEmbedding) := rfl

/-- **The lower legs of a slot of the node of a 4-simplex**: the faces of its tetrahedron opposite the second and the
fourth vertex, in this order for `m` even and swapped for `m` odd. -/
theorem slotLow_vert (m : Fin 5) :
    slotLow (revJ (vertJ col s h)) m = if (m : ℕ) % 2 = 1 then (col (tetFace s h m 3), col (tetFace s h m 1))
      else (col (tetFace s h m 1), col (tetFace s h m 3)) := by
  unfold tetFace
  split_ifs with hpar <;> fin_cases m <;> simp at hpar <;>
    exact Prod.ext (congrArg (fun F : Finset (Fin 5) => col (F.map (s.orderEmbOfFin h).toEmbedding)) (by decide))
      (congrArg (fun F : Finset (Fin 5) => col (F.map (s.orderEmbOfFin h).toEmbedding)) (by decide))

/-- **The upper legs of a slot of the node of a 4-simplex**: the faces of its tetrahedron opposite the first and the
third vertex, in this order for `m` even and swapped for `m` odd. -/
theorem slotUp_vert (m : Fin 5) :
    slotUp (revJ (vertJ col s h)) m = if (m : ℕ) % 2 = 1 then (col (tetFace s h m 2), col (tetFace s h m 0))
      else (col (tetFace s h m 0), col (tetFace s h m 2)) := by
  unfold tetFace
  split_ifs with hpar <;> fin_cases m <;> simp at hpar <;>
    exact Prod.ext (congrArg (fun F : Finset (Fin 5) => col (F.map (s.orderEmbOfFin h).toEmbedding)) (by decide))
      (congrArg (fun F : Finset (Fin 5) => col (F.map (s.orderEmbOfFin h).toEmbedding)) (by decide))

/-- The tetrahedron colour of a slot of the node of a 4-simplex is the colour of its tetrahedron. -/
lemma revI_vertI_apply (m : Fin 5) : revI (vertI col s h) m = col (slotTet s h m) := rfl

end starLegs

end Lightlike.TV
