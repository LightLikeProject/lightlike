import Lightlike.TuraevViro.Star33After012Rev
import Lightlike.TuraevViro.GlobalJoin
import Lightlike.TuraevViro.CraneYetterSphere

/-!
# Pieces of the local sum of the 3-3 star around `345`

The local sum `star33Sum` of the 3-3 star is a sum over the colourings of its four colourable faces, the triangle `S`
and the three tetrahedra `S ∪ {w}`; for `S = 345` these are `345`, `0345`, `1345`, `2345`
(`starCol_345`). A sum over the colourings of four faces is the fourfold sum over their colours
(`sum_pi_insert4_gen`, from `sum_pi_insert_gen`, for any additive monoid). The vertex of the 4-simplex `univ.erase p` of the
star is the closed form `cyVertexLoc` on the local colouring along `p.succAbove`, the face and tetrahedron colourings
`locCol`, `locTet` of the star words (`cyVertexAt_erase`), and `p.succAbove` is the vertex map of the 4-simplices
`12345`, `02345`, `01345` for `p = 0, 1, 2` (`succAbove_zero_eq`, `succAbove_one_eq`, `succAbove_two_eq`).
-/

open Finset

namespace Lightlike.TV

section pi

variable {V : Type*} [LinearOrder V]

/-- **Summing over the colourings of four faces**, one after the other, for any additive monoid. -/
lemma sum_pi_insert4_gen {M : Type*} [AddCommMonoid M] {S : Finset (Finset V)} {a b c d : Finset V}
    (ha : a ∉ insert b (insert c (insert d S))) (hb : b ∉ insert c (insert d S))
    (hc : c ∉ insert d S) (hd : d ∉ S) (t : Finset V → Finset ℕ) (F : (Finset V → ℕ) → M) :
    ∑ σ ∈ (insert a (insert b (insert c (insert d S)))).pi t, F (Lightlike.PR.extS _ σ) =
      ∑ σ ∈ S.pi t, ∑ x ∈ t d, ∑ y ∈ t c, ∑ z ∈ t b, ∑ w ∈ t a,
        F (Function.update (Function.update (Function.update (Function.update
          (Lightlike.PR.extS S σ) d x) c y) b z) a w) := by
  rw [sum_pi_insert_gen ha, sum_pi_insert_gen hb (F := fun g => ∑ w ∈ t a, F (Function.update g a w)),
    sum_pi_insert_gen hc (F := fun g => ∑ z ∈ t b, ∑ w ∈ t a, F (Function.update (Function.update g b z) a w)),
    sum_pi_insert_gen hd (F := fun g => ∑ y ∈ t c, ∑ z ∈ t b, ∑ w ∈ t a,
      F (Function.update (Function.update (Function.update g c y) b z) a w))]

end pi

/-- The colourable faces of the 3-3 star around `345`: the triangle and its three tetrahedra. -/
lemma starCol_345 :
    starCol ({3, 4, 5} : Finset (Fin 6)) {3, 4, 5}ᶜ =
      insert {3, 4, 5} (insert {0, 3, 4, 5} (insert {1, 3, 4, 5} (insert {2, 3, 4, 5} ∅))) := by
  decide

lemma compl_345 : ({3, 4, 5} : Finset (Fin 6))ᶜ = {0, 1, 2} := by decide

lemma succAbove_zero_eq : (Fin.succAbove (0 : Fin 6)) = v12345 := by funext a; fin_cases a <;> rfl

lemma succAbove_one_eq : (Fin.succAbove (1 : Fin 6)) = v02345 := by funext a; fin_cases a <;> rfl

lemma succAbove_two_eq : (Fin.succAbove (2 : Fin 6)) = v01345 := by funext a; fin_cases a <;> rfl

lemma image_erase_succAbove : ∀ (p : Fin 6) (m : Fin 5),
    ((univ : Finset (Fin 5)).erase m).image p.succAbove = (univ.erase p).erase (p.succAbove m) := by
  decide +kernel

/-- **The vertex of the 4-simplex `univ.erase p`** is the closed form on the local colourings along `p.succAbove`,
conjugated unless the orientation is `1`. -/
theorem cyVertexAt_erase (r : ℕ) (col : Finset (Fin 6) → ℕ) (p : Fin 6) (o : ℤ) :
    cyVertexAt r col (univ.erase p) o =
      if o = 1 then cyVertexLoc r (locCol p.succAbove col) (locTet p.succAbove col)
      else (starRingEnd ℂ) (cyVertexLoc r (locCol p.succAbove col) (locTet p.succAbove col)) := by
  have hJ : (fun F : Finset (Fin 5) => col (F.map ((univ.erase p).orderEmbOfFin (card_erase_univ p)).toEmbedding)) =
      locCol p.succAbove col := by
    funext F
    rw [emb_erase, locCol, map_eq_image]
    rfl
  have hI : (fun m : Fin 5 => col ((univ.erase p).erase ((univ.erase p).orderEmbOfFin (card_erase_univ p) m))) =
      locTet p.succAbove col := by
    funext m
    rw [orderEmbOfFin_erase_univ, locTet, image_erase_succAbove]
  unfold cyVertexAt
  rw [dif_pos (card_erase_univ p)]
  simp only [hJ, hI]

end Lightlike.TV
