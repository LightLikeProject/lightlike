import Lightlike.TuraevViro.Star24AfterGlue
import Lightlike.TuraevViro.Star24BeforeUnfold

/-!
# The before side of the 2-4 move at `0123` off the admissible outer triads

The after side of the 2-4 move with core `0123` is the star of the edge `45`; it is written as a glued band word
assuming `star45OutAdm r c`, the admissibility of the four triads at the slots `0` and `1` of each 4-simplex of the
star of `45` (`star24Sum_after_eq_glueBand`, Star24AfterGlue.lean). These are the triads of the eight outer
tetrahedra `1234, 1235, 0234, 0235, 0134, 0135, 0124, 0125`.

The two triads of a tetrahedron `a < b < c < d` in the vertex of a 4-simplex pair its faces omitting `a` and `c`, and
those omitting `b` and `d` (Crane–Kauffman–Yetter, Def. 3.1), in every slot of `Net15jQAdm` and in the reversed frame
of `revJ`, `revI`: they depend on the tetrahedron alone. Each outer tetrahedron is also a tetrahedron of one of the two
4-simplices `01234`, `01235` of the star of `0123`. So the admissibility of the ten triads of both before vertices gives
`star45OutAdm` (`star45OutAdm_of_net15jQAdm`), and where `star45OutAdm` fails every term of the before sum has a
vanishing vertex: `star33Sum r {0, 1, 2, 3} 1 c = 0` (`star24Sum_before_eq_zero_of_not_outAdm`). No level bound on
the colouring is needed: the vertex vanishes off the admissible colourings for all colours
(`cyVertexLoc_eq_zero_of_not_qAdm`), in particular for the summed colour of `0123`, which ranges over `0, …, r - 2`.
-/

open Finset

namespace Lightlike.TV

variable {r : ℕ}

/-- The triangle colours of the 4-simplex `univ.erase p` of `Fin 6`, in its local labels, are `locCol` along
`p.succAbove`. -/
lemma vertJ_univ_erase (col : Finset (Fin 6) → ℕ) {s : Finset (Fin 6)} (p : Fin 6) (hs : s = univ.erase p)
    (h : #s = 5) : vertJ col s h = locCol p.succAbove col := by
  subst hs
  funext F
  unfold vertJ
  rw [emb_erase, locCol, map_eq_image]
  rfl

/-- The tetrahedron colours of the 4-simplex `univ.erase p` of `Fin 6`, in its local labels, are `locTet` along
`p.succAbove`. -/
lemma vertI_univ_erase (col : Finset (Fin 6) → ℕ) {s : Finset (Fin 6)} (p : Fin 6) (hs : s = univ.erase p)
    (h : #s = 5) : vertI col s h = locTet p.succAbove col := by
  subst hs
  funext m
  unfold vertI
  rw [orderEmbOfFin_erase_univ, locTet, image_erase_succAbove]

/-- `star45OutAdm` does not read the colour of the tetrahedron `0123`: every face it reads lies in a 4-simplex of the
star of `45`, and none of these contains `0123`. -/
lemma star45OutAdm_congr {col col' : Finset (Fin 6) → ℕ} (h : ∀ F, F ≠ {0, 1, 2, 3} → col F = col' F) :
    star45OutAdm r col ↔ star45OutAdm r col' := by
  have key : ∀ s ∈ star45, ∀ hs : #s = 5, vertJ col s hs = vertJ col' s hs ∧ vertI col s hs = vertI col' s hs := by
    intro s hs h5
    have hsub : ∀ F ⊆ s, F ≠ {0, 1, 2, 3} := by
      intro F hF e
      subst e
      revert hF
      simp only [star45, mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> decide
    refine ⟨funext fun F => h _ (hsub _ ?_), funext fun m => h _ (hsub _ (erase_subset _ _))⟩
    intro x hx
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact orderEmbOfFin_mem s h5 y
  unfold star45OutAdm
  constructor
  · intro H s hs
    obtain ⟨hJ, hI⟩ := key s hs (star45_card s hs)
    rw [← hJ, ← hI]
    exact H s hs
  · intro H s hs
    obtain ⟨hJ, hI⟩ := key s hs (star45_card s hs)
    rw [hJ, hI]
    exact H s hs

/-- **The outer triads from the before vertices**: if the ten triads of both vertices `01235` and `01234` of the star of
`0123` are admissible, so are the four outer triads of every 4-simplex of the star of `45`. Each outer triad is a triad
of the same tetrahedron with the same two faces in one of the before vertices. -/
theorem star45OutAdm_of_net15jQAdm (col : Finset (Fin 6) → ℕ)
    (h5 : Net15jQAdm r (locCol v01235 col) (locTet v01235 col))
    (h4 : Net15jQAdm r (locCol v01234 col) (locTet v01234 col)) : star45OutAdm r col := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h5
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h4
  simp only [locCol, locTet] at a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8
  intro s hs
  have hs' : s = univ.erase 0 ∨ s = univ.erase 1 ∨ s = univ.erase 2 ∨ s = univ.erase 3 := by
    simp only [star45, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> decide
  rcases hs' with e | e | e | e <;>
    rw [vertJ_univ_erase col _ e, vertI_univ_erase col _ e] <;> simp only [revJ, revI, locCol, locTet]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · convert qAdm_swap12 b5 using 2 <;> decide
    · convert qAdm_swap12 b2 using 2 <;> decide
    · convert a5 using 2 <;> decide
    · convert a2 using 2 <;> decide
  · refine ⟨?_, ?_, ?_, ?_⟩
    · convert b6 using 2 <;> decide
    · convert b3 using 2 <;> decide
    · convert qAdm_swap12 a6 using 2 <;> decide
    · convert qAdm_swap12 a3 using 2 <;> decide
  · refine ⟨?_, ?_, ?_, ?_⟩
    · convert qAdm_swap12 b8 using 2 <;> decide
    · convert qAdm_swap12 b7 using 2 <;> decide
    · convert a8 using 2 <;> decide
    · convert a7 using 2 <;> decide
  · refine ⟨?_, ?_, ?_, ?_⟩
    · convert b4 using 2 <;> decide
    · convert b1 using 2 <;> decide
    · convert qAdm_swap12 a4 using 2 <;> decide
    · convert qAdm_swap12 a1 using 2 <;> decide

/-- **The before side of the 2-4 move at `0123` vanishes off the admissible outer triads**: if `star45OutAdm r c`
fails, then in every term of the before sum one of the vertices `01235`, `01234` has an inadmissible triad, so the
local sum of the star of `0123` is `0`. No level bound on `c` is needed. -/
theorem star24Sum_before_eq_zero_of_not_outAdm (c : Finset (Fin 6) → ℕ) (hout : ¬ star45OutAdm r c) :
    star33Sum r {0, 1, 2, 3} 1 c = 0 := by
  rw [star24Sum_before_unfold]
  refine sum_eq_zero fun x _ => ?_
  have hc' : ¬ star45OutAdm r (Function.update c {0, 1, 2, 3} x) := fun H =>
    hout ((star45OutAdm_congr fun F hF => Function.update_of_ne hF x c).1 H)
  by_cases h5 : Net15jQAdm r (locCol v01235 (Function.update c {0, 1, 2, 3} x))
      (locTet v01235 (Function.update c {0, 1, 2, 3} x))
  · by_cases h4 : Net15jQAdm r (locCol v01234 (Function.update c {0, 1, 2, 3} x))
        (locTet v01234 (Function.update c {0, 1, 2, 3} x))
    · exact absurd (star45OutAdm_of_net15jQAdm _ h5 h4) hc'
    · rw [cyVertexLoc_eq_zero_of_not_qAdm h4, map_zero, mul_zero, mul_zero]
  · rw [cyVertexLoc_eq_zero_of_not_qAdm h5, zero_mul, mul_zero]

end Lightlike.TV
