import Lightlike.TuraevViro.CraneYetter

/-!
# The Crane–Yetter vertex vanishes off the admissible colourings

The closed form `cyVertexLoc r J I` of the vertex is a sum over a middle channel of products of five tetrahedral nets
`Tet[a_t a_{t+1} x; b_{t+1} b_t c_t]`. Each of the ten triads of the 4-simplex (the three faces and the tetrahedron at
each of its ten vertex pairs) is a triad of one of these nets that does not involve the channel, and a tetrahedral net
vanishes unless its four triads are admissible (`tlTet`). So the vertex is `0` as soon as one of the ten triads is not
admissible within the level (`cyVertexLoc_eq_zero_of_not_qAdm`).
-/

open Finset

namespace Lightlike.TV

/-- **The ten triads of a coloured 4-simplex are admissible within the level**: at each tetrahedron `m̂`, its colour
`I m` with the colours of its two pairs of faces in the 15j network. -/
def Net15jQAdm (r : ℕ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Prop :=
  qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3) ∧ qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0) ∧
  qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1) ∧ qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3) ∧
  qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0) ∧ qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1) ∧
  qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2) ∧ qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2) ∧
  qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4) ∧ qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4)

lemma tlTet_eq_zero_of_ABF {r A B E C D F : ℕ} (h : ¬ qAdm r A B F) : tlTet r A B E C D F = 0 := by
  unfold tlTet; exact ite_eq_right_iff.mpr fun h' => absurd h'.2.2.1 h

lemma tlTet_eq_zero_of_CDF {r A B E C D F : ℕ} (h : ¬ qAdm r C D F) : tlTet r A B E C D F = 0 := by
  unfold tlTet; exact ite_eq_right_iff.mpr fun h' => absurd h'.2.2.2 h

lemma qAdm_perm {r a b c : ℕ} : qAdm r a b c ↔ qAdm r b c a := by unfold qAdm Lightlike.Pentagon.Tri; omega

lemma qAdm_perm' {r a b c : ℕ} : qAdm r a b c ↔ qAdm r c b a := by unfold qAdm Lightlike.Pentagon.Tri; omega

lemma qAdm_swap {r a b c : ℕ} : qAdm r a b c ↔ qAdm r b a c := by unfold qAdm Lightlike.Pentagon.Tri; omega

/-- **The Crane–Yetter vertex vanishes off the admissible colourings**: if one of the ten triads of the coloured
4-simplex is not admissible within the level, the closed form of the vertex is `0`. -/
theorem cyVertexLoc_eq_zero_of_not_qAdm {r : ℕ} {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ}
    (h : ¬ Net15jQAdm r J I) : cyVertexLoc r J I = 0 := by
  unfold cyVertexLoc
  extract_lets j a b c pr P s
  rw [sum_eq_zero, mul_zero]
  intro x _
  split_ifs with hx
  swap
  · rfl
  suffices ∃ t : Fin 5, tlTet r (a t.castSucc) (a t.succ) x (b t.succ) (b t.castSucc) (c t) = 0 by
    obtain ⟨t, ht⟩ := this
    rw [prod_eq_zero (mem_univ t) (by rw [ht]; simp), mul_zero]
  by_contra hall
  simp only [not_exists] at hall
  apply h
  have H : ∀ t : Fin 5, qAdm r (a t.castSucc) (a t.succ) (c t) ∧ qAdm r (b t.succ) (b t.castSucc) (c t) := by
    intro t
    by_contra hn
    rw [not_and_or] at hn
    rcases hn with hn | hn
    · exact hall t (tlTet_eq_zero_of_ABF hn)
    · exact hall t (tlTet_eq_zero_of_CDF hn)
  obtain ⟨h0a, h0b⟩ : qAdm r (J {2, 3, 4}) (I 0) (J {1, 2, 4}) ∧ qAdm r (J {0, 1, 4}) (I 3) (J {1, 2, 4}) := H 0
  obtain ⟨h1a, h1b⟩ : qAdm r (I 0) (J {1, 2, 3}) (J {1, 3, 4}) ∧ qAdm r (I 2) (J {0, 1, 4}) (J {1, 3, 4}) := H 1
  obtain ⟨h2a, h2b⟩ : qAdm r (J {1, 2, 3}) (I 4) (J {0, 1, 3}) ∧ qAdm r (J {0, 3, 4}) (I 2) (J {0, 1, 3}) := H 2
  obtain ⟨h3a, h3b⟩ : qAdm r (I 4) (J {0, 1, 2}) (J {0, 2, 3}) ∧ qAdm r (I 1) (J {0, 3, 4}) (J {0, 2, 3}) := H 3
  obtain ⟨h4a, h4b⟩ : qAdm r (J {0, 1, 2}) (I 3) (J {0, 2, 4}) ∧ qAdm r (J {2, 3, 4}) (I 1) (J {0, 2, 4}) := H 4
  clear H hall hx
  unfold qAdm Lightlike.Pentagon.Tri at h0a h0b h1a h1b h2a h2b h3a h3b h4a h4b
  unfold Net15jQAdm qAdm Lightlike.Pentagon.Tri
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end Lightlike.TV
