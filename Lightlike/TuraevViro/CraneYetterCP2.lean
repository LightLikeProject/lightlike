import Lightlike.FourD.Orientation

/-!
# The 9-vertex triangulation of `CP²`

`cp2_9` is the 9-vertex triangulation of the complex projective plane of Kühnel and Banchoff (Math. Intelligencer 5
(1983) 11), with the 36 4-simplices listed in arXiv:2205.00595, §4 (twelve 4-simplices and their orbits under
`(147)(258)(369)`; the vertices `1, …, 9` there are `0, …, 8` here). It has 84 triangles, 90 tetrahedra
(`tris_cp2`, `tets_cp2`), 9 vertices and 36 edges, Euler characteristic `3` (`euler4_cp2`). `oCP2` is an orientation
(`isOrientation_oCP2`), every tetrahedron lies in two 4-simplices (`star_cp2`), and through every edge pass 7 triangles and
15 tetrahedra (`edge_cp2`), so the edge moves keep the weight at `r = 3` (`craneYetterWeight_three_gaugeCol`).

`oCP2` is the orientation of signature `+1`: the intersection form on `H²(CP²₉; ℚ) = ℚ` of a 2-cocycle `z` with this
orientation, `⟨z ∪ z, [CP²₉]⟩`, is positive (Alexander–Whitney cup product on the sorted vertices; computed outside Lean,
`docs/notes/qu2-t1/cp2_signature.py`).
-/

open Finset Lightlike.FourD

namespace Lightlike.TV

/-- The 36 4-simplices. -/
def cp2Simps : Finset (Finset (Fin 9)) :=
  ([{0, 1, 2, 6, 7}, {0, 1, 2, 6, 8}, {0, 1, 2, 7, 8}, {0, 1, 3, 4, 5}, {0, 1, 3, 4, 8}, {0, 1, 3, 5, 6}, {0, 1, 3, 6, 8}, {0, 1, 4, 5, 7}, {0, 1, 4, 7, 8}, {0, 1, 5, 6, 7}, {0, 2, 3, 4, 5}, {0, 2, 3, 4, 6}, {0, 2, 3, 5, 7}, {0, 2, 3, 6, 7}, {0, 2, 4, 5, 8}, {0, 2, 4, 6, 8}, {0, 2, 5, 7, 8}, {0, 3, 4, 6, 8}, {0, 3, 5, 6, 7}, {0, 4, 5, 7, 8}, {1, 2, 3, 4, 5}, {1, 2, 3, 4, 7}, {1, 2, 3, 5, 8}, {1, 2, 3, 7, 8}, {1, 2, 4, 5, 6}, {1, 2, 4, 6, 7}, {1, 2, 5, 6, 8}, {1, 3, 4, 7, 8}, {1, 3, 5, 6, 8}, {1, 4, 5, 6, 7}, {2, 3, 4, 6, 7}, {2, 3, 5, 7, 8}, {2, 4, 5, 6, 8}, {3, 4, 6, 7, 8}, {3, 5, 6, 7, 8}, {4, 5, 6, 7, 8}] : List (Finset (Fin 9))).toFinset

/-- **The 9-vertex `CP²`.** -/
def cp2_9 : Complex4 (Fin 9) := ⟨cp2Simps, by decide +kernel⟩

/-- The 84 triangles. -/
def cp2Tris : Finset (Finset (Fin 9)) :=
  ([{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 1, 6}, {0, 1, 7}, {0, 1, 8}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 2, 6}, {0, 2, 7}, {0, 2, 8}, {0, 3, 4}, {0, 3, 5}, {0, 3, 6}, {0, 3, 7}, {0, 3, 8}, {0, 4, 5}, {0, 4, 6}, {0, 4, 7}, {0, 4, 8}, {0, 5, 6}, {0, 5, 7}, {0, 5, 8}, {0, 6, 7}, {0, 6, 8}, {0, 7, 8}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 2, 6}, {1, 2, 7}, {1, 2, 8}, {1, 3, 4}, {1, 3, 5}, {1, 3, 6}, {1, 3, 7}, {1, 3, 8}, {1, 4, 5}, {1, 4, 6}, {1, 4, 7}, {1, 4, 8}, {1, 5, 6}, {1, 5, 7}, {1, 5, 8}, {1, 6, 7}, {1, 6, 8}, {1, 7, 8}, {2, 3, 4}, {2, 3, 5}, {2, 3, 6}, {2, 3, 7}, {2, 3, 8}, {2, 4, 5}, {2, 4, 6}, {2, 4, 7}, {2, 4, 8}, {2, 5, 6}, {2, 5, 7}, {2, 5, 8}, {2, 6, 7}, {2, 6, 8}, {2, 7, 8}, {3, 4, 5}, {3, 4, 6}, {3, 4, 7}, {3, 4, 8}, {3, 5, 6}, {3, 5, 7}, {3, 5, 8}, {3, 6, 7}, {3, 6, 8}, {3, 7, 8}, {4, 5, 6}, {4, 5, 7}, {4, 5, 8}, {4, 6, 7}, {4, 6, 8}, {4, 7, 8}, {5, 6, 7}, {5, 6, 8}, {5, 7, 8}, {6, 7, 8}] : List (Finset (Fin 9))).toFinset

/-- The 90 tetrahedra. -/
def cp2Tets : Finset (Finset (Fin 9)) :=
  ([{0, 1, 2, 6}, {0, 1, 2, 7}, {0, 1, 2, 8}, {0, 1, 3, 4}, {0, 1, 3, 5}, {0, 1, 3, 6}, {0, 1, 3, 8}, {0, 1, 4, 5}, {0, 1, 4, 7}, {0, 1, 4, 8}, {0, 1, 5, 6}, {0, 1, 5, 7}, {0, 1, 6, 7}, {0, 1, 6, 8}, {0, 1, 7, 8}, {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 3, 6}, {0, 2, 3, 7}, {0, 2, 4, 5}, {0, 2, 4, 6}, {0, 2, 4, 8}, {0, 2, 5, 7}, {0, 2, 5, 8}, {0, 2, 6, 7}, {0, 2, 6, 8}, {0, 2, 7, 8}, {0, 3, 4, 5}, {0, 3, 4, 6}, {0, 3, 4, 8}, {0, 3, 5, 6}, {0, 3, 5, 7}, {0, 3, 6, 7}, {0, 3, 6, 8}, {0, 4, 5, 7}, {0, 4, 5, 8}, {0, 4, 6, 8}, {0, 4, 7, 8}, {0, 5, 6, 7}, {0, 5, 7, 8}, {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 3, 7}, {1, 2, 3, 8}, {1, 2, 4, 5}, {1, 2, 4, 6}, {1, 2, 4, 7}, {1, 2, 5, 6}, {1, 2, 5, 8}, {1, 2, 6, 7}, {1, 2, 6, 8}, {1, 2, 7, 8}, {1, 3, 4, 5}, {1, 3, 4, 7}, {1, 3, 4, 8}, {1, 3, 5, 6}, {1, 3, 5, 8}, {1, 3, 6, 8}, {1, 3, 7, 8}, {1, 4, 5, 6}, {1, 4, 5, 7}, {1, 4, 6, 7}, {1, 4, 7, 8}, {1, 5, 6, 7}, {1, 5, 6, 8}, {2, 3, 4, 5}, {2, 3, 4, 6}, {2, 3, 4, 7}, {2, 3, 5, 7}, {2, 3, 5, 8}, {2, 3, 6, 7}, {2, 3, 7, 8}, {2, 4, 5, 6}, {2, 4, 5, 8}, {2, 4, 6, 7}, {2, 4, 6, 8}, {2, 5, 6, 8}, {2, 5, 7, 8}, {3, 4, 6, 7}, {3, 4, 6, 8}, {3, 4, 7, 8}, {3, 5, 6, 7}, {3, 5, 6, 8}, {3, 5, 7, 8}, {3, 6, 7, 8}, {4, 5, 6, 7}, {4, 5, 6, 8}, {4, 5, 7, 8}, {4, 6, 7, 8}, {5, 6, 7, 8}] : List (Finset (Fin 9))).toFinset

/-- The 4-simplices of negative orientation in `oCP2`. -/
def cp2Neg : Finset (Finset (Fin 9)) :=
  ([{0, 1, 2, 6, 7}, {0, 1, 2, 7, 8}, {0, 1, 3, 4, 5}, {0, 1, 3, 5, 6}, {0, 1, 3, 6, 8}, {0, 2, 3, 4, 6}, {0, 2, 3, 6, 7}, {0, 2, 4, 5, 8}, {0, 2, 5, 7, 8}, {0, 3, 4, 6, 8}, {0, 3, 5, 6, 7}, {1, 2, 3, 4, 5}, {1, 2, 3, 5, 8}, {1, 2, 5, 6, 8}, {2, 3, 5, 7, 8}, {2, 4, 5, 6, 8}, {3, 4, 6, 7, 8}, {4, 5, 6, 7, 8}] : List (Finset (Fin 9))).toFinset

/-- **The orientation of `cp2_9` of signature `+1`** (relative to the increasing order of the vertices). -/
def oCP2 (s : Finset (Fin 9)) : ℤ := if s ∈ cp2Neg then -1 else 1

lemma tris_cp2 : cp2_9.tris = cp2Tris := by decide +kernel

lemma tets_cp2 : cp2_9.tets = cp2Tets := by decide +kernel

lemma card_verts_cp2 : #(cp2_9.faces 0) = 9 := by decide +kernel

lemma card_edges_cp2 : #(cp2_9.faces 1) = 36 := by decide +kernel

lemma card_tris_cp2 : #cp2_9.tris = 84 := by rw [tris_cp2]; decide +kernel

lemma card_tets_cp2 : #cp2_9.tets = 90 := by rw [tets_cp2]; decide +kernel

lemma card_simps_cp2 : #cp2_9.simps = 36 := by decide +kernel

/-- The Euler characteristic of `cp2_9` is `3`. -/
theorem euler4_cp2 : cp2_9.euler4 = 3 := by
  unfold Complex4.euler4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [card_verts_cp2, card_edges_cp2, show cp2_9.faces 2 = cp2_9.tris from rfl, card_tris_cp2,
    show cp2_9.faces 3 = cp2_9.tets from rfl, card_tets_cp2]
  have : #(cp2_9.faces 4) = 36 := by decide +kernel
  rw [this]
  norm_num

lemma star_cp2_pair : ∀ t ∈ cp2Tets, #(cp2Simps.filter (t ⊆ ·)) = 2 := by decide +kernel

/-- Every tetrahedron of `cp2_9` lies in two 4-simplices. -/
theorem star_cp2 : ∀ t ∈ cp2_9.tets, #(cp2_9.star t) = 2 := by
  rw [tets_cp2]; exact star_cp2_pair

/-- Tetrahedra 0–14. -/
def cp2TetsC0 : Finset (Finset (Fin 9)) :=
  ([{0, 1, 2, 6}, {0, 1, 2, 7}, {0, 1, 2, 8}, {0, 1, 3, 4}, {0, 1, 3, 5}, {0, 1, 3, 6}, {0, 1, 3, 8}, {0, 1, 4, 5}, {0, 1, 4, 7}, {0, 1, 4, 8}, {0, 1, 5, 6}, {0, 1, 5, 7}, {0, 1, 6, 7}, {0, 1, 6, 8}, {0, 1, 7, 8}] : List (Finset (Fin 9))).toFinset

lemma coherent_cp2_0 : ∀ t ∈ cp2TetsC0, ∀ s ∈ cp2Simps.filter (t ⊆ ·), ∀ s' ∈ cp2Simps.filter (t ⊆ ·), s ≠ s' →
    oCP2 s * relSign s t = -(oCP2 s' * relSign s' t) := by decide +kernel

/-- Tetrahedra 15–29. -/
def cp2TetsC1 : Finset (Finset (Fin 9)) :=
  ([{0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 3, 6}, {0, 2, 3, 7}, {0, 2, 4, 5}, {0, 2, 4, 6}, {0, 2, 4, 8}, {0, 2, 5, 7}, {0, 2, 5, 8}, {0, 2, 6, 7}, {0, 2, 6, 8}, {0, 2, 7, 8}, {0, 3, 4, 5}, {0, 3, 4, 6}, {0, 3, 4, 8}] : List (Finset (Fin 9))).toFinset

lemma coherent_cp2_1 : ∀ t ∈ cp2TetsC1, ∀ s ∈ cp2Simps.filter (t ⊆ ·), ∀ s' ∈ cp2Simps.filter (t ⊆ ·), s ≠ s' →
    oCP2 s * relSign s t = -(oCP2 s' * relSign s' t) := by decide +kernel

/-- Tetrahedra 30–44. -/
def cp2TetsC2 : Finset (Finset (Fin 9)) :=
  ([{0, 3, 5, 6}, {0, 3, 5, 7}, {0, 3, 6, 7}, {0, 3, 6, 8}, {0, 4, 5, 7}, {0, 4, 5, 8}, {0, 4, 6, 8}, {0, 4, 7, 8}, {0, 5, 6, 7}, {0, 5, 7, 8}, {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 3, 7}, {1, 2, 3, 8}, {1, 2, 4, 5}] : List (Finset (Fin 9))).toFinset

lemma coherent_cp2_2 : ∀ t ∈ cp2TetsC2, ∀ s ∈ cp2Simps.filter (t ⊆ ·), ∀ s' ∈ cp2Simps.filter (t ⊆ ·), s ≠ s' →
    oCP2 s * relSign s t = -(oCP2 s' * relSign s' t) := by decide +kernel

/-- Tetrahedra 45–59. -/
def cp2TetsC3 : Finset (Finset (Fin 9)) :=
  ([{1, 2, 4, 6}, {1, 2, 4, 7}, {1, 2, 5, 6}, {1, 2, 5, 8}, {1, 2, 6, 7}, {1, 2, 6, 8}, {1, 2, 7, 8}, {1, 3, 4, 5}, {1, 3, 4, 7}, {1, 3, 4, 8}, {1, 3, 5, 6}, {1, 3, 5, 8}, {1, 3, 6, 8}, {1, 3, 7, 8}, {1, 4, 5, 6}] : List (Finset (Fin 9))).toFinset

lemma coherent_cp2_3 : ∀ t ∈ cp2TetsC3, ∀ s ∈ cp2Simps.filter (t ⊆ ·), ∀ s' ∈ cp2Simps.filter (t ⊆ ·), s ≠ s' →
    oCP2 s * relSign s t = -(oCP2 s' * relSign s' t) := by decide +kernel

/-- Tetrahedra 60–74. -/
def cp2TetsC4 : Finset (Finset (Fin 9)) :=
  ([{1, 4, 5, 7}, {1, 4, 6, 7}, {1, 4, 7, 8}, {1, 5, 6, 7}, {1, 5, 6, 8}, {2, 3, 4, 5}, {2, 3, 4, 6}, {2, 3, 4, 7}, {2, 3, 5, 7}, {2, 3, 5, 8}, {2, 3, 6, 7}, {2, 3, 7, 8}, {2, 4, 5, 6}, {2, 4, 5, 8}, {2, 4, 6, 7}] : List (Finset (Fin 9))).toFinset

lemma coherent_cp2_4 : ∀ t ∈ cp2TetsC4, ∀ s ∈ cp2Simps.filter (t ⊆ ·), ∀ s' ∈ cp2Simps.filter (t ⊆ ·), s ≠ s' →
    oCP2 s * relSign s t = -(oCP2 s' * relSign s' t) := by decide +kernel

/-- Tetrahedra 75–89. -/
def cp2TetsC5 : Finset (Finset (Fin 9)) :=
  ([{2, 4, 6, 8}, {2, 5, 6, 8}, {2, 5, 7, 8}, {3, 4, 6, 7}, {3, 4, 6, 8}, {3, 4, 7, 8}, {3, 5, 6, 7}, {3, 5, 6, 8}, {3, 5, 7, 8}, {3, 6, 7, 8}, {4, 5, 6, 7}, {4, 5, 6, 8}, {4, 5, 7, 8}, {4, 6, 7, 8}, {5, 6, 7, 8}] : List (Finset (Fin 9))).toFinset

lemma coherent_cp2_5 : ∀ t ∈ cp2TetsC5, ∀ s ∈ cp2Simps.filter (t ⊆ ·), ∀ s' ∈ cp2Simps.filter (t ⊆ ·), s ≠ s' →
    oCP2 s * relSign s t = -(oCP2 s' * relSign s' t) := by decide +kernel

lemma cp2Tets_chunks : cp2Tets = cp2TetsC0 ∪ cp2TetsC1 ∪ cp2TetsC2 ∪ cp2TetsC3 ∪ cp2TetsC4 ∪ cp2TetsC5 := by decide +kernel
lemma coherent_cp2 : ∀ t ∈ cp2Tets, ∀ s ∈ cp2Simps.filter (t ⊆ ·), ∀ s' ∈ cp2Simps.filter (t ⊆ ·), s ≠ s' →
    oCP2 s * relSign s t = -(oCP2 s' * relSign s' t) := by
  intro t ht
  rw [cp2Tets_chunks] at ht
  simp only [mem_union] at ht
  rcases ht with ((((ht | ht) | ht) | ht) | ht) | ht
  · exact coherent_cp2_0 t ht
  · exact coherent_cp2_1 t ht
  · exact coherent_cp2_2 t ht
  · exact coherent_cp2_3 t ht
  · exact coherent_cp2_4 t ht
  · exact coherent_cp2_5 t ht

/-- **`oCP2` is an orientation of `cp2_9`.** -/
theorem isOrientation_oCP2 : cp2_9.IsOrientation oCP2 where
  sign s _ := by unfold oCP2; split_ifs <;> simp
  coherent s hs s' hs' hne t ht hts hts' := by
    rw [tets_cp2] at ht
    exact coherent_cp2 t ht s (mem_filter.2 ⟨hs, hts⟩) s' (mem_filter.2 ⟨hs', hts'⟩) hne

lemma edge_cp2_data : ∀ e ∈ (cp2Simps.biUnion (powersetCard 2)),
    #(cp2Tris.filter (e ⊆ ·)) = 7 ∧ #(cp2Tets.filter (e ⊆ ·)) = 15 := by decide +kernel

/-- Through every edge of `cp2_9` pass 7 triangles and 15 tetrahedra. -/
theorem edge_cp2 : ∀ e ∈ cp2_9.faces 1, #(cp2_9.tris.filter (e ⊆ ·)) = 7 ∧ #(cp2_9.tets.filter (e ⊆ ·)) = 15 := by
  rw [tris_cp2, tets_cp2]; exact edge_cp2_data

end Lightlike.TV
