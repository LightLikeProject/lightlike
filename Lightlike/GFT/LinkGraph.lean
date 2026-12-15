import Lightlike.GFT.DualLink

/-!
# The link graph of a simplex of the dual, built from the descendant vertices

For a colored graph `G` and a simplex `σ = (S, B)` of its dual `Δ_G` (Gurau, *Lost in translation:
topological singularities in group field theory*, Class. Quantum Grav. 27 (2010) 235023,
arXiv:1006.0714, Section 3.1), the simplex `σ` with the colors `S` is dual to the bubble `B` of the colors
outside `S`; the vertices of `B` are the vertices `v` of `G` whose dual simplices contain `σ`. The
*descendant vertex* of `v ∈ B` is `v` with the half lines of the colors in `S` deleted together with their
strands; the *link graph* of `σ` connects the descendant vertices of the vertices of `B` by the lines of
`G` of the colors outside `S`.

* `descendantLine`: the other end, in `B`, of the line of a color outside `S` at a descendant vertex.
* `linkGraph`: the link graph, a colored graph in dimension `E` with the vertex set `B`, the half lines
  of the colors outside `S` enumerated by `e : Fin (E + 1) ↪ Fin (D + 1)`.
* `Iso`: an isomorphism of colored graphs, a bijection of the vertices that commutes with every line
  and keeps the orientation.
* `linkGraphIso`: the link graph is isomorphic to `G.restrict e v0`, the lines of the colors outside
  `S` restricted to the bubble of `v0 ∈ B`.
* `Iso.dualIso`: an isomorphism of colored graphs gives an order isomorphism of the duals.
* `link_isDual_linkGraph`: the simplices of `Δ_G` that contain `σ` are order isomorphic to the simplices
  of the dual of the link graph, by an isomorphism that lowers the rank by the rank of `σ`.

The isomorphism with the dual of the restricted graph is `linkIso` (`DualLink.lean`); `link_isDual_of_two_le` is its
form for simplices missing at least two colors.

## References

* R. Gurau, *Lost in translation: topological singularities in group field theory*, Class. Quantum
  Grav. 27 (2010) 235023, arXiv:1006.0714, Section 3.1 (descendant vertices and link graphs) and
  Section 5, Theorem 1.
-/

open Finset

namespace Lightlike.GFT

namespace ColoredGraph

/-- **An isomorphism of colored graphs** of the same dimension: a bijection of the vertices that
carries the line of each color at `v` to the line of that color at the image of `v`, and keeps the
orientation. -/
structure Iso {D : ℕ} {V W : Type*} (G : ColoredGraph D V) (H : ColoredGraph D W) where
  /-- The bijection of the vertices. -/
  toEquiv : V ≃ W
  /-- The bijection carries each line to the line of the same color. -/
  map_inv : ∀ c v, toEquiv (G.inv c v) = H.inv c (toEquiv v)
  /-- The bijection keeps the orientation. -/
  map_sign : ∀ v, H.sign (toEquiv v) = G.sign v

section IsoBasic

variable {D : ℕ} {V W : Type*} {G : ColoredGraph D V} {H : ColoredGraph D W}

/-- The inverse of an isomorphism of colored graphs is an isomorphism. -/
def Iso.symm (φ : G.Iso H) : H.Iso G where
  toEquiv := φ.toEquiv.symm
  map_inv c w := by
    apply φ.toEquiv.injective
    rw [φ.map_inv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  map_sign v := by simpa using (φ.map_sign (φ.toEquiv.symm v)).symm

/-- A line of a color in `S` at `a` is carried to a line of a color in `S` at the image of `a`. -/
lemma Iso.adj_map (φ : G.Iso H) (S : Finset (Fin (D + 1))) {a b : V} (h : G.Adj S a b) :
    H.Adj S (φ.toEquiv a) (φ.toEquiv b) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc, (φ.map_inv c a).symm⟩

/-- Two vertices are joined by a chain of lines of colors in `S` exactly when their images are. -/
lemma Iso.reflTransGen_adj_iff (φ : G.Iso H) (S : Finset (Fin (D + 1))) {a b : V} :
    Relation.ReflTransGen (H.Adj S) (φ.toEquiv a) (φ.toEquiv b) ↔
      Relation.ReflTransGen (G.Adj S) a b := by
  constructor
  · intro h
    have h' : Relation.ReflTransGen (G.Adj S) (φ.toEquiv.symm (φ.toEquiv a))
        (φ.toEquiv.symm (φ.toEquiv b)) :=
      Relation.ReflTransGen.lift φ.symm.toEquiv (fun x y hxy => φ.symm.adj_map S hxy) _ _ h
    simpa using h'
  · exact Relation.ReflTransGen.lift φ.toEquiv (fun x y hxy => φ.adj_map S hxy) _ _

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- An isomorphism of colored graphs carries the `S`-bubble of `v` onto the `S`-bubble of the image
of `v`. -/
lemma Iso.mem_bubble_apply_iff (φ : G.Iso H) (S : Finset (Fin (D + 1))) (v w : V) :
    φ.toEquiv w ∈ H.bubble S (φ.toEquiv v) ↔ w ∈ G.bubble S v := by
  rw [mem_bubble_iff, mem_bubble_iff, φ.reflTransGen_adj_iff]

/-- The image of the `S`-bubble of `v` under an isomorphism of colored graphs is the `S`-bubble of the
image of `v`. -/
lemma Iso.map_bubble (φ : G.Iso H) (S : Finset (Fin (D + 1))) (v : V) :
    (G.bubble S v).map φ.toEquiv.toEmbedding = H.bubble S (φ.toEquiv v) := by
  ext x
  rw [Finset.mem_map_equiv]
  have h := φ.mem_bubble_apply_iff S v (φ.toEquiv.symm x)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- The simplex of the dual of `H` that an isomorphism `φ : G ≅ H` gives to a simplex of the dual of
`G`: the same colors, the image of the bubble. -/
def Iso.dualMap (φ : G.Iso H) (σ : DualSimplex G) : DualSimplex H :=
  ⟨(σ.colors, σ.bub.map φ.toEquiv.toEmbedding), by
    obtain ⟨v, hv⟩ := σ.bub_eq
    exact ⟨φ.toEquiv v, by rw [← φ.map_bubble, ← hv]⟩⟩

/-- An isomorphism of colored graphs does not change the colors of a simplex. -/
@[simp] lemma Iso.colors_dualMap (φ : G.Iso H) (σ : DualSimplex G) :
    (φ.dualMap σ).colors = σ.colors := rfl

/-- An isomorphism of colored graphs carries the bubble of a simplex to its image. -/
@[simp] lemma Iso.bub_dualMap (φ : G.Iso H) (σ : DualSimplex G) :
    (φ.dualMap σ).bub = σ.bub.map φ.toEquiv.toEmbedding := rfl

/-- **An isomorphism of colored graphs gives an order isomorphism of their duals**: the simplex with the
colors `S` and the bubble `B` goes to the simplex with the colors `S` and the bubble the image of `B`. -/
def Iso.dualIso (φ : G.Iso H) : DualSimplex G ≃o DualSimplex H where
  toFun := φ.dualMap
  invFun := φ.symm.dualMap
  left_inv σ := by
    refine DualSimplex.ext' rfl ?_
    ext x
    simp [Iso.symm]
  right_inv σ := by
    refine DualSimplex.ext' rfl ?_
    ext x
    simp [Iso.symm]
  map_rel_iff' := by
    intro a b
    rw [DualSimplex.le_def, DualSimplex.le_def]
    simp only [Equiv.coe_fn_mk, Iso.colors_dualMap, Iso.bub_dualMap, Finset.map_subset_map]

end IsoBasic

variable {D E : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {G : ColoredGraph D V}

/-- The colors outside the colors of `σ`, enumerated by `e`, are not colors of `σ`: the half lines
that remain at a descendant vertex are those of the colors `e c`. -/
lemma not_mem_colors_of_image (σ : DualSimplex G) (e : Fin (E + 1) ↪ Fin (D + 1))
    (hT : univ.image e = univ \ σ.colors) (c : Fin (E + 1)) : e c ∉ σ.colors := by
  have h : e c ∈ univ.image e := mem_image_of_mem e (mem_univ c)
  rw [hT] at h
  simpa using h

/-- **The line of a color outside `S` at a descendant vertex**: for a simplex `σ = (S, B)` of the dual
and a vertex `v` of the bubble `B`, the descendant vertex of `v` keeps the half lines of the colors
outside `S`; the line of such a color `c` at `v` joins `v` to the vertex `G.inv c v` of `G`, which is
again a vertex of `B`. -/
def descendantLine (σ : DualSimplex G) (c : Fin (D + 1)) (hc : c ∉ σ.colors)
    (v : {v // v ∈ σ.bub}) : {v // v ∈ σ.bub} :=
  ⟨G.inv c v.1, inv_mem_bub σ v.2 hc⟩

/-- **Gurau's link graph of a simplex of the dual**: the vertices are the descendant vertices of the
vertices of the bubble `B` of `σ = (S, B)`, that is the vertices `v ∈ B` of `G` with the half lines of
the colors in `S` deleted; the half lines that remain are those of the colors outside `S`, enumerated by
`e : Fin (E + 1) ↪ Fin (D + 1)` with image the colors outside `S`. The line of color `c` at a
descendant vertex is the line of `G` of color `e c`, which joins two vertices of `B`; the orientation is
that of `G`. -/
def linkGraph (σ : DualSimplex G) (e : Fin (E + 1) ↪ Fin (D + 1))
    (hT : univ.image e = univ \ σ.colors) : ColoredGraph E {v // v ∈ σ.bub} where
  inv c v := descendantLine σ (e c) (not_mem_colors_of_image σ e hT c) v
  sign v := G.sign v.1
  inv_inv c v := Subtype.ext (G.inv_inv (e c) v.1)
  sign_inv c v := G.sign_inv (e c) v.1

/-- The line of color `c` at a descendant vertex `v` of the link graph is the line of `G` of the color
`e c` at `v`. -/
@[simp] lemma linkGraph_inv_val (σ : DualSimplex G) (e : Fin (E + 1) ↪ Fin (D + 1))
    (hT : univ.image e = univ \ σ.colors) (c : Fin (E + 1)) (v : {v // v ∈ σ.bub}) :
    ((linkGraph σ e hT).inv c v).1 = G.inv (e c) v.1 := rfl

/-- Two descendant vertices are joined by a line of color `c` in the link graph exactly when the
corresponding vertices of `G` are joined by a line of color `e c`. -/
lemma linkGraph_inv_eq_iff (σ : DualSimplex G) (e : Fin (E + 1) ↪ Fin (D + 1))
    (hT : univ.image e = univ \ σ.colors) (c : Fin (E + 1)) (v w : {v // v ∈ σ.bub}) :
    (linkGraph σ e hT).inv c v = w ↔ G.inv (e c) v.1 = w.1 :=
  Subtype.ext_iff

/-- The orientation of a descendant vertex is that of the vertex of `G`. -/
@[simp] lemma linkGraph_sign (σ : DualSimplex G) (e : Fin (E + 1) ↪ Fin (D + 1))
    (hT : univ.image e = univ \ σ.colors) (v : {v // v ∈ σ.bub}) :
    (linkGraph σ e hT).sign v = G.sign v.1 := rfl

/-- **The link graph is the colored graph of the bubble**: for `v0` in the bubble of `σ`, with the
bubble of `σ` the `(univ.image e)`-bubble of `v0`, the link graph of `σ` is isomorphic to `G.restrict e v0`,
the lines of the colors `e c` restricted to the bubble of `v0`, by the identity on the vertices of `G`. -/
def linkGraphIso (σ : DualSimplex G) (e : Fin (E + 1) ↪ Fin (D + 1)) (v0 : V)
    (hT : univ.image e = univ \ σ.colors) (hv0 : σ.bub = G.bubble (univ.image e) v0) :
    (linkGraph σ e hT).Iso (G.restrict e v0) where
  toEquiv := Equiv.subtypeEquivRight (fun x => by rw [hv0])
  map_inv _ _ := Subtype.ext rfl
  map_sign _ := rfl

/-- The isomorphism between the link graph and `G.restrict e v0` is the inclusion of the vertices of
the bubble into the vertices of `G`. -/
@[simp] lemma linkGraphIso_val (σ : DualSimplex G) (e : Fin (E + 1) ↪ Fin (D + 1)) (v0 : V)
    (hT : univ.image e = univ \ σ.colors) (hv0 : σ.bub = G.bubble (univ.image e) v0)
    (v : {v // v ∈ σ.bub}) : ((linkGraphIso σ e v0 hT hv0).toEquiv v).1 = v.1 := rfl

/-- **Gurau's Theorem 1 for the link graph itself** (arXiv:1006.0714, Section 3.1 and Section 5): for a
simplex `σ` of the dual of `G` and an enumeration `e` of the colors outside `σ`, the simplices that
contain `σ` are in order-preserving bijection with the simplices of the dual of the link graph of `σ`,
the graph of the descendant vertices joined by the lines of the colors outside `σ`; the bijection lowers
the rank by the rank of `σ`. -/
theorem link_isDual_linkGraph (σ : DualSimplex G) (e : Fin (E + 1) ↪ Fin (D + 1))
    (hT : univ.image e = univ \ σ.colors) :
    ∃ iso : Set.Ici σ ≃o DualSimplex (linkGraph σ e hT),
      ∀ τ, ((dual G).link σ).rk τ = (dual (linkGraph σ e hT)).rk (iso τ) := by
  obtain ⟨v0, hv0'⟩ := DualSimplex.exists_mem_bub σ
  have hv0 : σ.bub = G.bubble (univ.image e) v0 := by
    rw [hT]; exact DualSimplex.bub_eq_of_mem σ hv0'
  refine ⟨(linkIso σ e v0 hT hv0).trans (linkGraphIso σ e v0 hT hv0).dualIso.symm, fun τ => ?_⟩
  rw [linkIso_rk σ e v0 hT hv0 τ]
  rfl

/-- **Every simplex of the dual that does not have all colors has a link graph whose dual is its
link**: the colors outside `σ` can be enumerated in increasing order, and the link of `σ` is order
isomorphic to the dual of the link graph, lowering the rank by the rank of `σ`. -/
theorem exists_link_isDual_linkGraph (σ : DualSimplex G) (hσ : σ.colors ≠ univ) :
    ∃ (E : ℕ) (e : Fin (E + 1) ↪ Fin (D + 1)) (hT : univ.image e = univ \ σ.colors),
      ∃ iso : Set.Ici σ ≃o DualSimplex (linkGraph σ e hT),
        ∀ τ, ((dual G).link σ).rk τ = (dual (linkGraph σ e hT)).rk (iso τ) := by
  obtain ⟨E, e, -, hT, -, -⟩ := link_isDual σ hσ
  exact ⟨E, e, hT, link_isDual_linkGraph σ e hT⟩

end ColoredGraph

end Lightlike.GFT
