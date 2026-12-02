import Lightlike.TuraevViro.CraneYetterMoves

/-!
# The local sum of a Pachner move without the complex, and the 3-3 star of a core `S ⊆ Fin 6`

The local sum `cyLocal r K σ τ o c` of a move (`CraneYetterMoves`) depends on the complex `K` only through its faces
containing `σ`, and these are the sets `σ ∪ τ'` with `τ'` a proper subset of `τ` (`IsMove.filter_allFaces_eq_image`).
So it is the sum `cyStarLocal r σ τ o c` over the colours of the faces `starFaces σ τ`, defined from `σ` and `τ` alone
(`cyLocal_eq_cyStarLocal`), with the weight `cyStarW` of the star: the loop values of its triangles, the weights of its
tetrahedra and the braided vertices `cyVertexAt` of its 4-simplices `(σ ∪ τ) \ {v}`, `v ∈ τ`.

On the six ordered vertices `Fin 6`, a 3-3 move is given by its core `S` (`#S = 3`) and `Sᶜ`. The face of `∂Δ⁵`
omitting `v` carries the induced sign `(-1)^v`, and the star after the move is the other half of `∂Δ⁵` with the opposite
sign; `o33 ε` is that orientation up to the global sign `ε`. `star33Sum r S ε c` is the local sum of the star with core
`S`; the 3-3 identity for the core `S` is `star33Sum r Sᶜ (-ε) c = star33Sum r S ε c`.
-/

open Finset Lightlike.FourD Complex4

namespace Lightlike.TV

section star

variable {V : Type*} [LinearOrder V]

/-- **The faces of the star of a move** with `n` vertices: the sets `σ ∪ τ'` with `τ'` a proper subset of `τ`. -/
def starFaces (σ τ : Finset V) (n : ℕ) : Finset (Finset V) :=
  ((τ.powerset.erase τ).image (σ ∪ ·)).filter (fun f => #f = n)

/-- **The colourable faces of the star**: its triangles and its tetrahedra. -/
def starCol (σ τ : Finset V) : Finset (Finset V) := starFaces σ τ 3 ∪ starFaces σ τ 4

/-- **The weight of the star of a move** for a colouring `col`: the loop values of its triangles, the weights of its
tetrahedra and the vertices of its 4-simplices `(σ ∪ τ) \ {v}`, `v ∈ τ`. -/
noncomputable def cyStarW (r : ℕ) (σ τ : Finset V) (o : Finset V → ℤ) (col : Finset V → ℕ) : ℂ :=
  (∏ f ∈ starFaces σ τ 3, (tlDelta r (col f) : ℂ)) * (∏ t ∈ starFaces σ τ 4, (cyTetWeight r col t : ℂ)) *
    ∏ v ∈ τ, cyVertexAt r col ((σ ∪ τ).erase v) (o ((σ ∪ τ).erase v))

/-- **The local sum of the star**: the sum over the colours `0, …, r - 2` of its triangles and tetrahedra of its
weight, the other faces coloured by `c`. -/
noncomputable def cyStarLocal (r : ℕ) (σ τ : Finset V) (o : Finset V → ℤ) (c : Finset V → ℕ) : ℂ :=
  ∑ d ∈ (starCol σ τ).pi (fun _ => range (r - 1)),
    cyStarW r σ τ o (glueCol ∅ (starCol σ τ) c (Lightlike.PR.extS (starCol σ τ) d))

variable {K : Complex4 V} {σ τ : Finset V}

/-- The `k`-faces of `K` containing `σ` are the faces of the star with `k + 1` vertices. -/
lemma faces_filter_eq_starFaces (h : IsMove K σ τ) (k : ℕ) :
    (K.faces k).filter (σ ⊆ ·) = starFaces σ τ (k + 1) := by
  have key := congrArg (fun A => A.filter (fun f => #f = k + 1)) h.filter_allFaces_eq_image
  simp only [filter_filter] at key
  rw [starFaces, ← key]
  ext f
  simp only [mem_filter, Lightlike.SpinFoam.mem_faces_iff]
  tauto

/-- The colourable faces of `K` containing `σ` are those of the star. -/
lemma colFaces_filter_eq_starCol (h : IsMove K σ τ) :
    (Lightlike.SpinFoam.colFaces K).filter (σ ⊆ ·) = starCol σ τ := by
  rw [Lightlike.SpinFoam.colFaces, filter_union, faces_filter_eq_starFaces h 2,
    faces_filter_eq_starFaces h 3, starCol]

/-- The weight of the faces containing `σ` is the weight of the star. -/
lemma cyInnerW_eq_cyStarW (h : IsMove K σ τ) (r : ℕ) (o : Finset V → ℤ) (col : Finset V → ℕ) :
    cyInnerW r K σ τ o col = cyStarW r σ τ o col := by
  rw [cyInnerW, cyStarW, faces_filter_eq_starFaces h 2, faces_filter_eq_starFaces h 3]

/-- **The local sum of a move is the local sum of its star**, which does not involve the complex. -/
theorem cyLocal_eq_cyStarLocal (h : IsMove K σ τ) (r : ℕ) (o : Finset V → ℤ) (c : Finset V → ℕ) :
    cyLocal r K σ τ o c = cyStarLocal r σ τ o c := by
  rw [cyLocal, cyStarLocal, colFaces_filter_eq_starCol h]
  refine sum_congr rfl fun d _ => ?_
  rw [cyInnerW_eq_cyStarW h]
  rfl

end star

/-! ### The 3-3 star of a core `S ⊆ Fin 6` -/

/-- **The orientation of the 3-3 star** up to the global sign `ε`: the 4-simplex omitting `v` gets `ε (-1)^v`, the
sign it has as a face of `∂Δ⁵`. -/
def o33 (ε : ℤˣ) (s : Finset (Fin 6)) : ℤ := (ε : ℤ) * ∏ v ∈ univ \ s, (-1 : ℤ) ^ (v : ℕ)

lemma o33_erase (ε : ℤˣ) (v : Fin 6) : o33 ε (univ.erase v) = (ε : ℤ) * (-1) ^ (v : ℕ) := by
  have hs : (univ : Finset (Fin 6)) \ univ.erase v = {v} := by ext x; simp
  rw [o33, hs, prod_singleton]

/-- **The local sum of the 3-3 star with core `S`** (the triangle `S`, the tetrahedra `S ∪ {w}` for `w ∉ S` and the
4-simplices omitting `v ∉ S`), oriented by `o33 ε`. Before the move with core `S`, after it with core `Sᶜ`. -/
noncomputable def star33Sum (r : ℕ) (S : Finset (Fin 6)) (ε : ℤˣ) (c : Finset (Fin 6) → ℕ) : ℂ :=
  cyStarLocal r S Sᶜ (o33 ε) c

/-- `S ∪ Sᶜ` is all of `Fin 6`. -/
lemma union_compl_fin6 (S : Finset (Fin 6)) : S ∪ Sᶜ = univ := by
  rw [union_compl]

variable {K : Complex4 (Fin 6)}

/-- **The bridge to the move**: for a 3-3 move of a complex on `Fin 6` with core `S` and an orientation that is `o33 ε`
on the star, the local sum is `star33Sum`. -/
theorem cyLocal_eq_star33Sum {S : Finset (Fin 6)} (h : IsMove K S Sᶜ) (r : ℕ) {o : Finset (Fin 6) → ℤ} (ε : ℤˣ)
    (ho : ∀ v ∉ S, o (univ.erase v) = o33 ε (univ.erase v)) (c : Finset (Fin 6) → ℕ) :
    cyLocal r K S Sᶜ o c = star33Sum r S ε c := by
  rw [cyLocal_eq_cyStarLocal h, star33Sum, cyStarLocal, cyStarLocal]
  refine sum_congr rfl fun d _ => ?_
  rw [cyStarW, cyStarW]
  congr 1
  refine prod_congr rfl fun v hv => ?_
  rw [union_compl_fin6, ho v (mem_compl.mp hv)]

end Lightlike.TV
