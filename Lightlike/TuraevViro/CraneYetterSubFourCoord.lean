import Mathlib
import Lightlike.TuraevViro.CraneYetterWeightFourGlobal
import Lightlike.TuraevViro.CraneYetterZetaVec
import Lightlike.TuraevViro.CraneYetterSphereFourCoord
import Lightlike.FourD.Pachner
import Lightlike.FourD.Orientation

/-!
# The 1-5 subdivision of `∂Δ⁵` and its Crane–Yetter weights at `q = e^{iπ/4}` in coordinates

`sub7` is the Pachner 1-5 move of the boundary of the 5-simplex `sphere {0, …, 5}` (vertices in `Fin 7`) at the
4-simplex `{0, 1, 2, 3, 4}`, with the new vertex `6` (`σ = {0, …, 4}`, `τ = {6}`): ten 4-simplices, face numbers
`(7, 20, 30, 25, 10)`. `o7` is an orientation of it (`isOrientation_sub7`).

For the kernel the sorted vertices of a face are selected by rank (`sel7`, without sorting), and they agree with
`orderEmbOfFin` on the faces of `sub7` (`oef_sub7`). The weight `craneYetterWeight 4 sub7 o7` of a colouring by `{0, 1}`
with the theta parities is then `subSg7 · √2^{subN7} · ζ^{subB7}`. A ℤ/2 2-cocycle of `sub7` is the cone colouring of its
values on the fourteen triangles through `0` (`coneCol7`): every triangle `f` not through `0` spans the tetrahedron
`insert 0 f` of `sub7`, and the theta parities of a tetrahedron make its four triangle colours add up to an even number
(`sum_erase_even_of_parity`, for any complex).
-/

open Finset Lightlike.FourD Lightlike.FourD.Complex4

namespace Lightlike.TV

/-! ### A cocycle relation from the theta parities, for any complex -/

section Generic

variable {V : Type*} [LinearOrder V]

/-- **The four triangles of a tetrahedron with the theta parities have an even colour sum.** -/
lemma sum_erase_even_of_parity {col : Finset V → ℕ} (hc : ∀ f, col f ≤ 1) {t : Finset V} (h4 : #t = 4)
    (p1 : (col t + col (t.erase (t.orderEmbOfFin h4 0)) + col (t.erase (t.orderEmbOfFin h4 2))) % 2 = 0)
    (p2 : (col t + col (t.erase (t.orderEmbOfFin h4 1)) + col (t.erase (t.orderEmbOfFin h4 3))) % 2 = 0) :
    (∑ x ∈ t, col (t.erase x)) % 2 = 0 := by
  have e : ∑ x ∈ t, col (t.erase x) = ∑ i : Fin 4, col (t.erase (t.orderEmbOfFin h4 i)) := by
    have := Finset.sum_map (univ : Finset (Fin 4)) (t.orderEmbOfFin h4).toEmbedding (fun x => col (t.erase x))
    rw [Finset.map_orderEmbOfFin_univ] at this
    rw [this]
    rfl
  rw [e, Fin.sum_univ_four]
  have := hc t
  omega

/-- **A triangle not through `z` is coned from `z`**: if `insert z f` is a tetrahedron of `K` and the colouring satisfies
the theta parities, then `col f` is the parity of the colours of the three triangles `insert z (f.erase x)`. -/
lemma tri_cone_of_parity {K : Complex4 V} {col : Finset V → ℕ} (hc : ∀ f, col f ≤ 1) (hpar : TetParity K col)
    {z : V} {f : Finset V} (hz : z ∉ f) (ht : insert z f ∈ K.tets) :
    col f = (∑ x ∈ f, col (insert z (f.erase x))) % 2 := by
  have h4 : #(insert z f) = 4 := K.card_of_mem_faces ht
  have h := sum_erase_even_of_parity hc h4 (hpar _ ht h4).1 (hpar _ ht h4).2
  rw [Finset.sum_insert hz, Finset.erase_insert hz] at h
  have e : ∑ x ∈ f, col ((insert z f).erase x) = ∑ x ∈ f, col (insert z (f.erase x)) :=
    Finset.sum_congr rfl fun x hx => by rw [Finset.erase_insert_of_ne (by rintro rfl; exact hz hx)]
  rw [e] at h
  have := hc f
  omega

end Generic

/-! ### The complex and its orientation -/

/-- The vertex set `{0, …, 5}` of `∂Δ⁵` inside `Fin 7`. -/
def S6in7 : Finset (Fin 7) := {0, 1, 2, 3, 4, 5}

/-- The 1-5 move of `∂Δ⁵` at `{0, 1, 2, 3, 4}` with the new vertex `6` is a Pachner move. -/
lemma isMove_sub7 : (sphere S6in7).IsMove {0, 1, 2, 3, 4} {6} where
  disj := by decide
  card := by decide
  nonempty_left := ⟨0, by decide⟩
  nonempty_right := ⟨6, by decide⟩
  mem := by unfold sphere S6in7; decide +kernel
  star := by unfold sphere S6in7; decide +kernel
  fresh := by unfold sphere S6in7; decide +kernel

/-- **The 1-5 subdivision of `∂Δ⁵`**: the Pachner move of `sphere {0, …, 5}` replacing the 4-simplex `{0, 1, 2, 3, 4}`
by the cone over its boundary from the new vertex `6`. -/
def sub7 : Complex4 (Fin 7) := (sphere S6in7).move isMove_sub7

/-- An orientation of `sub7`: `relSign {0, …, 5}` on the 4-simplices of `∂Δ⁵`, `-relSign {0, 1, 2, 3, 4, 6}` on the new
ones. -/
def o7 (s : Finset (Fin 7)) : ℤ := if (6 : Fin 7) ∈ s then -relSign {0, 1, 2, 3, 4, 6} s else relSign S6in7 s

lemma simps_sub7 : sub7.simps = {{0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5},
    {0, 1, 2, 3, 6}, {0, 1, 2, 4, 6}, {0, 1, 3, 4, 6}, {0, 2, 3, 4, 6}, {1, 2, 3, 4, 6}} := by
  unfold sub7 Complex4.move sphere S6in7; decide +kernel

lemma mem_tris_sub7 (f : Finset (Fin 7)) : f ∈ sub7.tris ↔ #f = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ f := by
  unfold Complex4.tris Complex4.faces; rw [simps_sub7]; revert f; decide +kernel

lemma mem_tets_sub7 (f : Finset (Fin 7)) : f ∈ sub7.tets ↔ #f = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ f := by
  unfold Complex4.tets Complex4.faces; rw [simps_sub7]; revert f; decide +kernel

/-! ### Coordinates by rank -/

/-- The element of rank `i` of a set of vertices, selected without sorting (`0` if there is none). -/
def sel7 (s : Finset (Fin 7)) (i : ℕ) : Fin 7 :=
  ⟨(∑ x ∈ s.filter (fun x => #(s.filter (· < x)) = i), (x : ℕ)) % 7, Nat.mod_lt _ (by norm_num)⟩

lemma oef_sel7 {s : Finset (Fin 7)} {k : ℕ} (h : #s = k) (hm : ∀ i : Fin k, sel7 s i ∈ s)
    (hs : ∀ i j : Fin k, i < j → sel7 s i < sel7 s j) (i : Fin k) : s.orderEmbOfFin h i = sel7 s i :=
  (congrFun (Finset.orderEmbOfFin_unique h (f := fun i : Fin k => sel7 s i) hm (fun i j hij => hs i j hij)) i).symm

lemma sel7_tets : ∀ t ∈ sub7.tets, (∀ i : Fin 4, sel7 t i ∈ t) ∧ ∀ i j : Fin 4, i < j → sel7 t i < sel7 t j := by
  intro t ht
  rw [mem_tets_sub7] at ht
  revert t; decide +kernel

lemma sel7_simps : ∀ s ∈ sub7.simps, (∀ i : Fin 5, sel7 s i ∈ s) ∧ ∀ i j : Fin 5, i < j → sel7 s i < sel7 s j := by
  rw [simps_sub7]; decide +kernel

lemma oef_sub7_tet {t : Finset (Fin 7)} (ht : t ∈ sub7.tets) (h : #t = 4) (i : Fin 4) :
    t.orderEmbOfFin h i = sel7 t i :=
  oef_sel7 h (sel7_tets t ht).1 (sel7_tets t ht).2 i

lemma oef_sub7_simp {s : Finset (Fin 7)} (hs : s ∈ sub7.simps) (h : #s = 5) (i : Fin 5) :
    s.orderEmbOfFin h i = sel7 s i :=
  oef_sel7 h (sel7_simps s hs).1 (sel7_simps s hs).2 i

/-- `tetN` of a tetrahedron of `sub7`, in coordinates. -/
def tetN7 (col : Finset (Fin 7) → ℕ) (t : Finset (Fin 7)) : ℤ :=
  (col t : ℤ) - thetaE4 (col t) (col (t.erase (sel7 t 0))) (col (t.erase (sel7 t 2))) -
    thetaE4 (col t) (col (t.erase (sel7 t 1))) (col (t.erase (sel7 t 3)))

/-- `simpBits` of a 4-simplex of `sub7`, in coordinates. -/
def bits7 (col : Finset (Fin 7) → ℕ) (s : Finset (Fin 7)) : ℕ :=
  bitIdx (col (({0, 1, 2} : Finset ℕ).image (sel7 s))) (col (({0, 1, 3} : Finset ℕ).image (sel7 s)))
    (col (({0, 1, 4} : Finset ℕ).image (sel7 s))) (col (({0, 2, 3} : Finset ℕ).image (sel7 s)))
    (col (({0, 2, 4} : Finset ℕ).image (sel7 s))) (col (({0, 3, 4} : Finset ℕ).image (sel7 s)))

/-- The sign of the weight of a colouring of `sub7` at `r = 4`, in coordinates. -/
def subSg7 (col : Finset (Fin 7) → ℕ) : ℤ :=
  (∏ f ∈ sub7.tris, (-1 : ℤ) ^ col f) * (∏ t ∈ sub7.tets, (-1 : ℤ) ^ (tetN7 col t).natAbs) *
    ∏ s ∈ sub7.simps, vtx4Sg (bits7 col s)

/-- The power of `√2` of the weight of a colouring of `sub7` at `r = 4`, in coordinates. -/
def subN7 (col : Finset (Fin 7) → ℕ) : ℤ :=
  (∑ f ∈ sub7.tris, (col f : ℤ)) + (∑ t ∈ sub7.tets, tetN7 col t) + ∑ s ∈ sub7.simps, (vtx4A (bits7 col s) : ℤ)

/-- The power of `ζ` of the weight of a colouring of `sub7` at `r = 4` with the orientation `o7`. -/
def subB7 (col : Finset (Fin 7) → ℕ) : ℕ :=
  ∑ s ∈ sub7.simps, (if o7 s = 1 then 1 else 31) * vtx4B (bits7 col s)

/-- The theta parities of a colouring on the tetrahedra of `sub7`, in coordinates. -/
def ParCoord7 (col : Finset (Fin 7) → ℕ) : Prop :=
  ∀ t ∈ sub7.tets, (col t + col (t.erase (sel7 t 0)) + col (t.erase (sel7 t 2))) % 2 = 0 ∧
    (col t + col (t.erase (sel7 t 1)) + col (t.erase (sel7 t 3))) % 2 = 0

instance (col : Finset (Fin 7) → ℕ) : Decidable (ParCoord7 col) := by unfold ParCoord7; infer_instance

/-! ### Cone colourings -/

/-- The fourteen triangles of `sub7` through the vertex `0`. -/
def tri07 : Finset (Finset (Fin 7)) := sub7.tris.filter fun f => (0 : Fin 7) ∈ f

/-- The colour of a triangle determined by a datum on the triangles through `0`. -/
def triCol7 (γ : Finset (Fin 7) → ℕ) (f : Finset (Fin 7)) : ℕ :=
  if (0 : Fin 7) ∈ f then γ f else (∑ x ∈ f, γ (insert 0 (f.erase x))) % 2

/-- The forced colour of a tetrahedron: the parity of its triangles opposite its lowest and third vertex. -/
def tetCol7 (γ : Finset (Fin 7) → ℕ) (t : Finset (Fin 7)) : ℕ :=
  (triCol7 γ (t.erase (sel7 t 0)) + triCol7 γ (t.erase (sel7 t 2))) % 2

/-- **The cone colouring of `sub7`** determined by a datum on the triangles through `0`; `0` off the faces of `sub7`. -/
def coneCol7 (γ : Finset (Fin 7) → ℕ) (f : Finset (Fin 7)) : ℕ :=
  if #f = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ f then triCol7 γ f
  else if #f = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ f then tetCol7 γ f else 0

/-- The coefficient vector of `2⁵ ×` the weight of the cone colouring of the datum `γ`. -/
def subVec7 (γ : Finset (Fin 7) → ℕ) : Fin 16 → ℤ :=
  zvMono (subSg7 (coneCol7 γ)) (subN7 (coneCol7 γ) + 10).toNat (subB7 (coneCol7 γ))

/-- The chunk key of a datum: its colours on the triangles `012, 013, 014, 015, 016, 023, 024, 025`. -/
def key7 (γ : Finset (Fin 7) → ℕ) : ℕ :=
  γ {0, 1, 2} + 2 * γ {0, 1, 3} + 4 * γ {0, 1, 4} + 8 * γ {0, 1, 5} + 16 * γ {0, 1, 6} + 32 * γ {0, 2, 3} +
    64 * γ {0, 2, 4} + 128 * γ {0, 2, 5}

/-- The cone data with chunk key `k`. -/
def subChunk (k : ℕ) : Finset (∀ f ∈ tri07, ℕ) :=
  (tri07.pi (fun _ => range 2)).filter fun b => key7 (Lightlike.PR.extS tri07 b) = k

end Lightlike.TV
