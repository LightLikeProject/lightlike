import Mathlib
import Lightlike.TuraevViro.CraneYetterSubFourCoord

/-!
# The boundary of the 5-simplex on the vertices `{0, …, 5}` of `Fin 7`, in coordinates

`bd7 = sphere {0, …, 5}` is the complex on which the 1-5 move `sub7` is performed (`sub7 = bd7.move isMove_sub7`). Its
weights at `q = e^{iπ/4}` are read in the rank coordinates `sel7` of `CraneYetterSubFourCoord`, as for `sub7`
(`bdSg7`, `bdN7`, `bdB7`, with the orientation `relSign {0, …, 5}`), and its cocycles are the cone colourings
`coneColB` of their values on the ten triangles through `0`.
-/

open Finset Lightlike.FourD Lightlike.FourD.Complex4

namespace Lightlike.TV

/-- **The boundary of the 5-simplex on the vertices `{0, …, 5}` of `Fin 7`**: the complex of the 1-5 move `sub7`. -/
def bd7 : Complex4 (Fin 7) := sphere S6in7

lemma sub7_eq_move : sub7 = bd7.move isMove_sub7 := rfl

lemma simps_bd7 : bd7.simps = {{0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5},
    {1, 2, 3, 4, 5}} := by
  unfold bd7 sphere S6in7; decide +kernel

lemma mem_tris_bd7 (f : Finset (Fin 7)) : f ∈ bd7.tris ↔ #f = 3 ∧ (6 : Fin 7) ∉ f := by
  unfold Complex4.tris Complex4.faces; rw [simps_bd7]; revert f; decide +kernel

lemma mem_tets_bd7 (f : Finset (Fin 7)) : f ∈ bd7.tets ↔ #f = 4 ∧ (6 : Fin 7) ∉ f := by
  unfold Complex4.tets Complex4.faces; rw [simps_bd7]; revert f; decide +kernel

lemma sel7_tets_bd7 : ∀ t ∈ bd7.tets, (∀ i : Fin 4, sel7 t i ∈ t) ∧ ∀ i j : Fin 4, i < j → sel7 t i < sel7 t j := by
  intro t ht
  rw [mem_tets_bd7] at ht
  revert t; decide +kernel

lemma sel7_simps_bd7 : ∀ s ∈ bd7.simps, (∀ i : Fin 5, sel7 s i ∈ s) ∧ ∀ i j : Fin 5, i < j → sel7 s i < sel7 s j := by
  rw [simps_bd7]; decide +kernel

lemma oef_bd7_tet {t : Finset (Fin 7)} (ht : t ∈ bd7.tets) (h : #t = 4) (i : Fin 4) :
    t.orderEmbOfFin h i = sel7 t i :=
  oef_sel7 h (sel7_tets_bd7 t ht).1 (sel7_tets_bd7 t ht).2 i

lemma oef_bd7_simp {s : Finset (Fin 7)} (hs : s ∈ bd7.simps) (h : #s = 5) (i : Fin 5) :
    s.orderEmbOfFin h i = sel7 s i :=
  oef_sel7 h (sel7_simps_bd7 s hs).1 (sel7_simps_bd7 s hs).2 i

/-- The sign of the weight of a colouring of `bd7` at `r = 4`, in coordinates. -/
def bdSg7 (col : Finset (Fin 7) → ℕ) : ℤ :=
  (∏ f ∈ bd7.tris, (-1 : ℤ) ^ col f) * (∏ t ∈ bd7.tets, (-1 : ℤ) ^ (tetN7 col t).natAbs) *
    ∏ s ∈ bd7.simps, vtx4Sg (bits7 col s)

/-- The power of `√2` of the weight of a colouring of `bd7` at `r = 4`, in coordinates. -/
def bdN7 (col : Finset (Fin 7) → ℕ) : ℤ :=
  (∑ f ∈ bd7.tris, (col f : ℤ)) + (∑ t ∈ bd7.tets, tetN7 col t) + ∑ s ∈ bd7.simps, (vtx4A (bits7 col s) : ℤ)

/-- The power of `ζ` of the weight of a colouring of `bd7` at `r = 4` with the orientation `relSign {0, …, 5}`. -/
def bdB7 (col : Finset (Fin 7) → ℕ) : ℕ :=
  ∑ s ∈ bd7.simps, (if relSign S6in7 s = 1 then 1 else 31) * vtx4B (bits7 col s)

/-- The theta parities of a colouring on the tetrahedra of `bd7`, in coordinates. -/
def ParCoordB7 (col : Finset (Fin 7) → ℕ) : Prop :=
  ∀ t ∈ bd7.tets, (col t + col (t.erase (sel7 t 0)) + col (t.erase (sel7 t 2))) % 2 = 0 ∧
    (col t + col (t.erase (sel7 t 1)) + col (t.erase (sel7 t 3))) % 2 = 0

/-- The ten triangles of `bd7` through the vertex `0`. -/
def triB0 : Finset (Finset (Fin 7)) := bd7.tris.filter fun f => (0 : Fin 7) ∈ f

/-- **The cone colouring of `bd7`** determined by a datum on the triangles through `0`; `0` off the faces of `bd7`. As
`coneCol7`, with the faces of `bd7` (no vertex `6`) in place of those of `sub7`. -/
def coneColB (γ : Finset (Fin 7) → ℕ) (f : Finset (Fin 7)) : ℕ :=
  if #f = 3 ∧ (6 : Fin 7) ∉ f then triCol7 γ f
  else if #f = 4 ∧ (6 : Fin 7) ∉ f then tetCol7 γ f else 0

end Lightlike.TV
