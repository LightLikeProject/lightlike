import Lightlike.FieldTheory.ZeroDim.GraphExp

/-!
# One-particle-irreducible graphs

A labelled graph `Γ : LGraph n k` (half-edges `Fin n`, vertices `Fin k`, edges the 2-cycles of the involution and legs
its fixed points; Borinsky, *Graphs in perturbation theory*, arXiv:1807.02046v1, §2.1) is **one-particle irreducible**
(1PI, bridgeless) if it is connected and stays connected after any one of its edges is cut, the usual definition.
Cutting the edge at a half-edge `h` turns `h` and its partner into legs (`cutEdge`).

* `cutEdge_smul`, `isOnePI_smul`: cutting commutes with relabelling, so being 1PI is an invariant of the isomorphism
  class.
* `IsOnePI.isConnected`: a 1PI graph is connected.
* Trust checks (`decide`): the **melon** (two four-valent vertices joined by four edges) is 1PI (`melon_isOnePI`),
  and the **barbell** (two three-valent vertices with a self-loop each, joined by one edge) is connected but not 1PI,
  its middle edge being a bridge (`barbell_isConnected_not_isOnePI`).

Legs here are fixed points of the involution. The Feynman rules of `GraphRules` attach the sources to one-valent
vertices instead; relating the two pictures is part of the 1PI expansion of the Legendre transform, not of this file.
-/

open Finset Function

namespace Lightlike.FieldTheory.GraphAlg

variable {n k : ℕ}

/-- The involution with the edge at `h` cut: `h` and its partner become fixed points (legs). -/
def cutInv (Γ : LGraph n k) (h : Fin n) (x : Fin n) : Fin n :=
  if x = h ∨ x = Γ.inv h then x else Γ.inv x

lemma cutInv_involutive (Γ : LGraph n k) (h : Fin n) : Involutive (cutInv Γ h) := by
  intro x
  unfold cutInv
  by_cases hx : x = h ∨ x = Γ.inv h
  · simp [hx]
  · have hy : ¬(Γ.inv x = h ∨ Γ.inv x = Γ.inv h) := by
      rintro (e | e)
      · exact hx (Or.inr (by rw [← e, Γ.invol x]))
      · exact hx (Or.inl (Γ.invol.injective e))
    simp only [hx, hy, ↓reduceIte, Γ.invol x]

/-- **The graph with the edge at `h` cut**: same vertices and attachment, `h` and `Γ.inv h` become legs. -/
def cutEdge (Γ : LGraph n k) (h : Fin n) : LGraph n k := ⟨Γ.att, cutInv Γ h, cutInv_involutive Γ h⟩

/-- A graph is **one-particle irreducible** (bridgeless): connected, and connected after cutting any one edge. -/
def IsOnePI (Γ : LGraph n k) : Prop := IsConnected Γ ∧ ∀ h, Γ.inv h ≠ h → IsConnected (cutEdge Γ h)

lemma IsOnePI.isConnected {Γ : LGraph n k} (h : IsOnePI Γ) : IsConnected Γ := h.1

/-- **Cutting commutes with relabelling.** -/
theorem cutEdge_smul (g : Relabel n k) (Γ : LGraph n k) (h : Fin n) :
    cutEdge (g • Γ) (g.1 h) = g • cutEdge Γ h := by
  ext x
  · rfl
  · simp only [cutEdge, cutInv, smul_inv, comp_apply, Equiv.symm_apply_apply]
    by_cases hx : g.1.symm x = h ∨ g.1.symm x = Γ.inv h
    · have hx' : x = g.1 h ∨ x = g.1 (Γ.inv h) := by
        rcases hx with e | e
        · exact Or.inl (by rw [← e, Equiv.apply_symm_apply])
        · exact Or.inr (by rw [← e, Equiv.apply_symm_apply])
      simp only [hx', hx, ↓reduceIte, Equiv.apply_symm_apply]
    · have hx' : ¬(x = g.1 h ∨ x = g.1 (Γ.inv h)) := by
        rintro (e | e)
        · exact hx (Or.inl (by rw [e, Equiv.symm_apply_apply]))
        · exact hx (Or.inr (by rw [e, Equiv.symm_apply_apply]))
      simp only [hx', hx, ↓reduceIte]

/-- **Being 1PI is an invariant of the isomorphism class.** -/
theorem isOnePI_smul (g : Relabel n k) (Γ : LGraph n k) : IsOnePI (g • Γ) ↔ IsOnePI Γ := by
  constructor
  · rintro ⟨hc, hcut⟩
    refine ⟨(isConnected_smul g Γ).mp hc, fun h hh => ?_⟩
    have hh' : (g • Γ).inv (g.1 h) ≠ g.1 h := by
      simpa [smul_inv, Equiv.symm_apply_apply] using hh
    have := hcut (g.1 h) hh'
    rwa [cutEdge_smul, isConnected_smul] at this
  · rintro ⟨hc, hcut⟩
    refine ⟨(isConnected_smul g Γ).mpr hc, fun h hh => ?_⟩
    have hh' : Γ.inv (g.1.symm h) ≠ g.1.symm h := by
      intro e
      apply hh
      simp only [smul_inv, comp_apply, e, Equiv.apply_symm_apply]
    have := (isConnected_smul g (cutEdge Γ (g.1.symm h))).mpr (hcut (g.1.symm h) hh')
    rwa [← cutEdge_smul, Equiv.apply_symm_apply] at this

/-! ### Trust checks: the melon and the barbell -/

instance (Γ : LGraph n k) : Decidable (IsConnected Γ) := by
  unfold IsConnected HalfEdge.ConnOn HalfEdge.Closed
  infer_instance

instance (Γ : LGraph n k) : Decidable (IsOnePI Γ) := by
  unfold IsOnePI
  infer_instance

/-- The **melon**: two four-valent vertices joined by four edges (half-edges `0, …, 3` at vertex `0`, `4, …, 7` at
vertex `1`, `i ↔ i + 4`). -/
def melon : LGraph 8 2 where
  att := ![0, 0, 0, 0, 1, 1, 1, 1]
  inv := ![4, 5, 6, 7, 0, 1, 2, 3]
  invol := by intro x; revert x; decide

/-- The **barbell**: two three-valent vertices, each with a self-loop (`0 ↔ 1` at vertex `0`, `4 ↔ 5` at vertex `1`),
joined by one edge `2 ↔ 3`, its bridge. -/
def barbell : LGraph 6 2 where
  att := ![0, 0, 0, 1, 1, 1]
  inv := ![1, 0, 3, 2, 5, 4]
  invol := by intro x; revert x; decide

/-- **Trust check: the melon is 1PI.** -/
theorem melon_isOnePI : IsOnePI melon := by decide

/-- **Trust check: the barbell is connected but not 1PI** (cutting its middle edge disconnects it). -/
theorem barbell_isConnected_not_isOnePI : IsConnected barbell ∧ ¬ IsOnePI barbell := by decide

end Lightlike.FieldTheory.GraphAlg
