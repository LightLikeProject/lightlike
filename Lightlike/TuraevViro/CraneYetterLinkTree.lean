import Lightlike.PonzanoRegge.SphereRecognition

/-!
# The dual graph of a triangulated 2-sphere is connected

Two triangles of a surface are adjacent in the dual graph when they share an edge (`DualAdj`). On a triangulated
2-sphere (`IsSurfaceSphere`: connected vertex links, connected 1-skeleton) the triangles around one vertex are
connected through triangles around that vertex (`dual_conn_star`), and a path in the 1-skeleton carries this across,
so any two triangles are connected (`IsSurfaceSphere.dualConn`). The dual rank of a triangle is its distance from a
root triangle (`dualRank`), and every other triangle has a dual parent, adjacent to it and of smaller rank
(`dualParent_spec`): a rooted dual tree of an edge link.
-/

open Finset

namespace Lightlike.PR

variable {V : Type*} [DecidableEq V]

/-- Two triangles of a surface are **adjacent in the dual graph** when they are distinct and share an edge. -/
def DualAdj (L : Finset (Finset V)) (τ ρ : Finset V) : Prop := τ ∈ L ∧ ρ ∈ L ∧ τ ≠ ρ ∧ 2 ≤ #(τ ∩ ρ)

/-- Two triangles sharing two distinct vertices are equal or adjacent. -/
lemma dual_of_two {L : Finset (Finset V)} {τ ρ : Finset V} (hτ : τ ∈ L) (hρ : ρ ∈ L)
    {x y : V} (hxy : x ≠ y) (hxτ : x ∈ τ) (hyτ : y ∈ τ) (hxρ : x ∈ ρ) (hyρ : y ∈ ρ) :
    Relation.ReflTransGen (DualAdj L) τ ρ := by
  by_cases he : τ = ρ
  · rw [he]
  · refine Relation.ReflTransGen.single ⟨hτ, hρ, he, ?_⟩
    have : ({x, y} : Finset V) ⊆ τ ∩ ρ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.2 ⟨hxτ, hxρ⟩
      · exact Finset.mem_inter.2 ⟨hyτ, hyρ⟩
    have h2 := Finset.card_le_card this
    rw [Finset.card_pair hxy] at h2
    exact h2

/-- A triangle through a vertex `v` is `v` with an edge of the link of `v`. -/
lemma exists_link_edge {L : Finset (Finset V)} (hcard : ∀ τ ∈ L, #τ = 3) {τ : Finset V} (hτ : τ ∈ L) {v : V}
    (hv : v ∈ τ) : ∃ a b, a ≠ b ∧ v ≠ a ∧ v ≠ b ∧ τ = {v, a, b} := by
  have h3 := hcard τ hτ
  have h2 : #(τ.erase v) = 2 := by rw [Finset.card_erase_of_mem hv, h3]
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h2
  have ha : a ∈ τ.erase v := by rw [he]; simp
  have hb : b ∈ τ.erase v := by rw [he]; simp
  refine ⟨a, b, hab, fun h => (Finset.mem_erase.1 ha).1 h.symm, fun h => (Finset.mem_erase.1 hb).1 h.symm, ?_⟩
  rw [← Finset.insert_erase hv, he]

/-- **The triangles around a vertex are dual-connected** through triangles around it, when its link is connected. -/
lemma dual_conn_star {L : Finset (Finset V)} (hcard : ∀ τ ∈ L, #τ = 3) {v : V} (hlk : IsConnEdges (lk2 L v))
    {τ ρ : Finset V} (hτ : τ ∈ L) (hρ : ρ ∈ L) (hvτ : v ∈ τ) (hvρ : v ∈ ρ) :
    Relation.ReflTransGen (DualAdj L) τ ρ := by
  obtain ⟨a, b, hab, hva, hvb, rfl⟩ := exists_link_edge hcard hτ hvτ
  obtain ⟨c, d, hcd, hvc, hvd, rfl⟩ := exists_link_edge hcard hρ hvρ
  have hlink : ∀ {x y : V}, x ≠ y → v ≠ x → v ≠ y → ({v, x, y} : Finset V) ∈ L → ({x, y} : Finset V) ∈ lk2 L v := by
    intro x y hxy hvx hvy hm
    rw [mem_lk2]
    refine ⟨by simp [hvx, hvy], hm⟩
  have ha : a ∈ verts2 (lk2 L v) := mem_verts2.2 ⟨{a, b}, hlink hab hva hvb hτ, by simp⟩
  have hc : c ∈ verts2 (lk2 L v) := mem_verts2.2 ⟨{c, d}, hlink hcd hvc hvd hρ, by simp⟩
  -- every triangle through `v` and a link vertex reachable from `a` is reachable from `{v, a, b}`
  have key : ∀ w, Relation.ReflTransGen (fun p q => ({p, q} : Finset V) ∈ lk2 L v) a w →
      ∀ σ ∈ L, v ∈ σ → w ∈ σ → v ≠ w → Relation.ReflTransGen (DualAdj L) {v, a, b} σ := by
    intro w hw
    induction hw with
    | refl =>
      intro σ hσ hvσ haσ hvw
      exact dual_of_two hτ hσ hvw (by simp) (by simp) hvσ haσ
    | @tail w w' _ hww' ih =>
      intro σ hσ hvσ hw'σ hvw'
      rw [mem_lk2] at hww'
      obtain ⟨hvnot, hmem⟩ := hww'
      have hvw : v ≠ w := fun h => hvnot (by simp [h])
      have hvw2 : v ≠ w' := hvw'
      have h0 := ih _ hmem (by simp) (by simp) hvw
      exact h0.trans (dual_of_two hmem hσ hvw2 (by simp) (by simp) hvσ hw'σ)
  exact key c (hlk a ha c hc) _ hρ (by simp) (by simp) hvc

/-- **The dual graph of a triangulated 2-sphere is connected.** -/
theorem IsSurfaceSphere.dualConn {L : Finset (Finset V)} (hL : IsSurfaceSphere L) {τ ρ : Finset V} (hτ : τ ∈ L)
    (hρ : ρ ∈ L) : Relation.ReflTransGen (DualAdj L) τ ρ := by
  obtain ⟨a, haτ⟩ : τ.Nonempty := Finset.card_pos.1 (by rw [hL.card τ hτ]; omega)
  obtain ⟨c, hcρ⟩ : ρ.Nonempty := Finset.card_pos.1 (by rw [hL.card ρ hρ]; omega)
  have ha : a ∈ verts2 L := mem_verts2.2 ⟨τ, hτ, haτ⟩
  have hc : c ∈ verts2 L := mem_verts2.2 ⟨ρ, hρ, hcρ⟩
  have key : ∀ w, Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ edges2 L) a w → w ∈ verts2 L →
      ∀ σ ∈ L, w ∈ σ → Relation.ReflTransGen (DualAdj L) τ σ := by
    intro w hw
    induction hw with
    | refl =>
      intro _ σ hσ haσ
      exact dual_conn_star hL.card (hL.link a ha) hτ hσ haτ haσ
    | @tail w w' _ hww' ih =>
      intro hw' σ hσ hw'σ
      obtain ⟨σ₀, hσ₀, hsub, -⟩ := mem_edges2.1 hww'
      have hwσ₀ : w ∈ σ₀ := hsub (by simp)
      have hw'σ₀ : w' ∈ σ₀ := hsub (by simp)
      have hw : w ∈ verts2 L := mem_verts2.2 ⟨σ₀, hσ₀, hwσ₀⟩
      exact (ih hw σ₀ hσ₀ hwσ₀).trans (dual_conn_star hL.card (hL.link w' hw') hσ₀ hσ hw'σ₀ hw'σ)
  exact key c (hL.connected a ha c hc) hc ρ hρ hcρ

/-- A dual path of length `n` from `a` to `b`. -/
def DualPath (L : Finset (Finset V)) : ℕ → Finset V → Finset V → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, DualPath L n a c ∧ DualAdj L c b

/-- Dual connection gives a dual path of some length. -/
lemma exists_dualPath {L : Finset (Finset V)} {a b : Finset V} (h : Relation.ReflTransGen (DualAdj L) a b) :
    ∃ n, DualPath L n a b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, _, hn, hbc⟩

open Classical in
/-- **The dual rank of a triangle**: its distance from the root triangle in the dual graph. -/
noncomputable def dualRank (L : Finset (Finset V)) (root τ : Finset V) : ℕ :=
  if h : ∃ n, DualPath L n root τ then Nat.find h else 0

open Classical in
/-- **The dual parent of a triangle**: the triangle before it on a shortest dual path from the root. -/
noncomputable def dualParent (L : Finset (Finset V)) (root τ : Finset V) : Finset V :=
  if h : ∃ c, DualPath L (dualRank L root τ - 1) root c ∧ DualAdj L c τ then Classical.choose h else τ

/-- On a triangulated 2-sphere every triangle other than the root has a dual parent: adjacent to it, of smaller dual
rank. -/
theorem dualParent_spec {L : Finset (Finset V)} (hL : IsSurfaceSphere L) {root τ : Finset V} (hr : root ∈ L)
    (hτ : τ ∈ L) (hne : τ ≠ root) :
    DualAdj L (dualParent L root τ) τ ∧ dualRank L root (dualParent L root τ) < dualRank L root τ := by
  classical
  have hex : ∃ n, DualPath L n root τ := exists_dualPath (hL.dualConn hr hτ)
  have hk : dualRank L root τ = Nat.find hex := by simp only [dualRank, hex, ↓reduceDIte]
  have hp := Nat.find_spec hex
  obtain ⟨k, hk1⟩ : ∃ k, Nat.find hex = k + 1 := by
    rcases h0 : Nat.find hex with _ | k
    · rw [h0] at hp; exact absurd hp.symm hne
    · exact ⟨k, rfl⟩
  rw [hk1] at hp
  obtain ⟨c, hc, hcτ⟩ := hp
  have hpar : ∃ c, DualPath L (dualRank L root τ - 1) root c ∧ DualAdj L c τ := by
    rw [hk, hk1]; exact ⟨c, hc, hcτ⟩
  have hspec := Classical.choose_spec hpar
  have heq : dualParent L root τ = Classical.choose hpar := by simp only [dualParent, hpar, ↓reduceDIte]
  rw [heq]
  refine ⟨hspec.2, ?_⟩
  have hex' : ∃ n, DualPath L n root (Classical.choose hpar) := ⟨_, hspec.1⟩
  have hk2 : dualRank L root (Classical.choose hpar) = Nat.find hex' := by
    unfold dualRank
    exact dite_eq_left_of_eq_true (eq_true hex')
  have : dualRank L root (Classical.choose hpar) ≤ dualRank L root τ - 1 := by
    rw [hk2]; exact Nat.find_min' hex' hspec.1
  omega

end Lightlike.PR
