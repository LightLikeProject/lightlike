import Lightlike.TuraevViro.CraneYetterStarTree
import Lightlike.TuraevViro.CraneYetterEdgeLink
import Lightlike.TuraevViro.CraneYetterLinkTree

/-!
# The rooted tree of an edge star from its link

The 4-simplices of the star of an edge `ab` are the triangles of its link with `a` and `b` added (`edgeLink`), and two
of them share a tetrahedron exactly when their link triangles share an edge. So the rooted dual tree of the link
(`PR.dualParent_spec`, a triangulated 2-sphere) lifts to a rooted tree of the star in the form the glued family of an
edge star consumes (`edgeStarTree`: a root, a parent sharing a tetrahedron, a rank smaller at the parent).
-/

open Finset Lightlike.FourD Lightlike.PR

namespace Lightlike.TV

variable {V : Type*} [LinearOrder V]

/-- The 4-simplex of a link triangle: the triangle with the two ends of the edge added. -/
def upLink (a b : V) (τ : Finset V) : Finset V := insert a (insert b τ)

/-- The link triangle of a 4-simplex of the star: the 4-simplex without the two ends of the edge. -/
def downLink (a b : V) (s : Finset V) : Finset V := (s.erase a).erase b

/-- A 4-simplex of the star is the 4-simplex of its link triangle. -/
lemma upLink_downLink {a b : V} (hab : a ≠ b) {s : Finset V} (ha : a ∈ s) (hb : b ∈ s) :
    upLink a b (downLink a b s) = s := by
  unfold upLink downLink
  rw [Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩), Finset.insert_erase ha]

/-- A link triangle avoids the two ends of the edge. -/
lemma notMem_of_mem_edgeLink {K : Complex4 V} {a b : V} {τ : Finset V} (hτ : τ ∈ edgeLink K a b) :
    a ∉ τ ∧ b ∉ τ := by
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hτ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).1 rfl
  · exact (Finset.mem_erase.1 h).1 rfl

/-- A link triangle is the link triangle of its 4-simplex. -/
lemma downLink_upLink {K : Complex4 V} {a b : V} {τ : Finset V} (hτ : τ ∈ edgeLink K a b) :
    downLink a b (upLink a b τ) = τ := by
  obtain ⟨ha, hb⟩ := notMem_of_mem_edgeLink hτ
  unfold upLink downLink
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨hxb, hxa, rfl | rfl | h⟩
    · exact absurd rfl hxa
    · exact absurd rfl hxb
    · exact h
  · intro h
    exact ⟨fun e => hb (e ▸ h), fun e => ha (e ▸ h), Or.inr (Or.inr h)⟩

/-- The 4-simplices of the star are those containing both ends whose link triangle is in the link. -/
lemma mem_edgeLink_iff {K : Complex4 V} {a b : V} (hab : a ≠ b) {s : Finset V} :
    s ∈ K.simps.filter (fun s => a ∈ s ∧ b ∈ s) ↔ downLink a b s ∈ edgeLink K a b ∧ a ∈ s ∧ b ∈ s := by
  constructor
  · intro hs
    obtain ⟨hs, ha, hb⟩ := Finset.mem_filter.1 hs
    exact ⟨Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨hs, ha, hb⟩, rfl⟩, ha, hb⟩
  · rintro ⟨hτ, ha, hb⟩
    obtain ⟨s', hs', he⟩ := Finset.mem_image.1 hτ
    obtain ⟨hs'K, ha', hb'⟩ := Finset.mem_filter.1 hs'
    have : s' = s := by
      rw [← upLink_downLink hab ha' hb', ← upLink_downLink hab ha hb]
      exact congrArg _ he
    rw [← this]
    exact Finset.mem_filter.2 ⟨hs'K, ha', hb'⟩

/-- The 4-simplex of a link triangle is in the star. -/
lemma upLink_mem {K : Complex4 V} {a b : V} (hab : a ≠ b) {τ : Finset V} (hτ : τ ∈ edgeLink K a b) :
    upLink a b τ ∈ K.simps.filter (fun s => a ∈ s ∧ b ∈ s) := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hτ
  obtain ⟨-, ha, hb⟩ := Finset.mem_filter.1 hs
  show upLink a b (downLink a b s) ∈ _
  rw [upLink_downLink hab ha hb]
  exact hs

/-- Two 4-simplices of the star whose link triangles share an edge share a tetrahedron. -/
lemma card_upLink_inter {K : Complex4 V} {a b : V} (hab : a ≠ b) (hL : IsSurfaceSphere (edgeLink K a b))
    {τ ρ : Finset V} (h : DualAdj (edgeLink K a b) τ ρ) : #(upLink a b τ ∩ upLink a b ρ) = 4 := by
  obtain ⟨hτ, hρ, hne, h2⟩ := h
  obtain ⟨haτ, hbτ⟩ := notMem_of_mem_edgeLink hτ
  obtain ⟨haρ, hbρ⟩ := notMem_of_mem_edgeLink hρ
  have hi : upLink a b τ ∩ upLink a b ρ = insert a (insert b (τ ∩ ρ)) := by
    unfold upLink
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    tauto
  have hle : #(τ ∩ ρ) ≤ 2 := by
    by_contra hc
    have h3 : #(τ ∩ ρ) = 3 := le_antisymm ((Finset.card_le_card Finset.inter_subset_left).trans
      (hL.card τ hτ).le) (by omega)
    have e1 : τ ∩ ρ = τ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3, hL.card τ hτ])
    have e2 : τ ∩ ρ = ρ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h3, hL.card ρ hρ])
    exact hne (e1.symm.trans e2)
  rw [hi, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
  · omega
  · simp only [Finset.mem_inter]; tauto
  · simp only [Finset.mem_insert, Finset.mem_inter]; tauto

/-- **The rooted tree of an edge star**, from the rooted dual tree of its link (a triangulated 2-sphere) at a root
triangle: the parent of a 4-simplex is the 4-simplex of the dual parent of its link triangle, and its rank is the dual
rank. -/
noncomputable def edgeStarTree (K : Complex4 V) {a b : V} (hab : a ≠ b) (hL : IsSurfaceSphere (edgeLink K a b))
    {root : Finset V} (hroot : root ∈ edgeLink K a b) : StarTree (K.simps.filter (fun s => a ∈ s ∧ b ∈ s)) where
  root := upLink a b root
  parent s := upLink a b (dualParent (edgeLink K a b) root (downLink a b s))
  rank s := dualRank (edgeLink K a b) root (downLink a b s)
  root_mem := upLink_mem hab hroot
  parent_mem s hs hr := by
    obtain ⟨hτ, ha, hb⟩ := (mem_edgeLink_iff hab).1 hs
    have hne : downLink a b s ≠ root := fun e => hr (by rw [← upLink_downLink hab ha hb, e])
    exact upLink_mem hab (dualParent_spec hL hroot hτ hne).1.1
  parent_tet s hs hr := by
    obtain ⟨hτ, ha, hb⟩ := (mem_edgeLink_iff hab).1 hs
    have hne : downLink a b s ≠ root := fun e => hr (by rw [← upLink_downLink hab ha hb, e])
    have hadj := (dualParent_spec hL hroot hτ hne).1
    have hsym : DualAdj (edgeLink K a b) (downLink a b s) (dualParent (edgeLink K a b) root (downLink a b s)) :=
      ⟨hadj.2.1, hadj.1, Ne.symm hadj.2.2.1, by rw [Finset.inter_comm]; exact hadj.2.2.2⟩
    have := card_upLink_inter hab hL hsym
    rwa [upLink_downLink hab ha hb] at this
  rank_lt s hs hr := by
    obtain ⟨hτ, ha, hb⟩ := (mem_edgeLink_iff hab).1 hs
    have hne : downLink a b s ≠ root := fun e => hr (by rw [← upLink_downLink hab ha hb, e])
    have hspec := dualParent_spec hL hroot hτ hne
    rw [downLink_upLink hspec.1.1]
    exact hspec.2

end Lightlike.TV
