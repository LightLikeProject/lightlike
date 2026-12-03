import Lightlike.TuraevViro.CraneYetterStarTree
import Lightlike.TuraevViro.CraneYetterEdgeLink
import Lightlike.TuraevViro.CraneYetterLinkTree

/-!
# The rooted tree of an edge star from its link

The 4-simplices of the star of an edge `ab` are the triangles of its link with `a` and `b` added (`edgeLink`), and two
of them share a tetrahedron exactly when their link triangles share an edge. So the rooted dual tree of the link
(`PR.dualParent_spec`, a triangulated 2-sphere) lifts to a rooted tree of the star in the form the glued family of an
edge star consumes (`edgeStarTree`: a root, a parent sharing a tetrahedron, a rank smaller at the parent). Every
tetrahedron lies in at most two 4-simplices of the star, because every edge of the link lies in exactly two of its
triangles (`edgeStar_pm`).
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

/-- **Every tetrahedron lies in at most two 4-simplices of the star of an edge** whose link is a triangulated 2-sphere:
two distinct 4-simplices of the star through a tetrahedron meet exactly in it, so it contains the edge and the rest of
it is an edge of the link, and every edge of the link lies in exactly two of its triangles. -/
theorem edgeStar_pm (K : Complex4 V) {a b : V} (hab : a ≠ b) (hL : IsSurfaceSphere (edgeLink K a b)) :
    ∀ t : Finset V, ∀ x ∈ K.simps.filter (fun s => a ∈ s ∧ b ∈ s), ∀ y ∈ K.simps.filter (fun s => a ∈ s ∧ b ∈ s),
      ∀ z ∈ K.simps.filter (fun s => a ∈ s ∧ b ∈ s), t ⊆ x → t ⊆ y → t ⊆ z → #t = 4 → x = y ∨ x = z ∨ y = z := by
  intro t x hx y hy z hz htx hty htz ht
  by_contra hall
  push Not at hall
  obtain ⟨hxy, hxz, hyz⟩ := hall
  obtain ⟨hxK, hax, hbx⟩ := Finset.mem_filter.1 hx
  obtain ⟨hyK, hay, hby⟩ := Finset.mem_filter.1 hy
  obtain ⟨hzK, -, -⟩ := Finset.mem_filter.1 hz
  -- the two ends of the edge lie in the tetrahedron
  have hxy_eq : x ∩ y = t := by
    symm
    refine Finset.eq_of_subset_of_card_le (Finset.subset_inter htx hty) ?_
    by_contra hc
    have h5 : #(x ∩ y) = 5 := le_antisymm ((Finset.card_le_card Finset.inter_subset_left).trans
      (K.card_eq x hxK).le) (by omega)
    have e1 : x ∩ y = x := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h5, K.card_eq x hxK])
    have e2 : x ∩ y = y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h5, K.card_eq y hyK])
    exact hxy (e1.symm.trans e2)
  have hat : a ∈ t := by rw [← hxy_eq]; exact Finset.mem_inter.2 ⟨hax, hay⟩
  have hbt : b ∈ t := by rw [← hxy_eq]; exact Finset.mem_inter.2 ⟨hbx, hby⟩
  -- the rest of the tetrahedron is an edge of the link, in three distinct link triangles
  set e := downLink a b t with hedef
  have he2 : #e = 2 := by
    rw [hedef, downLink, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hab, hbt⟩),
      Finset.card_erase_of_mem hat, ht]
  have hsub : ∀ w, t ⊆ w → e ⊆ downLink a b w := by
    intro w htw u hu
    simp only [hedef, downLink, Finset.mem_erase] at hu ⊢
    exact ⟨hu.1, hu.2.1, htw hu.2.2⟩
  have hmem : ∀ w ∈ K.simps.filter (fun s => a ∈ s ∧ b ∈ s), downLink a b w ∈ edgeLink K a b := fun w hw =>
    ((mem_edgeLink_iff hab).1 hw).1
  have hinj : ∀ w ∈ K.simps.filter (fun s => a ∈ s ∧ b ∈ s), ∀ w' ∈ K.simps.filter (fun s => a ∈ s ∧ b ∈ s),
      downLink a b w = downLink a b w' → w = w' := by
    intro w hw w' hw' h
    obtain ⟨-, haw, hbw⟩ := Finset.mem_filter.1 hw
    obtain ⟨-, haw', hbw'⟩ := Finset.mem_filter.1 hw'
    rw [← upLink_downLink hab haw hbw, ← upLink_downLink hab haw' hbw', h]
  have hedge : e ∈ edges2 (edgeLink K a b) := mem_edges2.2 ⟨_, hmem x hx, hsub x htx, he2⟩
  have hclosed := hL.closed e hedge
  have h3 : ({downLink a b x, downLink a b y, downLink a b z} : Finset (Finset V)) ⊆
      (edgeLink K a b).filter (e ⊆ ·) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_filter.2 ⟨hmem x hx, hsub x htx⟩
    · exact Finset.mem_filter.2 ⟨hmem y hy, hsub y hty⟩
    · exact Finset.mem_filter.2 ⟨hmem z hz, hsub z htz⟩
  have hc3 : #({downLink a b x, downLink a b y, downLink a b z} : Finset (Finset V)) = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun h => hyz (hinj y hy z hz h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hxy (hinj x hx y hy h), fun h => hxz (hinj x hx z hz h)⟩
  have := Finset.card_le_card h3
  omega

end Lightlike.TV
