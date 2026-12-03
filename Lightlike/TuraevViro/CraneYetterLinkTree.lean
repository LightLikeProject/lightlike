import Lightlike.PonzanoRegge.SphereRecognition
import Lightlike.PonzanoRegge.SphereHomology

/-!
# The dual graph of a triangulated 2-sphere is connected

Two triangles of a surface are adjacent in the dual graph when they share an edge (`DualAdj`). On a triangulated
2-sphere (`IsSurfaceSphere`: connected vertex links, connected 1-skeleton) the triangles around one vertex are
connected through triangles around that vertex (`dual_conn_star`), and a path in the 1-skeleton carries this across,
so any two triangles are connected (`IsSurfaceSphere.dualConn`). The dual rank of a triangle is its distance from a
root triangle (`dualRank`), and every other triangle has a dual parent, adjacent to it and of smaller rank
(`dualParent_spec`): a rooted dual tree of an edge link. Its complement in the 1-skeleton, the cotree, carries no
mod-2 cycle (`cotree_cycle_zero`, from `H₁ = 0`) and connects all vertices (`cotree_connected`): the tree–cotree duality
of a 2-sphere.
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

/-- A triangle and its dual parent share exactly one edge. -/
lemma card_inter_dualParent {L : Finset (Finset V)} (hL : IsSurfaceSphere L) {root τ : Finset V} (hr : root ∈ L)
    (hτ : τ ∈ L) (hne : τ ≠ root) : #(τ ∩ dualParent L root τ) = 2 := by
  obtain ⟨hp, -, hne', h2⟩ := (dualParent_spec hL hr hτ hne).1
  have h2' : 2 ≤ #(τ ∩ dualParent L root τ) := by rw [Finset.inter_comm]; exact h2
  by_contra hc
  have h3 : #(τ ∩ dualParent L root τ) = 3 := le_antisymm ((Finset.card_le_card Finset.inter_subset_left).trans
    (hL.card τ hτ).le) (by omega)
  have e1 : τ ∩ dualParent L root τ = τ :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3, hL.card τ hτ])
  have e2 : τ ∩ dualParent L root τ = dualParent L root τ :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h3, hL.card _ hp])
  exact hne' (e2.symm.trans e1)

/-- The edge a triangle shares with its dual parent is an edge of the surface. -/
lemma treeEdge_mem {L : Finset (Finset V)} (hL : IsSurfaceSphere L) {root τ : Finset V} (hr : root ∈ L)
    (hτ : τ ∈ L) (hne : τ ≠ root) : τ ∩ dualParent L root τ ∈ edges2 L :=
  mem_edges2.2 ⟨τ, hτ, Finset.inter_subset_left, card_inter_dualParent hL hr hτ hne⟩

section cotree

variable {K : Type*} [Field K] [CharP K 2]

/-- **The cotree carries no cycle** (tree–cotree duality, mod 2): a 1-cycle of a triangulated 2-sphere vanishing on the
edges of the rooted dual tree vanishes. It is the boundary of a 2-chain (`IsSurfaceSphere.exists_bd2_eq`), which is
constant across every tree edge, hence constant, and a constant 2-chain has no boundary. -/
theorem cotree_cycle_zero {L : Finset (Finset V)} (hL : IsSurfaceSphere L) {root : Finset V} (hr : root ∈ L)
    {c : edges2 L → K} (hc : bd1 K L c = 0)
    (htree : ∀ τ (hτ : τ ∈ L) (hne : τ ≠ root), c ⟨τ ∩ dualParent L root τ, treeEdge_mem hL hr hτ hne⟩ = 0) :
    c = 0 := by
  obtain ⟨σ, hσ⟩ := hL.exists_bd2_eq hc
  -- the 2-chain is constant: equal to its value at the root
  have hconst : ∀ k, ∀ τ (hτ : τ ∈ L), dualRank L root τ = k → σ ⟨τ, hτ⟩ = σ ⟨root, hr⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro τ hτ hk
      by_cases hne : τ = root
      · subst hne; rfl
      · have hspec := dualParent_spec hL hr hτ hne
        have hp := hspec.1.1
        have he := treeEdge_mem hL hr hτ hne
        have h0 : bd2 K L σ ⟨_, he⟩ = 0 := by rw [hσ]; exact htree τ hτ hne
        rw [eq_of_bd2_eq_zero hL.closed h0 (τ := ⟨τ, hτ⟩) (τ' := ⟨_, hp⟩) Finset.inter_subset_left
          Finset.inter_subset_right]
        exact ih _ (hk ▸ hspec.2) _ hp rfl
  funext e
  rw [← hσ, bd2_apply]
  obtain ⟨t₁, ht₁, t₂, ht₂, hne, hf⟩ := two_tris hL.closed e.2
  rw [sum_filter_univ_coe (fun τ => (e : Finset V) ⊆ τ), hf, Finset.sum_pair hne]
  simp only [Pi.zero_apply]
  rw [show extFn σ t₁ = σ ⟨root, hr⟩ by simp only [extFn, ht₁, ↓reduceDIte]; exact hconst _ _ ht₁ rfl,
    show extFn σ t₂ = σ ⟨root, hr⟩ by simp only [extFn, ht₂, ↓reduceDIte]; exact hconst _ _ ht₂ rfl]
  exact CharTwo.add_self_eq_zero _

end cotree

/-- An edge of the cotree: an edge of the surface that is not the edge of a triangle with its dual parent. -/
def IsCotree (L : Finset (Finset V)) (root e : Finset V) : Prop :=
  e ∈ edges2 L ∧ ∀ τ ∈ L, τ ≠ root → e ≠ τ ∩ dualParent L root τ

/-- **The cotree spans the surface and is connected** (tree–cotree duality): any two vertices of a triangulated
2-sphere are joined by a path of cotree edges. The cut of a cotree component consists of tree edges, and the deepest
triangle whose tree edge is cut has a second cut edge, the tree edge of a deeper child. -/
theorem cotree_connected {L : Finset (Finset V)} (hL : IsSurfaceSphere L) {root : Finset V} (hr : root ∈ L)
    {u w : V} (hu : u ∈ verts2 L) (hw : w ∈ verts2 L) :
    Relation.ReflTransGen (fun x y => IsCotree L root {x, y}) u w := by
  classical
  set R : V → Prop := fun x => Relation.ReflTransGen (fun x y => IsCotree L root {x, y}) u x with hR
  -- an edge of the surface leaving `R` is a tree edge
  have hcut : ∀ x y, R x → ¬ R y → ({x, y} : Finset V) ∈ edges2 L →
      ∃ τ ∈ L, τ ≠ root ∧ ({x, y} : Finset V) = τ ∩ dualParent L root τ := by
    intro x y hx hy he
    by_contra hno
    push Not at hno
    exact hy (hx.tail ⟨he, fun τ hτ hne => hno τ hτ hne⟩)
  by_contra hnot
  -- the triangles whose tree edge leaves `R`
  set C := L.filter (fun τ => τ ≠ root ∧ ∃ x y, R x ∧ ¬ R y ∧ τ ∩ dualParent L root τ = {x, y}) with hC
  have hCne : C.Nonempty := by
    -- a path in the 1-skeleton from `u` to `w` leaves `R` somewhere
    have hpath := hL.connected u hu w hw
    have key : ∀ z, Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ edges2 L) u z → ¬ R z → C.Nonempty := by
      intro z hz
      induction hz with
      | refl => intro h; exact absurd Relation.ReflTransGen.refl h
      | @tail y z _ hyz ih =>
        intro hzR
        by_cases hyR : R y
        · obtain ⟨τ, hτ, hne, he⟩ := hcut y z hyR hzR hyz
          exact ⟨τ, Finset.mem_filter.2 ⟨hτ, hne, y, z, hyR, hzR, he.symm⟩⟩
        · exact ih hyR
    exact key w hpath hnot
  obtain ⟨τ₀, hτ₀C, hmax⟩ := Finset.exists_max_image C (dualRank L root) hCne
  obtain ⟨hτ₀, hne₀, x, y, hx, hy, he₀⟩ := Finset.mem_filter.1 hτ₀C
  have hxy : x ≠ y := by rintro rfl; exact hy hx
  -- the third vertex of `τ₀` gives a second edge of `τ₀` leaving `R`
  have hxτ : x ∈ τ₀ := by
    have : x ∈ τ₀ ∩ dualParent L root τ₀ := by rw [he₀]; simp
    exact (Finset.mem_inter.1 this).1
  have hyτ : y ∈ τ₀ := by
    have : y ∈ τ₀ ∩ dualParent L root τ₀ := by rw [he₀]; simp
    exact (Finset.mem_inter.1 this).1
  obtain ⟨z, hzτ, hzx, hzy⟩ : ∃ z ∈ τ₀, z ≠ x ∧ z ≠ y := by
    by_contra hall
    push Not at hall
    have : τ₀ ⊆ {x, y} := fun t ht => by
      by_cases h1 : t = x
      · simp [h1]
      · simp [hall t ht h1]
    have := Finset.card_le_card this
    rw [hL.card τ₀ hτ₀, Finset.card_pair hxy] at this
    omega
  obtain ⟨p, q, hp, hq, hpq_sub, hpq_ne⟩ : ∃ p q, R p ∧ ¬ R q ∧ ({p, q} : Finset V) ⊆ τ₀ ∧
      ({p, q} : Finset V) ≠ {x, y} := by
    by_cases hzR : R z
    · refine ⟨z, y, hzR, hy, ?_, ?_⟩
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
      · intro h
        have : z ∈ ({x, y} : Finset V) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h1 | h1 <;> contradiction
    · refine ⟨x, z, hx, hzR, ?_, ?_⟩
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
      · intro h
        have : z ∈ ({x, y} : Finset V) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h1 | h1 <;> contradiction
  have hpq : p ≠ q := by rintro rfl; exact hq hp
  have hedge : ({p, q} : Finset V) ∈ edges2 L := mem_edges2.2 ⟨τ₀, hτ₀, hpq_sub, Finset.card_pair hpq⟩
  obtain ⟨σ, hσ, hσne, hσe⟩ := hcut p q hp hq hedge
  have hspec := dualParent_spec hL hr hσ hσne
  -- `σ` and its parent are the two triangles of the edge; `σ ≠ τ₀`, so its parent is `τ₀`
  obtain ⟨t₁, ht₁, t₂, ht₂, ht12, hf⟩ := two_tris hL.closed hedge
  have hin : ∀ t ∈ L, ({p, q} : Finset V) ⊆ t → t = t₁ ∨ t = t₂ := fun t ht hs => by
    have : t ∈ L.filter (({p, q} : Finset V) ⊆ ·) := Finset.mem_filter.2 ⟨ht, hs⟩
    rw [hf] at this; simpa using this
  have hσ_sub : ({p, q} : Finset V) ⊆ σ := by rw [hσe]; exact Finset.inter_subset_left
  have hp_sub : ({p, q} : Finset V) ⊆ dualParent L root σ := by rw [hσe]; exact Finset.inter_subset_right
  have hστ : σ ≠ τ₀ := by
    rintro rfl
    exact hpq_ne (hσe.trans he₀)
  have hpar : dualParent L root σ = τ₀ := by
    have hpσ : dualParent L root σ ≠ σ := hspec.1.2.2.1
    rcases hin σ hσ hσ_sub with h1 | h1 <;> rcases hin _ hspec.1.1 hp_sub with h2 | h2 <;>
      rcases hin τ₀ hτ₀ hpq_sub with h3 | h3
    all_goals first
      | exact absurd (h2.trans h1.symm) hpσ
      | exact absurd (h1.trans h3.symm) hστ
      | exact h2.trans h3.symm
  have hσC : σ ∈ C := Finset.mem_filter.2 ⟨hσ, hσne, p, q, hp, hq, hσe.symm⟩
  have := hmax σ hσC
  have := hspec.2
  rw [hpar] at this
  omega

end Lightlike.PR
