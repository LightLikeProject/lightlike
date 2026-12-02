import Lightlike.PL.Cycle
import Mathlib.Combinatorics.Pigeonhole

/-!
# A finite connected 2-regular graph is a cycle

Let `G` be a cycle graph (`CycleGraph`, `Lightlike/PL/Cycle.lean`): a non-empty finite set of 2-element edges, every
vertex in exactly two edges, any two vertices joined by a path. Then its vertices are `c 0, …, c (m + 2)`, all
different, with `c (m + 3) = c 0`, and its edges are exactly the pairs `{c i, c (i + 1)}`
(`CycleGraph.exists_enum`). `CycleGraph.isSphere1` shows the same graphs are combinatorial 1-spheres; this file gives
the explicit cyclic order. This is the form of the link cycle of an edge in
`Lightlike/PonzanoRegge/TriangulationIndependence/StellarEdge.lean` (`EdgeData`).

The proof walks along the graph without turning back: from `c k` it goes to the neighbour other than `c (k - 1)`.
The first repeated vertex is the starting one, since any other would have three different neighbours; the cycle has
at least three vertices (an edge has two different ends, and the walk does not turn back), and by connectedness it
passes through every vertex, so by 2-regularity it uses every edge.
-/

open Finset Lightlike.PR

namespace Lightlike.PL

variable {V : Type*} [DecidableEq V]

namespace CycleGraph

/-- The neighbours of `v`. -/
def nbr (G : Finset (Finset V)) (v : V) : Finset V := (G.filter (v ∈ ·)).biUnion fun e => e.erase v

variable {G : Finset (Finset V)} (h : CycleGraph G)
include h

/-- Each edge has two ends, both vertices of the graph. -/
lemma edge (e : Finset V) (he : e ∈ G) : #e = 2 ∧ e ⊆ verts2 G :=
  ⟨h.tri e he, fun _ hv => mem_verts2.2 ⟨e, he, hv⟩⟩

/-- A cycle graph has a vertex. -/
lemma verts_nonempty : (verts2 G).Nonempty := by
  obtain ⟨e, he⟩ := h.nonempty
  obtain ⟨v, hv⟩ := card_pos.1 (by rw [h.tri e he]; norm_num : 0 < #e)
  exact ⟨v, mem_verts2.2 ⟨e, he, hv⟩⟩

lemma eq_pair {e : Finset V} (he : e ∈ G) {v : V} (hv : v ∈ e) : ∃ w, w ≠ v ∧ e = {v, w} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (h.edge e he).1
  rcases mem_insert.1 hv with rfl | hv
  · exact ⟨b, hab.symm, rfl⟩
  · rw [mem_singleton] at hv; subst hv; exact ⟨a, hab, pair_comm _ _⟩

lemma mem_nbr {v w : V} : w ∈ nbr G v ↔ w ≠ v ∧ ({v, w} : Finset V) ∈ G := by
  simp only [nbr, mem_biUnion, mem_filter, mem_erase]
  constructor
  · rintro ⟨e, ⟨he, hv⟩, hw, hwe⟩
    obtain ⟨u, hu, rfl⟩ := h.eq_pair he hv
    rcases mem_insert.1 hwe with rfl | hwe
    · exact absurd rfl hw
    · rw [mem_singleton] at hwe; subst hwe; exact ⟨hw, he⟩
  · rintro ⟨hw, he⟩
    exact ⟨_, ⟨he, mem_insert_self _ _⟩, hw, mem_insert_of_mem (mem_singleton_self _)⟩

lemma nbr_symm {v w : V} (hw : w ∈ nbr G v) : v ∈ nbr G w := by
  rw [h.mem_nbr] at hw ⊢; exact ⟨hw.1.symm, by rw [pair_comm]; exact hw.2⟩

lemma card_nbr {v : V} (hv : v ∈ (verts2 G)) : #(nbr G v) = 2 := by
  rw [← h.deg v hv]
  refine card_bij (fun w hw => ({v, w} : Finset V)) (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ he => ?_)
    (fun e he => ?_)
  · rw [h.mem_nbr] at hw; exact mem_filter.2 ⟨hw.2, mem_insert_self _ _⟩
  · rw [h.mem_nbr] at hw₁ hw₂
    have : w₁ ∈ ({v, w₂} : Finset V) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.1 this with h' | h'
    · exact absurd h' hw₁.1
    · exact mem_singleton.1 h'
  · obtain ⟨he, hv⟩ := mem_filter.1 he
    obtain ⟨w, hw, rfl⟩ := h.eq_pair he hv
    exact ⟨w, h.mem_nbr.2 ⟨hw, he⟩, rfl⟩

lemma nbr_subset {v : V} : nbr G v ⊆ (verts2 G) := by
  intro w hw
  rw [h.mem_nbr] at hw
  exact (h.edge _ hw.2).2 (mem_insert_of_mem (mem_singleton_self _))

/-- The neighbour of `cur` other than `prev`. -/
noncomputable def other (G : Finset (Finset V)) (cur prev : V) : V :=
  if hn : ((nbr G cur).erase prev).Nonempty then hn.choose else prev

lemma other_spec {cur prev : V} (hc : cur ∈ (verts2 G)) (hp : prev ∈ nbr G cur) :
    other G cur prev ∈ nbr G cur ∧ other G cur prev ≠ prev := by
  have hcard : #((nbr G cur).erase prev) = 1 := by rw [card_erase_of_mem hp, h.card_nbr hc]
  have hn : ((nbr G cur).erase prev).Nonempty := card_pos.1 (by rw [hcard]; norm_num)
  have := hn.choose_spec
  rw [other, dite_eq_left_of_eq_true (eq_true hn)]
  exact ⟨mem_of_mem_erase this, ne_of_mem_erase this⟩

/-- The walk from `v₀` through its neighbour `v₁`, never turning back: the pairs (current, next). -/
noncomputable def walk (G : Finset (Finset V)) (v₀ v₁ : V) : ℕ → V × V
  | 0 => (v₀, v₁)
  | k + 1 => ((walk G v₀ v₁ k).2, other G (walk G v₀ v₁ k).2 (walk G v₀ v₁ k).1)

lemma walk_spec {v₀ v₁ : V} (h₀ : v₀ ∈ (verts2 G)) (h₁ : v₁ ∈ nbr G v₀) (k : ℕ) :
    (walk G v₀ v₁ k).1 ∈ (verts2 G) ∧ (walk G v₀ v₁ k).2 ∈ nbr G (walk G v₀ v₁ k).1 := by
  induction k with
  | zero => exact ⟨h₀, h₁⟩
  | succ k ih =>
    have hS : (walk G v₀ v₁ k).2 ∈ (verts2 G) := h.nbr_subset ih.2
    exact ⟨hS, (h.other_spec hS (h.nbr_symm ih.2)).1⟩

/-- **A finite connected 2-regular graph is a cycle**: its vertices are `c 0, …, c (m + 2)`, all different, with
`c (m + 3) = c 0`, and its edges are exactly the pairs `{c i, c (i + 1)}`, `i < m + 3`. -/
theorem exists_enum : ∃ (m : ℕ) (c : ℕ → V), (∀ i < m + 3, ∀ j < m + 3, c i = c j → i = j) ∧
    c (m + 3) = c 0 ∧ (∀ i < m + 3, c i ∈ (verts2 G)) ∧ (∀ i < m + 3, ({c i, c (i + 1)} : Finset V) ∈ G) ∧
    (∀ e ∈ G, ∃ i < m + 3, e = {c i, c (i + 1)}) := by
  obtain ⟨v₀, h₀⟩ := h.verts_nonempty
  have hn0 : (nbr G v₀).Nonempty := card_pos.1 (by rw [h.card_nbr h₀]; norm_num)
  obtain ⟨v₁, h₁⟩ := hn0
  set c : ℕ → V := fun k => (walk G v₀ v₁ k).1
  have hcS : ∀ k, c k ∈ (verts2 G) := fun k => (h.walk_spec h₀ h₁ k).1
  have hnext : ∀ k, c (k + 1) ∈ nbr G (c k) := fun k => (h.walk_spec h₀ h₁ k).2
  have hnu : ∀ k, c (k + 2) ≠ c k := fun k =>
    (h.other_spec (hcS (k + 1)) (h.nbr_symm (hnext k))).2
  have hne1 : ∀ k, c (k + 1) ≠ c k := fun k => ((h.mem_nbr).1 (hnext k)).1
  clear_value c
  -- a first repetition
  have hex : ∃ j, ∃ i < j, c i = c j := by
    obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range (#(verts2 G) + 1)) (t := verts2 G) (f := c) (by simp) (fun k _ => hcS k)
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact ⟨j, i, h', he⟩
    · exact ⟨i, j, h', he.symm⟩
  classical
  set j := Nat.find hex with hjdef
  obtain ⟨i, hij, hci⟩ := Nat.find_spec hex
  rw [← hjdef] at hij hci
  have hinj : ∀ a < j, ∀ b < j, c a = c b → a = b := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact Nat.find_min hex hb ⟨a, h', hab⟩
    · exact Nat.find_min hex ha ⟨b, h', hab.symm⟩
  clear_value j
  -- the repeated vertex is the start
  have hi0 : i = 0 := by
    by_contra hi
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := Nat.exists_eq_succ_of_ne_zero hi
    have hj2 : i' + 2 < j := by
      by_contra h'
      have : j = i' + 2 := by omega
      exact hne1 (i' + 1) (by rw [← this, ← hci])
    obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hA : c i' ∈ nbr G (c (i' + 1)) := h.nbr_symm (hnext i')
    have hB : c (i' + 2) ∈ nbr G (c (i' + 1)) := hnext (i' + 1)
    have hC : c j' ∈ nbr G (c (i' + 1)) := by rw [hci, hj']; exact h.nbr_symm (hnext j')
    have hAB : c i' ≠ c (i' + 2) := (hnu i').symm
    have hAC : c i' ≠ c j' := fun e => by have := hinj i' (by omega) j' (by omega) e; omega
    have hBC : c (i' + 2) ≠ c j' := by
      intro e
      by_cases hk : i' + 2 = j'
      · have : c (i' + 1 + 2) = c (i' + 1) := by
          rw [show i' + 1 + 2 = j by omega, ← hci]
        exact hnu (i' + 1) this
      · have := hinj (i' + 2) (by omega) j' (by omega) e; omega
    have h3 : 3 ≤ #(nbr G (c (i' + 1))) := by
      have : ({c i', c (i' + 2), c j'} : Finset V) ⊆ nbr G (c (i' + 1)) := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      calc 3 = #({c i', c (i' + 2), c j'} : Finset V) := by
            rw [card_insert_of_notMem (by simp [hAB, hAC]), card_pair hBC]
        _ ≤ _ := card_le_card this
    rw [h.card_nbr (hcS _)] at h3; omega
  subst hi0
  have hj3 : 3 ≤ j := by
    by_contra h'
    rcases (show j = 1 ∨ j = 2 by omega) with h' | h'
    · rw [h'] at hci; exact hne1 0 hci.symm
    · rw [h'] at hci; exact hnu 0 hci.symm
  -- the cycle
  obtain ⟨m, hm⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
  -- the two neighbours of `c i` are `c (i + 1)` and `c (i - 1)` (cyclically)
  have hprev : ∀ i < j, ∃ p < j, c (p + 1) = c i := by
    intro i hi
    rcases i with _ | i
    · exact ⟨j - 1, by omega, by rw [show j - 1 + 1 = j by omega]; exact hci.symm⟩
    · exact ⟨i, by omega, rfl⟩
  have hedges : ∀ i < j, ∀ e ∈ G, c i ∈ e → ∃ p < j, e = {c p, c (p + 1)} := by
    intro i hi e he hce
    obtain ⟨w, hw, rfl⟩ := h.eq_pair he hce
    have hwn : w ∈ nbr G (c i) := h.mem_nbr.2 ⟨hw, he⟩
    obtain ⟨p, hp, hpe⟩ := hprev i hi
    have hn1 : c (i + 1) ∈ nbr G (c i) := hnext i
    have hn2 : c p ∈ nbr G (c i) := by rw [← hpe]; exact h.nbr_symm (hnext p)
    have hd : c (i + 1) ≠ c p := by
      intro e
      rcases Nat.lt_or_ge (i + 1) j with h' | h'
      · have := hinj _ h' p hp e
        subst this
        -- `c (i + 2) = c i`
        exact hnu i hpe
      · have hij' : i + 1 = j := by omega
        rw [hij', ← hci] at e
        have := hinj 0 (by omega) p hp e
        subst this
        -- `c 1 = c i` with `i = j - 1`
        have := hinj 1 (by omega) i hi hpe
        omega
    have hcard := h.card_nbr (hcS i)
    have hsub : nbr G (c i) = {c (i + 1), c p} := by
      symm; apply eq_of_subset_of_card_le
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [hcard, card_pair hd]
    rw [hsub, mem_insert, mem_singleton] at hwn
    rcases hwn with rfl | rfl
    · exact ⟨i, hi, rfl⟩
    · exact ⟨p, hp, by rw [hpe, pair_comm]⟩
  refine ⟨m, c, hm ▸ hinj, hm ▸ hci.symm, fun i hi => hcS i, fun i hi => ?_, fun e he => ?_⟩
  · rw [pair_comm]; exact (h.mem_nbr.1 (hnext i)).2 |> fun he' => by rw [pair_comm]; exact he'
  · -- every edge meets the cycle, which is all of `S`
    have hstep : ∀ e ∈ G, ∀ v ∈ e, v ∈ (range j).image c → e ⊆ (range j).image c := by
      intro e he v hve hv
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
      obtain ⟨p, hp, rfl⟩ := hedges k (mem_range.1 hk) e he hve
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_image_of_mem _ (mem_range.2 hp)
      · rcases Nat.lt_or_ge (p + 1) j with h' | h'
        · exact mem_image_of_mem _ (mem_range.2 h')
        · rw [show p + 1 = j by omega, ← hci]; exact mem_image_of_mem _ (mem_range.2 (by omega))
    have hT : ∀ v ∈ (verts2 G), v ∈ (range j).image c := by
      intro v hv
      have hp := h.conn (c 0) (hcS 0) v hv
      clear hv
      induction hp with
      | refl => exact mem_image_of_mem _ (mem_range.2 (by omega))
      | tail _ hpq ih => exact hstep _ hpq _ (mem_insert_self _ _) ih (mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨v, hv⟩ : ∃ v, v ∈ e := by
      have := (h.edge e he).1; exact card_pos.1 (by omega)
    have hvS := hT v ((h.edge e he).2 hv)
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hvS
    obtain ⟨p, hp, hpe⟩ := hedges k (mem_range.1 hk) e he hv
    exact ⟨p, hm ▸ hp, hpe⟩

end CycleGraph

end Lightlike.PL
