import Lightlike.PonzanoRegge.TriangulationIndependence.Moves

/-!
# The gauge-fixed amplitude along chains of forward moves, with the cutoffs of the new edges chosen

Along every chain of 2-3 and 1-4 moves (`ForwardMoves`), from any gauge set `T ⊆ K.edges` and any cutoff, the
gauge-fixed amplitude is unchanged once the cutoffs of the new edges are chosen: the gauge set grows (by the edge `DE`
of each 1-4 move) and the cutoffs of the old edges are kept (`amplitudeGF_forward_chain`). Each move is followed by a
change of the cutoffs of the edges it creates (`reachGF_move23`, `reachGF_move14`), so that the cutoff inequalities of
`GFStep` hold, and the chain of states is a chain of `GFStep`s, along which the amplitude is constant
(`amplitudeGF_eqvGen`). This is the forward half of the invariance; the inverse moves (3-2, 4-1) need the cutoff
inequalities on edges that already exist.
-/

open Finset

namespace Lightlike.PR

variable {V : Type*} [DecidableEq V]

/-- **A 2-3 move can always be followed with the cutoffs of the old edges kept**, from any gauge set `T ⊆ K.edges`:
the new edge `DE` gets the cutoff `cut AD + cut AE`. -/
theorem reachGF_move23 {K : Complex3 V} {A B C D E : V} (h : IsMove23 K A B C D E)
    {T : Finset (Finset V)} (hT : T ⊆ K.edges) (cut : Finset V → ℕ) :
    ∃ cut' : Finset V → ℕ, (∀ e ∈ K.edges, cut' e = cut e) ∧
      Relation.ReflTransGen GFStep (K, T, cut) (move23 K h, T, cut') := by
  have hDEK : ({D, E} : Finset V) ∉ K.edges := fun hm => by
    obtain ⟨t, ht, hst, -⟩ := Complex3.mem_edges.mp hm
    exact h.fresh t ht hst
  have hAD : ({A, D} : Finset V) ≠ {D, E} := by
    intro hX
    have : A ∈ ({D, E} : Finset V) := hX ▸ (by simp)
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h'
    · exact h.hAD h'
    · exact h.hAE h'
  have hAE : ({A, E} : Finset V) ≠ {D, E} := by
    intro hX
    have : A ∈ ({D, E} : Finset V) := hX ▸ (by simp)
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h'
    · exact h.hAD h'
    · exact h.hAE h'
  refine ⟨Function.update cut {D, E} (cut {A, D} + cut {A, E}), ?_, ?_⟩
  · intro e he
    exact Function.update_of_ne (by rintro rfl; exact hDEK he) _ _
  · refine Relation.ReflTransGen.head (b := (K, T, Function.update cut {D, E}
        (cut {A, D} + cut {A, E}))) (GFStep.recut (fun e he => ?_)) ?_
    · exact (Function.update_of_ne (by rintro rfl; exact hDEK (mem_sdiff.mp he).1) _ _).symm
    · refine Relation.ReflTransGen.single (GFStep.move23 h hT ?_)
      rw [Function.update_of_ne hAD, Function.update_of_ne hAE, Function.update_self]

/-- **A 1-4 move can always be followed with the cutoffs of the old edges kept**, from any gauge set `T ⊆ K.edges`:
every edge through the new vertex `E` gets the cutoff `cut AD + cut BD + cut CD`; the gauge set grows by `DE`. -/
theorem reachGF_move14 {K : Complex3 V} {A B C D E : V} (h : IsMove14 K A B C D E)
    {T : Finset (Finset V)} (hT : T ⊆ K.edges) (cut : Finset V → ℕ) :
    ∃ cut' : Finset V → ℕ, (∀ e ∈ K.edges, cut' e = cut e) ∧
      Relation.ReflTransGen GFStep (K, T, cut) (move14 K h, insert {D, E} T, cut') := by
  classical
  have hE : ∀ e ∈ K.edges, E ∉ e := fun e he hEe => by
    obtain ⟨t, ht, hst, -⟩ := Complex3.mem_edges.mp he
    exact h.fresh t ht (hst hEe)
  refine ⟨fun e => if E ∈ e then cut {A, D} + cut {B, D} + cut {C, D} else cut e, ?_, ?_⟩
  · intro e he
    simp only [hE e he, ite_false]
  · refine Relation.ReflTransGen.head (b := (K, T, fun e => if E ∈ e then
        cut {A, D} + cut {B, D} + cut {C, D} else cut e)) (GFStep.recut (fun e he => ?_)) ?_
    · simp only [hE e (mem_sdiff.mp he).1, ite_false]
    · refine Relation.ReflTransGen.single (GFStep.move14 h hT ?_ ?_ ?_)
      · simp [h.hAE.symm, h.hDE.symm]
        omega
      · simp [h.hBE.symm, h.hDE.symm]
        omega
      · simp [h.hCE.symm, h.hDE.symm]

/-- A chain of forward moves, followed by a chain of `GFStep`s that keeps the old cutoffs and enlarges the gauge set. -/
theorem ForwardMoves.reachGF {K K' : Complex3 V} (hKK' : ForwardMoves K K') {T : Finset (Finset V)}
    (hT : T ⊆ K.edges) (cut : Finset V → ℕ) :
    ∃ (T' : Finset (Finset V)) (cut' : Finset V → ℕ), T ⊆ T' ∧ T' ⊆ K'.edges ∧ K.edges ⊆ K'.edges ∧
      (∀ e ∈ K.edges, cut' e = cut e) ∧ Relation.ReflTransGen GFStep (K, T, cut) (K', T', cut') := by
  induction hKK' with
  | refl => exact ⟨T, cut, subset_refl _, hT, subset_refl _, fun _ _ => rfl, .refl⟩
  | tail _ hs ih =>
    obtain ⟨T₁, c₁, hTT₁, hT₁, hKK₁, hc₁, hr⟩ := ih
    cases hs with
    | m23 h =>
      obtain ⟨c, hc, hr₂⟩ := reachGF_move23 h hT₁ c₁
      exact ⟨T₁, c, hTT₁, subset_edges_move23 _ h hT₁, hKK₁.trans (subset_edges_move23 _ h (subset_refl _)),
        fun e he => (hc e (hKK₁ he)).trans (hc₁ e he), hr.trans hr₂⟩
    | m14 h =>
      obtain ⟨c, hc, hr₂⟩ := reachGF_move14 h hT₁ c₁
      exact ⟨insert _ T₁, c, hTT₁.trans (subset_insert _ _), insert_subset_edges_move14 _ h hT₁,
        hKK₁.trans ((subset_insert _ _).trans (insert_subset_edges_move14 _ h (subset_refl _))),
        fun e he => (hc e (hKK₁ he)).trans (hc₁ e he), hr.trans hr₂⟩

/-- **The gauge-fixed amplitude is unchanged along every chain of forward moves** (2-3 and 1-4), with the cutoffs of
the new edges chosen: from any gauge set `T ⊆ K.edges` and cutoff `cut` there are a gauge set `T' ⊇ T` and a cutoff
`cut'` agreeing with `cut` on every summed edge of `K` such that `amplitudeGF K' T' cut' = amplitudeGF K T cut`. -/
theorem amplitudeGF_forward_chain {K K' : Complex3 V} (hKK' : ForwardMoves K K')
    (T : Finset (Finset V)) (hT : T ⊆ K.edges) (cut : Finset V → ℕ) :
    ∃ T' cut', T ⊆ T' ∧ (∀ e ∈ K.edges \ T, cut' e = cut e) ∧
      amplitudeGF K' T' cut' = amplitudeGF K T cut := by
  obtain ⟨T', cut', hTT', -, -, hc, hr⟩ := hKK'.reachGF hT cut
  exact ⟨T', cut', hTT', fun e he => hc e (mem_sdiff.mp he).1,
    (amplitudeGF_eqvGen (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ hr)).symm⟩

end Lightlike.PR
