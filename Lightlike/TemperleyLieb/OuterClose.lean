import Mathlib
import Lightlike.TemperleyLieb.OuterBox

/-!
# The end of the wiring run decides the comparison of closed values

For a word with boxes that fits and closes, the final state of the wiring run determines the two hypotheses of
`closedVal_substW_eq`. The components without a marked vertex are the loops of bends (`hu`). Among marked vertices, a
vertex that is not a port is joined to no other through unmarked vertices, and two ports are joined exactly when the
run gave their classes one key (`ho`). Two words with the same wiring run therefore satisfy both (`ho_hu_of_oRun`).

Beyond QU2: any two closed words with boxes whose wiring runs agree have equal closed values once the boxes are
substituted, whatever the boxes hold.
-/

namespace Lightlike.TemperleyLieb

open Relation

section
variable {α : Type*}

/-- In a component of the outer edges without a marked vertex, every edge is outer. -/
lemma eqvGen_outer_of_unmarked {r : α → α → Prop} {P : α → Prop} {x : α}
    (h : ∀ z, EqvGen (outerEdge r P) x z → ¬ P z) {y : α} (hy : EqvGen r x y) : EqvGen (outerEdge r P) x y := by
  have key : ∀ a b, EqvGen r a b → (EqvGen (outerEdge r P) x a ↔ EqvGen (outerEdge r P) x b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      exact ⟨fun ha => EqvGen.trans _ _ _ ha (EqvGen.rel _ _ ⟨hab, Or.inl (h a ha)⟩),
        fun hb => EqvGen.trans _ _ _ hb (EqvGen.symm _ _ (EqvGen.rel _ _ ⟨hab, Or.inr (h b hb)⟩))⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key x y hy).1 (EqvGen.refl _)

/-- A graph and its outer edges have the same components without a marked vertex. -/
lemma unmarked_outerEdge (r : α → α → Prop) (P : α → Prop) : unmarked (outerEdge r P) P = unmarked r P := by
  unfold unmarked
  let φ : Quot (outerEdge r P) → Quot r := Quot.lift (Quot.mk r) fun a b h => Quot.sound h.1
  have hun : ∀ a : α, (∀ x, P x → Quot.mk (outerEdge r P) x ≠ Quot.mk _ a) →
      ∀ z, EqvGen (outerEdge r P) a z → ¬ P z := fun a ha z hz hp => ha z hp (Quot.eqvGen_sound hz).symm
  have hmap : ∀ c : {c : Quot (outerEdge r P) // ∀ x, P x → Quot.mk _ x ≠ c}, ∀ x, P x → Quot.mk r x ≠ φ c.1 := by
    rintro ⟨c, hc⟩ x hx he
    obtain ⟨a, rfl⟩ := Quot.exists_rep c
    exact hun a hc x (eqvGen_outer_of_unmarked (hun a hc) (EqvGen.symm _ _ (Quot.eqvGen_exact he))) hx
  refine Nat.card_congr (Equiv.ofBijective (fun c => ⟨φ c.1, hmap c⟩) ⟨?_, ?_⟩)
  · rintro ⟨c, hc⟩ ⟨c', hc'⟩ h
    obtain ⟨a, rfl⟩ := Quot.exists_rep c
    obtain ⟨b, rfl⟩ := Quot.exists_rep c'
    have h' : Quot.mk r a = Quot.mk r b := congrArg Subtype.val h
    exact Subtype.ext (Quot.eqvGen_sound (eqvGen_outer_of_unmarked (hun a hc) (Quot.eqvGen_exact h')))
  · rintro ⟨c, hc⟩
    obtain ⟨a, rfl⟩ := Quot.exists_rep c
    exact ⟨⟨Quot.mk _ a, fun x hx he => hc x hx (Quot.eqvGen_sound (eqvGen_of_outer (Quot.eqvGen_exact he)))⟩, rfl⟩

end

variable {σ : BoxSpec}

/-- **The end of the wiring run** of a word with boxes that fits and closes: the components without a marked vertex
are the loops of bends; a marked vertex that is not a port is joined to no other vertex through unmarked ones; two
ports are joined exactly when the run gave their classes one key. -/
theorem oRun_closed (hσ : σ.Valid) {w : List BGen} (hf : fitsW σ w = some 0) (hnd : (boxesW w).Nodup)
    {st : GState} (hst : gRun (substW σ w) = some st) {o : ORun} (ho : oRun σ w = some o) :
    unmarked (edgeRel _ st.edges) (MarkedV σ w) = o.loops ∧
    (∀ u v : Fin (substW σ w).length, MarkedV σ w u →
      (¬ ∃ d, IsPort σ d ∧ tagAt σ w u.1 = some (portTag σ d)) →
      (EqvGen (outerEdge (edgeRel _ st.edges) (MarkedV σ w)) u v ↔ u = v)) ∧
    (∀ (u v : Fin (substW σ w).length) d e, IsPort σ d → IsPort σ e → tagAt σ w u.1 = some (portTag σ d) →
      tagAt σ w v.1 = some (portTag σ e) →
      (EqvGen (outerEdge (edgeRel _ st.edges) (MarkedV σ w)) u v ↔ o.marks.lookup d = o.marks.lookup e)) := by
  obtain ⟨k, I⟩ := oRun_inv hσ (MarkedV σ w) w st o hnd le_rfl (fun _ _ => Iff.rfl) hst ho
  have hPw : ∀ x : Fin (substW σ w).length, x.1 < (substW σ w).length →
      (MarkedV σ w x ↔ (tagAt σ w x.1).isSome) := fun _ _ => Iff.rfl
  obtain ⟨st0, hst0, hl0, -⟩ := substW_run σ hσ w 0 hf
  rw [hst, Option.some.injEq] at hst0
  subst hst0
  refine ⟨?_, ?_, ?_⟩
  · have hc : 2 * unmarked (outerEdge (edgeRel _ st.edges) (MarkedV σ w)) (MarkedV σ w) =
        2 * o.loops + o.ends.countP (fun x => x.isRight) + 2 * upc _ (MarkedV σ w) (substW σ w).length := I.count
    have he : o.ends = [] := List.eq_nil_of_length_eq_zero (I.len.trans hl0)
    have hu : upc _ (MarkedV σ w) (substW σ w).length = 0 :=
      Nat.card_eq_zero.2 (Or.inl ⟨fun x => absurd x.2.1 (not_le.2 x.1.2)⟩)
    rw [he, hu, List.countP_nil, unmarked_outerEdge] at hc
    omega
  · intro u v hu hnp
    have hiso : ∀ z, ¬ oRel _ st.edges (MarkedV σ w) u z ∧ ¬ oRel _ st.edges (MarkedV σ w) z u := by
      rcases I.marked hPw u hu with ⟨⟨-, h | ⟨d, hd, ht⟩⟩, -⟩ | h
      · simp [MarkedV, h] at hu
      · exact absurd ⟨d, hd, ht⟩ hnp
      · exact h
    exact ⟨fun h => (eqvGen_eq_of_noEdge hiso h).symm, fun h => by subst h; exact EqvGen.refl _⟩
  · intro u v d e hd he hu hv
    rw [I.marks u d u.2 hd hu, I.marks v e v.2 he hv, Option.some.injEq]
    exact I.rep u v ⟨u.2, Or.inr ⟨d, hd, hu⟩⟩ ⟨v.2, Or.inr ⟨e, he, hv⟩⟩

/-- **Wiring runs with the same port classes and loops give the hypotheses `ho` and `hu`** of
`closedVal_substW_eq`, for two words with boxes that fit and close and use each box once: the runs may list their
marks in different orders, only which ports of the boxes of the first word share a class matters. -/
theorem ho_hu_of_lookup (hσ : σ.Valid) {w₁ w₂ : List BGen} (h₁ : fitsW σ w₁ = some 0) (h₂ : fitsW σ w₂ = some 0)
    (hnd₁ : (boxesW w₁).Nodup) (hnd₂ : (boxesW w₂).Nodup) {st₁ st₂ : GState}
    (hst₁ : gRun (substW σ w₁) = some st₁) (hst₂ : gRun (substW σ w₂) = some st₂) {o₁ o₂ : ORun}
    (ho₁ : oRun σ w₁ = some o₁) (ho₂ : oRun σ w₂ = some o₂) (hl : o₁.loops = o₂.loops)
    (hm : ∀ d e, IsPort σ d → IsPort σ e → d.1 ∈ boxesW w₁ → e.1 ∈ boxesW w₁ →
      (o₁.marks.lookup d = o₁.marks.lookup e ↔ o₂.marks.lookup d = o₂.marks.lookup e)) :
    (∀ (u₁ v₁ : Fin (substW σ w₁).length) (u₂ v₂ : Fin (substW σ w₂).length),
      MarkedV σ w₁ u₁ → MarkedV σ w₁ v₁ → tagAt σ w₁ u₁ = tagAt σ w₂ u₂ → tagAt σ w₁ v₁ = tagAt σ w₂ v₂ →
        (EqvGen (outerEdge (edgeRel _ st₁.edges) (MarkedV σ w₁)) u₁ v₁ ↔
          EqvGen (outerEdge (edgeRel _ st₂.edges) (MarkedV σ w₂)) u₂ v₂)) ∧
    Nat.card {c : Quot (edgeRel _ st₁.edges) // ∀ x, MarkedV σ w₁ x → Quot.mk _ x ≠ c} =
      Nat.card {c : Quot (edgeRel _ st₂.edges) // ∀ x, MarkedV σ w₂ x → Quot.mk _ x ≠ c} := by
  obtain ⟨u1, i1, p1⟩ := oRun_closed hσ h₁ hnd₁ hst₁ ho₁
  obtain ⟨u2, i2, p2⟩ := oRun_closed hσ h₂ hnd₂ hst₂ ho₂
  refine ⟨fun a₁ b₁ a₂ b₂ ma mb ta tb => ?_, u1.trans (hl.trans u2.symm)⟩
  have tagEq : ∀ {w : List BGen}, (boxesW w).Nodup → ∀ x y : Fin (substW σ w).length, MarkedV σ w x →
      (x = y ↔ tagAt σ w x.1 = tagAt σ w y.1) := fun hnd x y hx => ⟨fun h => h ▸ rfl, fun h => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hx
    exact Fin.ext (tagAt_inj σ _ hnd ht (h.symm.trans ht))⟩
  have ma2 : MarkedV σ w₂ a₂ := by unfold MarkedV at ma ⊢; rwa [← ta]
  have mb2 : MarkedV σ w₂ b₂ := by unfold MarkedV at mb ⊢; rwa [← tb]
  have eq1 : a₁ = b₁ ↔ a₂ = b₂ := by rw [tagEq hnd₁ a₁ b₁ ma, tagEq hnd₂ a₂ b₂ ma2, ta, tb]
  by_cases pa : ∃ d, IsPort σ d ∧ tagAt σ w₁ a₁.1 = some (portTag σ d)
  · by_cases pb : ∃ e, IsPort σ e ∧ tagAt σ w₁ b₁.1 = some (portTag σ e)
    · obtain ⟨d, hd, hta⟩ := pa
      obtain ⟨e, he, htb⟩ := pb
      have bx : ∀ {x : Fin (substW σ w₁).length} {d}, tagAt σ w₁ x.1 = some (portTag σ d) → d.1 ∈ boxesW w₁ :=
        fun h => by have := (tagAt_some σ w₁ h).1; unfold portTag at this; split_ifs at this <;> exact this
      rw [p1 a₁ b₁ d e hd he hta htb, p2 a₂ b₂ d e hd he (ta.symm.trans hta) (tb.symm.trans htb)]
      exact hm d e hd he (bx hta) (bx htb)
    · have pb2 : ¬ ∃ e, IsPort σ e ∧ tagAt σ w₂ b₂.1 = some (portTag σ e) := by rwa [← tb]
      constructor
      · intro h
        have := (i1 b₁ a₁ mb pb).1 (EqvGen.symm _ _ h)
        exact EqvGen.symm _ _ ((i2 b₂ a₂ mb2 pb2).2 (eq1.1 this.symm).symm)
      · intro h
        have := (i2 b₂ a₂ mb2 pb2).1 (EqvGen.symm _ _ h)
        exact EqvGen.symm _ _ ((i1 b₁ a₁ mb pb).2 (eq1.2 this.symm).symm)
  · have pa2 : ¬ ∃ d, IsPort σ d ∧ tagAt σ w₂ a₂.1 = some (portTag σ d) := by rwa [← ta]
    rw [i1 a₁ b₁ ma pa, i2 a₂ b₂ ma2 pa2]
    exact eq1

/-- **Equal wiring runs give the hypotheses `ho` and `hu`** of `closedVal_substW_eq`, for two words with boxes that
fit and close and use each box once. -/
theorem ho_hu_of_oRun (hσ : σ.Valid) {w₁ w₂ : List BGen} (h₁ : fitsW σ w₁ = some 0) (h₂ : fitsW σ w₂ = some 0)
    (hnd₁ : (boxesW w₁).Nodup) (hnd₂ : (boxesW w₂).Nodup) {st₁ st₂ : GState}
    (hst₁ : gRun (substW σ w₁) = some st₁) (hst₂ : gRun (substW σ w₂) = some st₂) {o : ORun}
    (ho₁ : oRun σ w₁ = some o) (ho₂ : oRun σ w₂ = some o) :
    (∀ (u₁ v₁ : Fin (substW σ w₁).length) (u₂ v₂ : Fin (substW σ w₂).length),
      MarkedV σ w₁ u₁ → MarkedV σ w₁ v₁ → tagAt σ w₁ u₁ = tagAt σ w₂ u₂ → tagAt σ w₁ v₁ = tagAt σ w₂ v₂ →
        (EqvGen (outerEdge (edgeRel _ st₁.edges) (MarkedV σ w₁)) u₁ v₁ ↔
          EqvGen (outerEdge (edgeRel _ st₂.edges) (MarkedV σ w₂)) u₂ v₂)) ∧
    Nat.card {c : Quot (edgeRel _ st₁.edges) // ∀ x, MarkedV σ w₁ x → Quot.mk _ x ≠ c} =
      Nat.card {c : Quot (edgeRel _ st₂.edges) // ∀ x, MarkedV σ w₂ x → Quot.mk _ x ≠ c} :=
  ho_hu_of_lookup hσ h₁ h₂ hnd₁ hnd₂ hst₁ hst₂ ho₁ ho₂ rfl fun _ _ _ _ _ _ => Iff.rfl

/-- Non-vacuity: a cup closed by a box that caps two strands, drawn without and with a zigzag bend, fits, closes, and
has one wiring run on both drawings, so `ho_hu_of_oRun` applies to the pair. -/
example : fitsW capBox [.box 0 0, .cup 0] = some 0 ∧ fitsW capBox [.box 0 0, .cap 1, .cup 2, .cup 0] = some 0 ∧
    ∃ (st₁ st₂ : GState) (o : ORun), gRun (substW capBox [.box 0 0, .cup 0]) = some st₁ ∧
      gRun (substW capBox [.box 0 0, .cap 1, .cup 2, .cup 0]) = some st₂ ∧
      oRun capBox [.box 0 0, .cup 0] = some o ∧ oRun capBox [.box 0 0, .cap 1, .cup 2, .cup 0] = some o :=
  ⟨rfl, rfl, _, _, _, rfl, rfl, rfl, rfl⟩

end Lightlike.TemperleyLieb
