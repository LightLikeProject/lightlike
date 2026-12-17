import Mathlib
import Lightlike.Diagram.WalkExtra

/-!
# One step of an extended walk, under the conditions of its two words

`WalkX.closedVal_eq` keeps the closed value along a chain of walk, extra, projector and pass steps under the
admissibility and colour bound of every word reachable from the start. A step uses only its two words, so a chain
of concrete words can be evaluated one step at a time:
* `StepX`: one step of `WalkX` (a walk, extra, projector or pass step, in either direction);
* `StepX.closedVal_eq`: one step keeps the closed value at a root angle when its two words are admissible with
  colours at most `r - 2`;
* `BWord.boundFrom_of_labels`: a colour bound holds when the starting bands and every label a generator names obey
  it, so the bound of a concrete word follows from bounds on its labels.
-/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

variable {L : Type*} [Inhabited L] [DecidableEq L]

/-- **One step of an extended walk**: a walk step, an extra step, a projector step or a pass step. -/
def StepX (w w' : TWord L) : Prop :=
  (∃ κ, WalkStep κ w w') ∨ ExtraStep w w' ∨ JwStep w w' ∨ PassStep w w'

omit [DecidableEq L] in
/-- A step is an extended walk. -/
theorem StepX.walkX {w w' : TWord L} (h : StepX w w') : WalkX w w' :=
  Relation.ReflTransGen.single h

omit [DecidableEq L] in
/-- **One step keeps the closed value** at a root angle, for every colouring under which the two words of the step
are admissible with colours at most `r - 2`. -/
theorem StepX.closedVal_eq {w w' : TWord L} (h : StepX w w') {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀)
    (hr : 2 ≤ r) (ν : L → ℕ)
    (hw : BWord.AdmFrom ν [] w.erase ∧ BWord.BoundFrom ν (r - 2) [] w.erase)
    (hw' : BWord.AdmFrom ν [] w'.erase ∧ BWord.BoundFrom ν (r - 2) [] w'.erase) :
    closedVal (BWord.eval (aHalf θ₀) ν w.erase) = closedVal (BWord.eval (aHalf θ₀) ν w'.erase) := by
  refine congrArg closedVal ?_
  rcases h with ⟨κ, A, B, u, u', l, bs, r', hρ, hB, rfl, rfl⟩ | ⟨A, B, u, u', l, bs, r', hρ, hB, rfl, rfl⟩ |
    ⟨A, B, u, u', l, bs, r', hρ, hB, rfl, rfl⟩ | ⟨A, B, u, u', l, bs, r', hρ, hB, rfl, rfl⟩
  · have hB' : BWord.bandsFrom [] B.erase = some (l ++ bs ++ r') := by rwa [← BWord.bands_eq_bandsFrom]
    have win : ∀ v : TWord L, BWord.AdmFrom ν [] (A ++ v ++ B).erase ∧
        BWord.BoundFrom ν (r - 2) [] (A ++ v ++ B).erase →
        BWord.AdmFrom ν (l ++ bs ++ r') v.erase ∧ BWord.BoundFrom ν (r - 2) (l ++ bs ++ r') v.erase := by
      intro v ⟨h1, h2⟩
      simp only [TWord.erase_append] at h1 h2
      exact ⟨(h1.append_left hB').of_append, (h2.append_left hB').of_append⟩
    simp only [TWord.erase_append]
    rcases hρ with hρ | hρ
    · exact BWord.eval_rewrite _ ν (hρ.bandsFrom_eq l r')
        (hρ.evalFrom_eq hθ₀ hr ν l r' (win _ hw).1 (win _ hw).2) A.erase hB
    · exact (BWord.eval_rewrite _ ν (hρ.bandsFrom_eq l r')
        (hρ.evalFrom_eq hθ₀ hr ν l r' (win _ hw').1 (win _ hw').2) A.erase hB).symm
  · simp only [TWord.erase_append]
    rcases hρ with hρ | hρ
    · exact BWord.eval_rewrite _ ν (hρ.bandsFrom_eq l r') (hρ.evalFrom_eq _ ν l r') A.erase hB
    · exact (BWord.eval_rewrite _ ν (hρ.bandsFrom_eq l r') (hρ.evalFrom_eq _ ν l r') A.erase hB).symm
  · have hB' : BWord.bandsFrom [] B.erase = some (l ++ bs ++ r') := by rwa [← BWord.bands_eq_bandsFrom]
    have win : ∀ v : TWord L, BWord.AdmFrom ν [] (A ++ v ++ B).erase ∧
        BWord.BoundFrom ν (r - 2) [] (A ++ v ++ B).erase →
        BWord.AdmFrom ν (l ++ bs ++ r') v.erase ∧ BWord.BoundFrom ν (r - 2) (l ++ bs ++ r') v.erase := by
      intro v ⟨h1, h2⟩
      simp only [TWord.erase_append] at h1 h2
      exact ⟨(h1.append_left hB').of_append, (h2.append_left hB').of_append⟩
    simp only [TWord.erase_append]
    rcases hρ with hρ | hρ
    · exact BWord.eval_rewrite _ ν (hρ.bandsFrom_eq l r')
        (hρ.evalFrom_eq hθ₀ hr ν l r' (win _ hw).1 (win _ hw).2) A.erase hB
    · exact (BWord.eval_rewrite _ ν (hρ.bandsFrom_eq l r')
        (hρ.evalFrom_eq hθ₀ hr ν l r' (win _ hw').1 (win _ hw').2) A.erase hB).symm
  · have hB' : BWord.bandsFrom [] B.erase = some (l ++ bs ++ r') := by rwa [← BWord.bands_eq_bandsFrom]
    have win : ∀ v : TWord L, BWord.AdmFrom ν [] (A ++ v ++ B).erase →
        BWord.AdmFrom ν (l ++ bs ++ r') v.erase := by
      intro v h1
      simp only [TWord.erase_append] at h1
      exact (h1.append_left hB').of_append
    simp only [TWord.erase_append]
    rcases hρ with hρ | hρ
    · exact BWord.eval_rewrite _ ν (hρ.bandsFrom_eq l r') (hρ.evalFrom_eq _ ν l r' (win _ hw.1)) A.erase hB
    · exact (BWord.eval_rewrite _ ν (hρ.bandsFrom_eq l r') (hρ.evalFrom_eq _ ν l r' (win _ hw'.1)) A.erase hB).symm

omit [DecidableEq L] in
/-- Every band after a generator is a band before it or a label the generator names. -/
theorem BGenB.mem_bands {g : BGenB L} {bs bs' : List L} (h : g.bands bs = some bs') {ℓ : L} (hℓ : ℓ ∈ bs') :
    ℓ ∈ bs ∨ ℓ ∈ g.labels := by
  have hd : ∀ {i : ℕ}, i < bs.length → bs.getD i default ∈ bs := fun hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  cases g with
  | cup i m =>
    simp only [BGenB.bands] at h; split_ifs at h; cases h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hℓ
    rcases hℓ with (hℓ | hℓ | hℓ) | hℓ
    · exact .inl (List.mem_of_mem_take hℓ)
    · exact .inr (by simp [BGenB.labels, hℓ])
    · exact .inr (by simp [BGenB.labels, hℓ])
    · exact .inl (List.mem_of_mem_drop hℓ)
  | cap i =>
    simp only [BGenB.bands] at h; split_ifs at h; cases h
    rcases List.mem_append.mp hℓ with hℓ | hℓ
    · exact .inl (List.mem_of_mem_take hℓ)
    · exact .inl (List.mem_of_mem_drop hℓ)
  | jw i =>
    simp only [BGenB.bands] at h; split_ifs at h; cases h; exact .inl hℓ
  | V i x y =>
    simp only [BGenB.bands] at h; split_ifs at h; cases h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hℓ
    rcases hℓ with (hℓ | hℓ | hℓ) | hℓ
    · exact .inl (List.mem_of_mem_take hℓ)
    · exact .inr (by simp [BGenB.labels, hℓ])
    · exact .inr (by simp [BGenB.labels, hℓ])
    · exact .inl (List.mem_of_mem_drop hℓ)
  | W i e =>
    simp only [BGenB.bands] at h; split_ifs at h; cases h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hℓ
    rcases hℓ with (hℓ | hℓ) | hℓ
    · exact .inl (List.mem_of_mem_take hℓ)
    · exact .inr (by simp [BGenB.labels, hℓ])
    · exact .inl (List.mem_of_mem_drop hℓ)
  | X i d =>
    simp only [BGenB.bands] at h; split_ifs at h with hi; cases h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hℓ
    rcases hℓ with (hℓ | hℓ | hℓ) | hℓ
    · exact .inl (List.mem_of_mem_take hℓ)
    · subst hℓ; exact .inl (hd hi)
    · subst hℓ; exact .inl (hd (by omega))
    · exact .inl (List.mem_of_mem_drop hℓ)

omit [DecidableEq L] in
/-- **A colour bound from the labels**: a band word obeys the bound `N` from the bands `bs` when the bands `bs` and
every label its generators name have colour at most `N`. -/
theorem BWord.boundFrom_of_labels (ν : L → ℕ) (N : ℕ) {bs : List L} (hbs : ∀ ℓ ∈ bs, ν ℓ ≤ N) :
    ∀ {w : BWord L}, (∀ g ∈ w, ∀ ℓ ∈ g.labels, ν ℓ ≤ N) → BWord.BoundFrom ν N bs w
  | [], _ => hbs
  | g :: w, hw => by
    refine ⟨BWord.boundFrom_of_labels ν N hbs (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg')),
      fun bs' bs'' h1 h2 ℓ hℓ => ?_⟩
    have hbound : ∀ m : List L, ∀ u : BWord L, (∀ g ∈ u, ∀ ℓ ∈ g.labels, ν ℓ ≤ N) →
        BWord.bandsFrom bs u = some m → ∀ ℓ ∈ m, ν ℓ ≤ N := by
      intro m u hu hm
      exact (BWord.boundFrom_of_labels ν N hbs hu).finish hm
    rcases BGenB.mem_bands h2 hℓ with hℓ | hℓ
    · exact hbound bs' w (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg')) h1 ℓ hℓ
    · exact hw g List.mem_cons_self ℓ hℓ

/-! ### Steps from their windows -/

omit [DecidableEq L] in
/-- A walk window rewritten forward is a step. -/
theorem StepX.walk {κ : WalkKind} {w w' A B u u' : TWord L} {l bs r : List L} (h : WalkRule κ bs u u')
    (hB : BWord.bands B.erase = some (l ++ bs ++ r)) (hw : w = A ++ u.shiftPos l.length ++ B)
    (hw' : w' = A ++ u'.shiftPos l.length ++ B) : StepX w w' :=
  Or.inl ⟨κ, A, B, u, u', l, bs, r, Or.inl h, hB, hw, hw'⟩

omit [DecidableEq L] in
/-- A walk window rewritten backward is a step. -/
theorem StepX.walk_rev {κ : WalkKind} {w w' A B u u' : TWord L} {l bs r : List L} (h : WalkRule κ bs u' u)
    (hB : BWord.bands B.erase = some (l ++ bs ++ r)) (hw : w = A ++ u.shiftPos l.length ++ B)
    (hw' : w' = A ++ u'.shiftPos l.length ++ B) : StepX w w' :=
  Or.inl ⟨κ, A, B, u, u', l, bs, r, Or.inr h, hB, hw, hw'⟩

omit [DecidableEq L] in
/-- An extra window rewritten forward is a step. -/
theorem StepX.extra {w w' A B u u' : TWord L} {l bs r : List L} (h : ExtraRule bs u u')
    (hB : BWord.bands B.erase = some (l ++ bs ++ r)) (hw : w = A ++ u.shiftPos l.length ++ B)
    (hw' : w' = A ++ u'.shiftPos l.length ++ B) : StepX w w' :=
  Or.inr (Or.inl ⟨A, B, u, u', l, bs, r, Or.inl h, hB, hw, hw'⟩)

omit [DecidableEq L] in
/-- An extra window rewritten backward is a step. -/
theorem StepX.extra_rev {w w' A B u u' : TWord L} {l bs r : List L} (h : ExtraRule bs u' u)
    (hB : BWord.bands B.erase = some (l ++ bs ++ r)) (hw : w = A ++ u.shiftPos l.length ++ B)
    (hw' : w' = A ++ u'.shiftPos l.length ++ B) : StepX w w' :=
  Or.inr (Or.inl ⟨A, B, u, u', l, bs, r, Or.inr h, hB, hw, hw'⟩)

omit [DecidableEq L] in
/-- A projector window rewritten forward is a step. -/
theorem StepX.jw {w w' A B u u' : TWord L} {l bs r : List L} (h : JwRule bs u u')
    (hB : BWord.bands B.erase = some (l ++ bs ++ r)) (hw : w = A ++ u.shiftPos l.length ++ B)
    (hw' : w' = A ++ u'.shiftPos l.length ++ B) : StepX w w' :=
  Or.inr (Or.inr (Or.inl ⟨A, B, u, u', l, bs, r, Or.inl h, hB, hw, hw'⟩))

omit [DecidableEq L] in
/-- A projector window rewritten backward is a step. -/
theorem StepX.jw_rev {w w' A B u u' : TWord L} {l bs r : List L} (h : JwRule bs u' u)
    (hB : BWord.bands B.erase = some (l ++ bs ++ r)) (hw : w = A ++ u.shiftPos l.length ++ B)
    (hw' : w' = A ++ u'.shiftPos l.length ++ B) : StepX w w' :=
  Or.inr (Or.inr (Or.inl ⟨A, B, u, u', l, bs, r, Or.inr h, hB, hw, hw'⟩))

omit [DecidableEq L] in
/-- A pass window rewritten forward is a step. -/
theorem StepX.pass {w w' A B u u' : TWord L} {l bs r : List L} (h : PassRule bs u u')
    (hB : BWord.bands B.erase = some (l ++ bs ++ r)) (hw : w = A ++ u.shiftPos l.length ++ B)
    (hw' : w' = A ++ u'.shiftPos l.length ++ B) : StepX w w' :=
  Or.inr (Or.inr (Or.inr ⟨A, B, u, u', l, bs, r, Or.inl h, hB, hw, hw'⟩))

omit [DecidableEq L] in
/-- A pass window rewritten backward is a step. -/
theorem StepX.pass_rev {w w' A B u u' : TWord L} {l bs r : List L} (h : PassRule bs u' u)
    (hB : BWord.bands B.erase = some (l ++ bs ++ r)) (hw : w = A ++ u.shiftPos l.length ++ B)
    (hw' : w' = A ++ u'.shiftPos l.length ++ B) : StepX w w' :=
  Or.inr (Or.inr (Or.inr ⟨A, B, u, u', l, bs, r, Or.inr h, hB, hw, hw'⟩))

/-! ### The conditions of a concrete word from those of another -/

/-- The vertex a generator checks on the bands `bs` below it, as a triple (legs, merged band). -/
def BGenB.vtriple (bs : List L) : BGenB L → List (L × L × L)
  | .V i x y => [(x, y, bs.getD i default)]
  | .W i e => [(bs.getD i default, bs.getD (i + 1) default, e)]
  | _ => []

/-- The vertices of a band word run from the bands `bs`, as triples (legs, merged band). -/
def BWord.vtriples (bs : List L) : BWord L → List (L × L × L)
  | [] => []
  | g :: w => BWord.vtriples bs w ++ match BWord.bandsFrom bs w with
    | none => []
    | some bs' => g.vtriple bs'

omit [Inhabited L] [DecidableEq L] in
/-- A vertex with a number of turned strands has the parity and triangle conditions. -/
theorem triOK_of_turn {ν : L → ℕ} {x y e : L} (h : ∃ f, f ≤ ν x ∧ f ≤ ν y ∧ ν e + 2 * f = ν x + ν y) :
    TriOK ν (x, y, e) := by
  obtain ⟨f, h1, h2, h3⟩ := h
  exact ⟨⟨ν e + f, by omega⟩, by omega, by omega, by omega⟩

omit [Inhabited L] [DecidableEq L] in
/-- The parity and triangle conditions do not see the order of the legs. -/
theorem TriOK.swap {ν : L → ℕ} {x y e : L} (h : TriOK ν (x, y, e)) : TriOK ν (y, x, e) := by
  obtain ⟨⟨k, hk⟩, h1, h2, h3⟩ := h
  exact ⟨⟨k, by simp only at hk ⊢; omega⟩, by simp only at h1 ⊢; omega, by simp only at h3 ⊢; omega,
    by simp only at h2 ⊢; omega⟩

omit [DecidableEq L] in
/-- **The vertices of an admissible word satisfy the parity and triangle conditions.** -/
theorem BWord.triOK_of_admFrom (ν : L → ℕ) {bs : List L} :
    ∀ {w : BWord L}, BWord.AdmFrom ν bs w → ∀ v ∈ BWord.vtriples bs w, TriOK ν v
  | [], _ => by simp [BWord.vtriples]
  | g :: w, h => by
    intro v hv
    simp only [BWord.vtriples, List.mem_append] at hv
    rcases hv with hv | hv
    · exact BWord.triOK_of_admFrom ν h.1 v hv
    · cases hb : BWord.bandsFrom bs w with
      | none => simp [hb] at hv
      | some bs' =>
        rw [hb] at hv
        have hg := h.2 bs' hb
        cases g with
        | V i x y =>
          simp only [BGenB.vtriple, List.mem_singleton] at hv
          subst hv; exact triOK_of_turn hg
        | W i e =>
          simp only [BGenB.vtriple, List.mem_singleton] at hv
          subst hv; exact triOK_of_turn hg
        | cup _ _ => simp [BGenB.vtriple] at hv
        | cap _ => simp [BGenB.vtriple] at hv
        | jw _ => simp [BGenB.vtriple] at hv
        | X _ _ => simp [BGenB.vtriple] at hv

omit [DecidableEq L] in
/-- Every label a generator names is a band after it. -/
theorem BGenB.labels_sub_bands {g : BGenB L} {bs bs' : List L} (h : g.bands bs = some bs') :
    ∀ ℓ ∈ g.labels, ℓ ∈ bs' := by
  intro ℓ hℓ
  cases g with
  | cup i m =>
    simp only [BGenB.bands] at h; split_ifs at h; cases h
    simp only [BGenB.labels, List.mem_singleton] at hℓ; subst hℓ; simp
  | V i x y =>
    simp only [BGenB.bands] at h; split_ifs at h; cases h
    simp only [BGenB.labels, List.mem_cons, List.not_mem_nil, or_false] at hℓ
    rcases hℓ with rfl | rfl <;> simp
  | W i e =>
    simp only [BGenB.bands] at h; split_ifs at h; cases h
    simp only [BGenB.labels, List.mem_singleton] at hℓ; subst hℓ; simp
  | cap _ => simp [BGenB.labels] at hℓ
  | jw _ => simp [BGenB.labels] at hℓ
  | X _ _ => simp [BGenB.labels] at hℓ

omit [DecidableEq L] in
/-- **A colour bound bounds every label a generator names**, on a word whose bands are defined. -/
theorem BWord.BoundFrom.labels_le {ν : L → ℕ} {N : ℕ} {bs : List L} :
    ∀ {w : BWord L} {m : List L}, BWord.BoundFrom ν N bs w → BWord.bandsFrom bs w = some m →
      ∀ g ∈ w, ∀ ℓ ∈ g.labels, ν ℓ ≤ N
  | [], _, _, _ => by simp
  | g :: w, m, h, hm => by
    simp only [BWord.bandsFrom] at hm
    obtain ⟨m₀, h₁, h₂⟩ := Option.bind_eq_some_iff.mp hm
    intro g' hg' ℓ hℓ
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact h.2 m₀ m h₁ h₂ ℓ (BGenB.labels_sub_bands h₂ ℓ hℓ)
    · exact BWord.BoundFrom.labels_le h.1 h₁ g' hg' ℓ hℓ

/-- **The conditions of a word by checks**: a closed band word passing `BWord.admCheck T` whose labels all lie in
`S` is admissible with colours at most `N`, when the triples of `T` satisfy the parity and triangle conditions and
the labels of `S` have colour at most `N`. -/
theorem BWord.adm_bound_of_check (ν : L → ℕ) (N : ℕ) (T : List (L × L × L)) (hT : ∀ v ∈ T, TriOK ν v)
    (S : List L) (hS : ∀ ℓ ∈ S, ν ℓ ≤ N) {w : BWord L} (h1 : BWord.admCheck T [] w = true)
    (h2 : ∀ g ∈ w, ∀ ℓ ∈ g.labels, ℓ ∈ S) : BWord.AdmFrom ν [] w ∧ BWord.BoundFrom ν N [] w :=
  ⟨BWord.admFrom_of_admCheck ν T hT h1,
    BWord.boundFrom_of_labels ν N (by simp) fun g hg ℓ hℓ => hS ℓ (h2 g hg ℓ hℓ)⟩

/-! ### Trust checks -/

omit [DecidableEq L] in
/-- Non-vacuity: two crossings of opposite senses on the middle bands of two nested loops are one step from the
nested loops. -/
example (x : L) : StepX ([(.cap 0, false), (.cap 2, false), (.X 1 false, false), (.X 1 true, false),
    (.cup 2 x, false), (.cup 0 x, false)] : TWord L) [(.cap 0, false), (.cap 2, false), (.cup 2 x, false),
    (.cup 0 x, false)] :=
  Or.inr (Or.inl ⟨[(.cap 0, false), (.cap 2, false)], [(.cup 2 x, false), (.cup 0 x, false)],
    _, _, [x], [x, x], [x], Or.inl (ExtraRule.cancel x x true false false), rfl, rfl, rfl⟩)

omit [DecidableEq L] in
/-- Control: the label bound is not free: a cup of a label above the bound breaks the colour bound. -/
example : ¬ BWord.BoundFrom (fun n : ℕ => n) 1 [] [.cup 0 2] := by
  simp [BWord.BoundFrom, BWord.bandsFrom, BGenB.bands]

end Lightlike.TemperleyLieb
