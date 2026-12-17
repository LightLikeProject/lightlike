import Mathlib
import Lightlike.Diagram.WalkStepAdm

/-!
# Chains of window steps checked by computation

A chain of walk, extra and projector steps between two concrete band words keeps the closed value at a root angle
(`StepX.closedVal_eq`). Stating every intermediate word of a long chain is impractical, so this file checks a chain
by computation:
* `RuleX`: the name and data of one window rule at band position `0` (every rule of `WalkRule`, `ExtraRule` and
  `JwRule`), with `RuleX.data` the bands, the window and its rewrite, and `RuleX.sound` the rule it stands for;
* `MoveX`: a rule applied at a list index and a band position, in either direction; `MoveX.apply` computes the
  rewritten word (`none` when the window or the bands below it do not match) and `MoveX.apply_sound` makes the
  result a `StepX`;
* `runX`: a list of moves applied in turn, every word reached passing the admissibility check `BWord.admCheck T`
  and having its labels in `S`;
* `runX_closedVal`: a checked chain keeps the closed value under the conditions of the triples `T` and labels `S`;
* `closedVal_eq_of_check`: the form used on concrete words: the triples and labels are those of the first word,
  so its admissibility with colours at most `r - 2` is the only hypothesis.

`Lightlike.Diagram.BandCert` checks chains of rewrites with natural-number labels and gives equal operators under
triangle conditions on a list of triads. The chains checked here use the rules of the walk (turns, crossings past
vertices, interchanges) with labels of any type, and give equal closed values at a root angle under the
admissibility of the first word alone, through `StepX.closedVal_eq`.
-/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

/-! The equality test of generators, derived in a namespace of its own: `Lightlike.Diagram.BandCert` derives the same
test, and the two must not clash in name when both modules are imported. -/
namespace WalkCheckDec
deriving instance DecidableEq for BGenB
end WalkCheckDec

variable {L : Type*} [Inhabited L] [DecidableEq L]

/-- **One window rule, by name**: the rules of `WalkRule`, `ExtraRule` and `JwRule` with their data (`ich` is the
interchange of the window `u` on the bands `l` and the window `v` on the bands `r`). -/
inductive RuleX (L : Type*) where
  | t1 (x y e : L)
  | t2 (x y e : L)
  | t3 (x y e : L)
  | t4 (x y e : L)
  | n1 (x y e c : L) (d : Bool)
  | n2 (x y e c : L) (d : Bool)
  | n3 (x y e c : L) (d : Bool)
  | n4 (x y e c : L) (d : Bool)
  | j1 (ℓ : L)
  | j2 (ℓ : L)
  | v1 (x y e : L)
  | ich (l r : List L) (u v : TWord L)
  | cancel (x y : L) (d t t' : Bool)
  | zigR (ℓ : L)
  | zigL (ℓ : L)
  | cupRot (b ℓ : L) (d t : Bool)
  | capRot (b e : L) (d t : Bool)
  | absV (x y e : L)
  | absW (x y e : L)
  | legV0 (x y e : L)
  | legV1 (x y e : L)
  | legW0 (x y e : L)
  | legW1 (x y e : L)
  | idem (b : L)
  | cupSlide (ℓ : L)
  | capSlide (b c : L)
  | crossL (b c : L) (d t : Bool)
  | crossR (b c : L) (d t : Bool)

/-- The bands entering a rule's window, the window and its rewrite, at band position `0` (`none` for an interchange
whose windows do not fit their bands). -/
def RuleX.data : RuleX L → Option (List L × TWord L × TWord L)
  | .t1 x y e => some ([], [(.V 1 x y, false), (.cup 0 e, false)],
      [(.W 0 e, false), (.cup 1 x, false), (.cup 0 y, false)])
  | .t2 x y e => some ([], [(.V 0 x y, false), (.cup 0 e, false)],
      [(.W 2 e, false), (.cup 1 y, false), (.cup 0 x, false)])
  | .t3 x y e => some ([x, y, e], [(.cap 0, false), (.W 0 e, false)],
      [(.cap 0, false), (.cap 1, false), (.V 2 y x, false)])
  | .t4 x y e => some ([e, x, y], [(.cap 0, false), (.W 1 e, false)],
      [(.cap 0, false), (.cap 1, false), (.V 0 y x, false)])
  | .n1 x y e c d => some ([e, c], [(.V 1 x y, false), (.X 0 d, true)],
      [(.X 0 d, true), (.X 1 d, true), (.V 0 x y, false)])
  | .n2 x y e c d => some ([c, e], [(.V 0 x y, false), (.X 0 d, true)],
      [(.X 1 d, true), (.X 0 d, true), (.V 1 x y, false)])
  | .n3 x y e c d => some ([x, y, c], [(.X 0 d, true), (.W 0 e, false)],
      [(.W 1 e, false), (.X 0 d, true), (.X 1 d, true)])
  | .n4 x y e c d => some ([c, x, y], [(.X 0 d, true), (.W 1 e, false)],
      [(.W 0 e, false), (.X 1 d, true), (.X 0 d, true)])
  | .j1 ℓ => some ([ℓ], [(.cap 0, false), (.jw 1, false), (.cup 1 ℓ, false)], [(.jw 0, false)])
  | .j2 ℓ => some ([ℓ], [(.cap 1, false), (.jw 1, false), (.cup 0 ℓ, false)], [(.jw 0, false)])
  | .v1 x y e => some ([x, e], [(.cap 0, false), (.V 1 x y, false)], [(.W 0 y, false)])
  | .ich l r u v =>
    match BWord.bandsFrom l u.erase, BWord.bandsFrom r v.erase with
    | some l', some _ => some (l ++ r, v.shiftPos l'.length ++ u, u ++ v.shiftPos l.length)
    | _, _ => none
  | .cancel x y d t t' => some ([x, y], [(.X 0 (!d), t), (.X 0 d, t')], [])
  | .zigR ℓ => some ([ℓ], [(.cap 1, false), (.cup 0 ℓ, false)], [])
  | .zigL ℓ => some ([ℓ], [(.cap 0, false), (.cup 1 ℓ, false)], [])
  | .cupRot b ℓ d t => some ([b], [(.X 0 d, t), (.cup 1 ℓ, false)], [(.X 1 (!d), t), (.cup 0 ℓ, false)])
  | .capRot b e d t => some ([b, e, b], [(.cap 1, false), (.X 0 d, t)], [(.cap 0, false), (.X 1 (!d), t)])
  | .absV x y e => some ([e], [(.V 0 x y, false), (.jw 0, false)], [(.V 0 x y, false)])
  | .absW x y e => some ([x, y], [(.jw 0, false), (.W 0 e, false)], [(.W 0 e, false)])
  | .legV0 x y e => some ([e], [(.jw 0, false), (.V 0 x y, false)], [(.V 0 x y, false)])
  | .legV1 x y e => some ([e], [(.jw 1, false), (.V 0 x y, false)], [(.V 0 x y, false)])
  | .legW0 x y e => some ([x, y], [(.W 0 e, false), (.jw 0, false)], [(.W 0 e, false)])
  | .legW1 x y e => some ([x, y], [(.W 0 e, false), (.jw 1, false)], [(.W 0 e, false)])
  | .idem b => some ([b], [(.jw 0, false), (.jw 0, false)], [(.jw 0, false)])
  | .cupSlide ℓ => some ([], [(.jw 1, false), (.cup 0 ℓ, false)], [(.jw 0, false), (.cup 0 ℓ, false)])
  | .capSlide b c => some ([b, c], [(.cap 0, false), (.jw 1, false)], [(.cap 0, false), (.jw 0, false)])
  | .crossL b c d t => some ([b, c], [(.X 0 d, t), (.jw 0, false)], [(.jw 1, false), (.X 0 d, t)])
  | .crossR b c d t => some ([b, c], [(.X 0 d, t), (.jw 1, false)], [(.jw 0, false), (.X 0 d, t)])

omit [DecidableEq L] in
/-- **The data of a named rule is a rule** of the walk, an extra rule or a projector rule. -/
theorem RuleX.sound (ρ : RuleX L) {bs : List L} {u u' : TWord L} (h : ρ.data = some (bs, u, u')) :
    (∃ κ, WalkRule κ bs u u') ∨ ExtraRule bs u u' ∨ JwRule bs u u' := by
  cases ρ
  case ich l r u₀ v₀ =>
    simp only [RuleX.data] at h
    split at h
    · rename_i l' r' hu hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact Or.inl ⟨_, WalkRule.interchange u₀ v₀ hu hv⟩
    · exact absurd h (by simp)
  all_goals
    simp only [RuleX.data, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
  · exact Or.inl ⟨_, WalkRule.t1 _ _ _⟩
  · exact Or.inl ⟨_, WalkRule.t2 _ _ _⟩
  · exact Or.inl ⟨_, WalkRule.t3 _ _ _⟩
  · exact Or.inl ⟨_, WalkRule.t4 _ _ _⟩
  · exact Or.inl ⟨_, WalkRule.n1 _ _ _ _ _⟩
  · exact Or.inl ⟨_, WalkRule.n2 _ _ _ _ _⟩
  · exact Or.inl ⟨_, WalkRule.n3 _ _ _ _ _⟩
  · exact Or.inl ⟨_, WalkRule.n4 _ _ _ _ _⟩
  · exact Or.inl ⟨_, WalkRule.j1 _⟩
  · exact Or.inl ⟨_, WalkRule.j2 _⟩
  · exact Or.inl ⟨_, WalkRule.v1 _ _ _⟩
  · exact Or.inr (Or.inl (ExtraRule.cancel _ _ _ _ _))
  · exact Or.inr (Or.inl (ExtraRule.zigR _))
  · exact Or.inr (Or.inl (ExtraRule.zigL _))
  · exact Or.inr (Or.inl (ExtraRule.cupRot _ _ _ _))
  · exact Or.inr (Or.inl (ExtraRule.capRot _ _ _ _))
  · exact Or.inr (Or.inr (JwRule.absV _ _ _))
  · exact Or.inr (Or.inr (JwRule.absW _ _ _))
  · exact Or.inr (Or.inr (JwRule.legV0 _ _ _))
  · exact Or.inr (Or.inr (JwRule.legV1 _ _ _))
  · exact Or.inr (Or.inr (JwRule.legW0 _ _ _))
  · exact Or.inr (Or.inr (JwRule.legW1 _ _ _))
  · exact Or.inr (Or.inr (JwRule.idem _))
  · exact Or.inr (Or.inr (JwRule.cupSlide _))
  · exact Or.inr (Or.inr (JwRule.capSlide _ _))
  · exact Or.inr (Or.inr (JwRule.crossL _ _ _ _))
  · exact Or.inr (Or.inr (JwRule.crossR _ _ _ _))

/-- **One move**: the rule `rule` applied to the window starting at list index `a` (Lean order, head acts last), at
band position `p`, forward (`fwd`) or backward. -/
structure MoveX (L : Type*) where
  /-- the rule -/
  rule : RuleX L
  /-- the list index of the window -/
  a : ℕ
  /-- the band position of the window -/
  p : ℕ
  /-- forward (the window is the rule's left side) or backward -/
  fwd : Bool

/-- The word after a move, `none` when the window or the bands below it do not match the rule. -/
def MoveX.apply (m : MoveX L) (w : TWord L) : Option (TWord L) :=
  match m.rule.data with
  | none => none
  | some (bs, u, u') =>
    let U := if m.fwd then u else u'
    let U' := if m.fwd then u' else u
    match BWord.bands (TWord.erase (w.drop (m.a + U.length))) with
    | none => none
    | some full =>
      if (w.drop m.a).take U.length = U.shiftPos m.p ∧ m.p ≤ full.length ∧
          (full.drop m.p).take bs.length = bs then
        some (w.take m.a ++ U'.shiftPos m.p ++ w.drop (m.a + U.length))
      else none

omit [DecidableEq L] in
/-- A rule's window rewritten forward or backward, between the same bands below, is a step. -/
theorem stepX_of_rule {bs : List L} {u u' A B : TWord L} {l r : List L}
    (h : (∃ κ, WalkRule κ bs u u') ∨ ExtraRule bs u u' ∨ JwRule bs u u')
    (hB : BWord.bands B.erase = some (l ++ bs ++ r)) (fwd : Bool) :
    StepX (A ++ (if fwd then u else u').shiftPos l.length ++ B)
      (A ++ (if fwd then u' else u).shiftPos l.length ++ B) := by
  cases fwd with
  | true =>
    rcases h with ⟨κ, h⟩ | h | h
    · exact StepX.walk h hB rfl rfl
    · exact StepX.extra h hB rfl rfl
    · exact StepX.jw h hB rfl rfl
  | false =>
    rcases h with ⟨κ, h⟩ | h | h
    · exact StepX.walk_rev h hB rfl rfl
    · exact StepX.extra_rev h hB rfl rfl
    · exact StepX.jw_rev h hB rfl rfl

/-- **A move is a step**: the word a move returns is one step of an extended walk from the word it was applied to. -/
theorem MoveX.apply_sound {m : MoveX L} {w w' : TWord L} (h : m.apply w = some w') : StepX w w' := by
  obtain ⟨rule, a, p, fwd⟩ := m
  unfold MoveX.apply at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  rename_i bs u u' hdata
  have hρ := rule.sound hdata
  generalize hU : (if fwd = true then u else u') = U at h
  generalize hU' : (if fwd = true then u' else u) = U' at h
  split at h
  · exact absurd h (by simp)
  rename_i full hfull
  split_ifs at h with hc
  obtain ⟨hwin, hp, hbs⟩ := hc
  simp only [Option.some.injEq] at h
  subst h
  have hl : (full.take p).length = p := by simp [hp]
  have hfull' : full = full.take p ++ bs ++ full.drop (p + bs.length) := by
    conv_lhs => rw [← List.take_append_drop p full, ← List.take_append_drop bs.length (full.drop p)]
    rw [hbs, List.drop_drop, List.append_assoc]
  have hB : BWord.bands (TWord.erase (w.drop (a + U.length))) =
      some (full.take p ++ bs ++ full.drop (p + bs.length)) := by rw [hfull, ← hfull']
  have key := stepX_of_rule (A := w.take a) hρ hB fwd
  rw [hl, hU, hU'] at key
  have hw : w = w.take a ++ U.shiftPos p ++ w.drop (a + U.length) := by
    rw [← hwin, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [← hw] at key
  exact key

/-- The check of a word in one pass from the bottom, carrying the bands: every generator passes `BGenB.admCheck T` on
the bands below it and has its labels in `S`; the bands at the top, or `none` when a generator fails or does not fit.
(`BWord.admCheck` computes the bands below each generator afresh, quadratic in the length of the word.) -/
def BWord.admRun (T : List (L × L × L)) (S : List L) (bs : List L) : BWord L → Option (List L)
  | [] => some bs
  | g :: w => match BWord.admRun T S bs w with
    | none => none
    | some bs' => if (g.admCheck T bs' && g.labels.all fun ℓ => decide (ℓ ∈ S)) = true then g.bands bs' else none

/-- **The one-pass check is the admissibility check**: a word passing it passes `BWord.admCheck` from the same bands,
ends on the bands it returns, and has all its labels in `S`. -/
theorem BWord.admRun_sound (T : List (L × L × L)) (S : List L) (bs : List L) :
    ∀ (w : BWord L) {bs'' : List L}, BWord.admRun T S bs w = some bs'' →
      BWord.bandsFrom bs w = some bs'' ∧ BWord.admCheck T bs w = true ∧ ∀ g ∈ w, ∀ ℓ ∈ g.labels, ℓ ∈ S
  | [], bs'', h => by
    simp only [BWord.admRun, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, by simp⟩
  | g :: w, bs'', h => by
    simp only [BWord.admRun] at h
    split at h
    · exact absurd h (by simp)
    rename_i bs' hw
    split_ifs at h with hc
    obtain ⟨h1, h2, h3⟩ := BWord.admRun_sound T S bs w hw
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    refine ⟨by simp only [BWord.bandsFrom, h1, Option.bind_some, h], ?_, ?_⟩
    · simp only [BWord.admCheck, h2, h1, hc.1, Bool.and_self]
    · intro g' hg' ℓ hℓ
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact hc.2 ℓ hℓ
      · exact h3 g' hg' ℓ hℓ

/-- The check of one word: the admissibility check against the triples `T`, every label in `S` (in one pass,
`BWord.admRun`). -/
def okW (T : List (L × L × L)) (S : List L) (v : BWord L) : Bool :=
  (BWord.admRun T S [] v).isSome

/-- **A chain of moves**, every word reached passing `okW T S`; `none` when a move does not apply or a word fails
the check. -/
def runX (T : List (L × L × L)) (S : List L) : List (MoveX L) → TWord L → Option (TWord L)
  | [], w => some w
  | m :: ms, w =>
    match m.apply w with
    | none => none
    | some w' => if okW T S w'.erase then runX T S ms w' else none

omit [DecidableEq L] in
/-- A chain of moves run in two pieces: the second piece from the word the first one reaches. -/
theorem runX_append [DecidableEq L] (T : List (L × L × L)) (S : List L) (ms₁ ms₂ : List (MoveX L)) (w : TWord L) :
    runX T S (ms₁ ++ ms₂) w = (runX T S ms₁ w).bind (runX T S ms₂) := by
  induction ms₁ generalizing w with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.cons_append, runX]
    split
    · rfl
    · split_ifs
      · exact ih _
      · rfl

omit [DecidableEq L] in
/-- A word passing `okW T S` is admissible with colours at most `N`, under the conditions of `T` and `S`. -/
theorem adm_bound_of_okW [DecidableEq L] (ν : L → ℕ) (N : ℕ) {T : List (L × L × L)} (hT : ∀ v ∈ T, TriOK ν v)
    {S : List L} (hS : ∀ ℓ ∈ S, ν ℓ ≤ N) {v : BWord L} (h : okW T S v = true) :
    BWord.AdmFrom ν [] v ∧ BWord.BoundFrom ν N [] v := by
  simp only [okW, Option.isSome_iff_exists] at h
  obtain ⟨bs'', h⟩ := h
  obtain ⟨-, h1, h2⟩ := BWord.admRun_sound T S [] v h
  exact BWord.adm_bound_of_check ν N T hT S hS h1 h2

/-- **A checked chain keeps the closed value** at a root angle, for every colouring under which the triples `T`
satisfy the parity and triangle conditions and the labels `S` have colours at most `r - 2`. -/
theorem runX_closedVal {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ)
    {T : List (L × L × L)} (hT : ∀ v ∈ T, TriOK ν v) {S : List L} (hS : ∀ ℓ ∈ S, ν ℓ ≤ r - 2) :
    ∀ (ms : List (MoveX L)) {w w' : TWord L}, runX T S ms w = some w' → okW T S w.erase = true →
      closedVal (BWord.eval (aHalf θ₀) ν w.erase) = closedVal (BWord.eval (aHalf θ₀) ν w'.erase)
  | [], w, w', h, _ => by simp only [runX, Option.some.injEq] at h; rw [h]
  | m :: ms, w, w', h, hw => by
    simp only [runX] at h
    split at h
    · exact absurd h (by simp)
    rename_i w₁ h₁
    split_ifs at h with hw₁
    exact (StepX.closedVal_eq (MoveX.apply_sound h₁) hθ₀ hr ν (adm_bound_of_okW ν _ hT hS hw)
      (adm_bound_of_okW ν _ hT hS hw₁)).trans (runX_closedVal hθ₀ hr ν hT hS ms h hw₁)

/-- **Consecutive steps from `w` to `w'`**: each word of the list is one step from the one before it, starting from
`w`, and the last word (or `w` itself, for no steps) is `w'`. -/
def StepPath : TWord L → TWord L → List (TWord L) → Prop
  | w, w', [] => w = w'
  | w, w', v :: vs => StepX w v ∧ StepPath v w' vs

/-- Every word of the list passes the check `okW T S`. -/
def OkAll (T : List (L × L × L)) (S : List L) : List (TWord L) → Prop
  | [] => True
  | v :: vs => okW T S v.erase = true ∧ OkAll T S vs

/-- No steps: the path from a word to itself. -/
theorem StepPath.nil (w : TWord L) : StepPath w w [] := by
  show w = w
  rfl

/-- One step in front of a path. -/
theorem StepPath.cons {w v w' : TWord L} {vs : List (TWord L)} (h : StepX w v) (t : StepPath v w' vs) :
    StepPath w w' (v :: vs) := by
  show StepX w v ∧ StepPath v w' vs
  exact ⟨h, t⟩

/-- Two paths joined at a shared word. -/
theorem StepPath.append : ∀ {ws ws' : List (TWord L)} {w u w' : TWord L}, StepPath w u ws → StepPath u w' ws' →
    StepPath w w' (ws ++ ws')
  | [], _, w, u, _, h, h' => by
    have hu : w = u := h
    subst hu
    exact h'
  | v :: vs, _, _, _, _, h, h' => by
    obtain ⟨h1, h2⟩ := h
    exact StepPath.cons h1 (StepPath.append h2 h')

/-- No words to check. -/
theorem OkAll.nil (T : List (L × L × L)) (S : List L) : OkAll T S [] := trivial

/-- One checked word in front of a list of checked words. -/
theorem OkAll.cons {T : List (L × L × L)} {S : List L} {v : TWord L} {vs : List (TWord L)}
    (h : okW T S v.erase = true) (t : OkAll T S vs) : OkAll T S (v :: vs) := by
  show okW T S v.erase = true ∧ OkAll T S vs
  exact ⟨h, t⟩

/-- Two lists of checked words. -/
theorem OkAll.append {T : List (L × L × L)} {S : List L} : ∀ {ws ws' : List (TWord L)}, OkAll T S ws →
    OkAll T S ws' → OkAll T S (ws ++ ws')
  | [], _, _, h' => h'
  | _ :: _, _, h, h' => by
    obtain ⟨h1, h2⟩ := h
    exact OkAll.cons h1 (OkAll.append h2 h')

/-- **A path of checked steps keeps the closed value** at a root angle, from its first word to its last, for every
colouring under which the triples `T` satisfy the parity and triangle conditions and the labels `S` have colours at
most `r - 2`: the form used when each step and each word is proved on its own. -/
theorem closedVal_eq_of_stepPath {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ)
    {T : List (L × L × L)} (hT : ∀ v ∈ T, TriOK ν v) {S : List L} (hS : ∀ ℓ ∈ S, ν ℓ ≤ r - 2) :
    ∀ (ws : List (TWord L)) (w w' : TWord L), StepPath w w' ws → okW T S w.erase = true → OkAll T S ws →
      closedVal (BWord.eval (aHalf θ₀) ν w.erase) = closedVal (BWord.eval (aHalf θ₀) ν w'.erase)
  | [], w, w', h, _, _ => by
    have h' : w = w' := h
    subst h'
    rfl
  | v :: vs, w, w', h, hw, hok => by
    obtain ⟨hst, hch⟩ := h
    obtain ⟨hv, hok⟩ := hok
    rw [StepX.closedVal_eq hst hθ₀ hr ν (adm_bound_of_okW ν _ hT hS hw) (adm_bound_of_okW ν _ hT hS hv)]
    exact closedVal_eq_of_stepPath hθ₀ hr ν hT hS vs v w' hch hv hok

/-- The word with every crossing tagged (the tags the crossing rules of the walk need). -/
def BWord.tagX (w : BWord L) : TWord L :=
  w.map fun g => (g, match g with | .X _ _ => true | _ => false)

omit [Inhabited L] [DecidableEq L] in
@[simp] theorem BWord.erase_tagX (w : BWord L) : (BWord.tagX w).erase = w := by
  simp [BWord.tagX, TWord.erase, List.map_map, Function.comp_def]

omit [Inhabited L] [DecidableEq L] in
/-- The parity and triangle conditions do not see a cyclic turn of the three bands. -/
theorem TriOK.rot {ν : L → ℕ} {x y e : L} (h : TriOK ν (x, y, e)) : TriOK ν (y, e, x) := by
  obtain ⟨⟨k, hk⟩, h1, h2, h3⟩ := h
  refine ⟨⟨k, ?_⟩, ?_, ?_, ?_⟩ <;> simp only at hk h1 h2 h3 ⊢ <;> omega

/-- The triples a chain from `w` may meet: the vertices of `w`, the three bands of each in all six orders (a turn of a
vertex in the walk lists its bands in another order). -/
def BWord.triPerm (w : BWord L) : List (L × L × L) :=
  (BWord.vtriples [] w).flatMap fun v =>
    [(v.1, v.2.1, v.2.2), (v.2.1, v.1, v.2.2), (v.2.1, v.2.2, v.1), (v.2.2, v.2.1, v.1), (v.2.2, v.1, v.2.1),
      (v.1, v.2.2, v.2.1)]

/-- The labels of `w`. -/
def BWord.labelList (w : BWord L) : List L := w.flatMap BGenB.labels

/-- **The check of a chain between two concrete words**: the first word passes its own check, and the moves lead
from it (crossings tagged) to the second word with the tags the moves leave. -/
def chainCheck (ms : List (MoveX L)) (w : BWord L) (w' : TWord L) : Bool :=
  okW (BWord.triPerm w) (BWord.labelList w) w && (BWord.bandsFrom [] w).isSome &&
    decide (runX (BWord.triPerm w) (BWord.labelList w) ms (BWord.tagX w) = some w')

/-- **A checked chain between two concrete words keeps the closed value**, for every colouring under which the first
word is admissible with colours at most `r - 2`. -/
theorem closedVal_eq_of_check {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ)
    {ms : List (MoveX L)} {w : BWord L} {w' : TWord L} (hc : chainCheck ms w w' = true)
    (hadm : BWord.AdmFrom ν [] w ∧ BWord.BoundFrom ν (r - 2) [] w) :
    closedVal (BWord.eval (aHalf θ₀) ν w) = closedVal (BWord.eval (aHalf θ₀) ν w'.erase) := by
  simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hc
  obtain ⟨⟨hc0, m, hm⟩, hc2⟩ := hc
  have hT : ∀ v ∈ BWord.triPerm w, TriOK ν v := by
    intro v hv
    simp only [BWord.triPerm, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
    obtain ⟨⟨a, b, c⟩, hv', hv⟩ := hv
    have h := BWord.triOK_of_admFrom ν hadm.1 _ hv'
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h
    · exact h.swap
    · exact h.rot
    · exact h.rot.swap
    · exact h.rot.rot
    · exact h.rot.rot.swap
  have hS : ∀ ℓ ∈ BWord.labelList w, ν ℓ ≤ r - 2 := by
    intro ℓ hℓ
    simp only [BWord.labelList, List.mem_flatMap] at hℓ
    obtain ⟨g, hg, hℓ⟩ := hℓ
    exact BWord.BoundFrom.labels_le hadm.2 hm g hg ℓ hℓ
  have := runX_closedVal hθ₀ hr ν hT hS ms hc2 (by simpa using hc0)
  simpa using this

/-! ### Trust checks -/

/-- Non-vacuity: two crossings of opposite senses on the two bands of a cup, cancelled by one checked move, leave the
cup and its cap. -/
example : chainCheck [⟨.cancel 1 1 false true true, 1, 0, true⟩]
    ([.cap 0, .X 0 true, .X 0 false, .cup 0 1] : BWord ℕ) [(.cap 0, false), (.cup 0 1, false)] = true := by
  decide

/-- Control: the same move at the wrong band position does not apply. -/
example : chainCheck [⟨.cancel 1 1 false true true, 1, 1, true⟩]
    ([.cap 0, .X 0 true, .X 0 false, .cup 0 1] : BWord ℕ) [(.cap 0, false), (.cup 0 1, false)] = false := by
  decide

/-- Control: the check compares with the stated final word: another word fails. -/
example : chainCheck [⟨.cancel 1 1 false true true, 1, 0, true⟩]
    ([.cap 0, .X 0 true, .X 0 false, .cup 0 1] : BWord ℕ) [(.cap 0, false), (.cup 0 2, false)] = false := by
  decide

end Lightlike.TemperleyLieb
