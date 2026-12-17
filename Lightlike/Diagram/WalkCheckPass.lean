import Mathlib
import Lightlike.Diagram.WalkCheck
import Lightlike.Diagram.WalkScaled

/-!
# Checked chains with band passes and curls

`Lightlike.Diagram.WalkCheck` checks chains of window rules of the walk, extra rules and projector rules by
computation and gives equal closed values at a root angle. This file adds two kinds of move to such chains:
* a **band pass** (`PassRule.up`, `PassRule.down`): a band crosses a whole block of generators at once; with a block
  of one crossing this is the third Reidemeister move, with a block of several generators it carries a band past a
  piece of the diagram in one step;
* a **curl** (`CurlRule.cup`, `CurlRule.cap`): a crossing on the two projected legs of a cup or cap is removed (or
  created), which multiplies the closed value by the curl factor `curlFac` (or its inverse).

A chain is a list of `MoveP`: a move of `WalkCheck` (`MoveP.std`), a pass or a curl, each at a list index and a band
position, forward or backward. `runP` applies the moves in turn, checks every word reached against the triples and
labels of the first word (`okW`, as `runX` does), checks that the word is closed before every curl move, and records
the curls it performed. `closedVal_eq_of_checkP` gives, for every colouring under which the first word is admissible
with colours at most `r - 2`, the closed value of the first word as the product of the recorded curl factors times
the closed value of the last word. Moves of `WalkCheck` are checked by `MoveX.apply` and made steps by
`MoveX.apply_sound`, the checked words are made admissible by `adm_bound_of_okW`, and the steps keep the value by
`StepX.closedVal_eq` and `CurlStep.closedVal_eq`.
-/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

variable {L : Type*} [Inhabited L] [DecidableEq L]

/-! ### Windows of a pass and of a curl -/

/-- **The window of a band pass** and its rewrite, with the bands entering it: the band `P` passes the block `u`
(running from the bands `mid` to the bands it leaves) upward (`up = true`, `PassRule.up`) or downward
(`PassRule.down`), crossing every one of its strands in the sense `d`, with crossing tag `t`; `none` when the block
does not run from `mid`. -/
def passData (up : Bool) (P : L) (d t : Bool) (mid : List L) (u : TWord L) : Option (List L × TWord L × TWord L) :=
  match BWord.bandsFrom mid u.erase with
  | none => none
  | some mid' =>
    match up with
    | true => some (P :: mid, (BWord.crossUp 0 mid'.length d).tagAll t ++ u.shiftPos 1,
        u ++ (BWord.crossUp 0 mid.length d).tagAll t)
    | false => some (mid ++ [P], (BWord.crossDown 0 mid'.length d).tagAll t ++ u,
        u.shiftPos 1 ++ (BWord.crossDown 0 mid.length d).tagAll t)

omit [DecidableEq L] in
/-- **The data of a pass is a pass rule.** -/
theorem passData_sound {up : Bool} {P : L} {d t : Bool} {mid : List L} {u : TWord L} {bs : List L}
    {v v' : TWord L} (h : passData up P d t mid u = some (bs, v, v')) : PassRule bs v v' := by
  unfold passData at h
  split at h
  · exact absurd h (by simp)
  rename_i mid' hu
  cases up
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact PassRule.down P d t mid mid' u hu
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact PassRule.up P d t mid mid' u hu

/-- **The window of a curl** on the band `ℓ` with crossing sense `d` and tag `t`, with the bands entering it: on the
legs of a cap (`cap = true`, `CurlRule.cap`) or of a cup (`CurlRule.cup`), and the same window without the
crossing. -/
def curlData (ℓ : L) (d t cap : Bool) : List L × TWord L × TWord L :=
  match cap with
  | true => ([ℓ, ℓ], [(.cap 0, false), (.jw 0, false), (.jw 1, false), (.X 0 d, t)],
      [(.cap 0, false), (.jw 0, false), (.jw 1, false)])
  | false => ([], [(.X 0 d, t), (.jw 0, false), (.jw 1, false), (.cup 0 ℓ, false)],
      [(.jw 0, false), (.jw 1, false), (.cup 0 ℓ, false)])

omit [Inhabited L] [DecidableEq L] in
/-- **The data of a curl is a curl rule.** -/
theorem curlData_sound (ℓ : L) (d t cap : Bool) :
    CurlRule ℓ d (curlData ℓ d t cap).1 (curlData ℓ d t cap).2.1 (curlData ℓ d t cap).2.2 := by
  cases cap
  · exact CurlRule.cup t
  · exact CurlRule.cap t

/-! ### A window rewritten at a list index and a band position -/

/-- **A window rewritten in a word**: the window `U` at list index `a` and band position `p`, on the bands `bs`
there, replaced by `U'`; `none` when the window or the bands below it do not match. This is the computation of
`MoveX.apply` for a window given directly. -/
def applyWin (bs : List L) (U U' : TWord L) (a p : ℕ) (w : TWord L) : Option (TWord L) :=
  match BWord.bands (TWord.erase (w.drop (a + U.length))) with
  | none => none
  | some full =>
    if (w.drop a).take U.length = U.shiftPos p ∧ p ≤ full.length ∧ (full.drop p).take bs.length = bs then
      some (w.take a ++ U'.shiftPos p ++ w.drop (a + U.length))
    else none

omit [DecidableEq L] in
/-- **The shape of a rewritten window**: the word is `A ++ U.shiftPos |l| ++ B` with `B` reaching the bands
`l ++ bs ++ r`, and the result is `A ++ U'.shiftPos |l| ++ B`. -/
theorem applyWin_spec [DecidableEq L] {bs : List L} {U U' : TWord L} {a p : ℕ} {w w' : TWord L}
    (h : applyWin bs U U' a p w = some w') :
    ∃ (A B : TWord L) (l r : List L), BWord.bands B.erase = some (l ++ bs ++ r) ∧
      w = A ++ U.shiftPos l.length ++ B ∧ w' = A ++ U'.shiftPos l.length ++ B := by
  unfold applyWin at h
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
  refine ⟨w.take a, w.drop (a + U.length), full.take p, full.drop (p + bs.length), ?_, ?_, ?_⟩
  · rw [hfull, ← hfull']
  · rw [hl, ← hwin, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  · rw [hl]

/-! ### Moves and chains -/

/-- **One move of a checked chain**: a move of `WalkCheck`, a band pass of the block `u` by the band `P` (upward or
downward, sense `d`, tag `t`, block entering on the bands `mid`), or a curl on the band `ℓ` (sense `d`, tag `t`, on a
cap or a cup); passes and curls at the list index `a` and band position `p`, forward (the rule's left side is the
window) or backward. -/
inductive MoveP (L : Type*) where
  | std (m : MoveX L)
  | pass (up : Bool) (P : L) (d t : Bool) (mid : List L) (u : TWord L) (a p : ℕ) (fwd : Bool)
  | curl (ℓ : L) (d t cap : Bool) (a p : ℕ) (fwd : Bool)

/-- The word after a move, `none` when it does not apply. -/
def MoveP.apply : MoveP L → TWord L → Option (TWord L)
  | .std m, w => m.apply w
  | .pass up P d t mid u a p fwd, w =>
    match passData up P d t mid u with
    | none => none
    | some (bs, v, v') => if fwd then applyWin bs v v' a p w else applyWin bs v' v a p w
  | .curl ℓ d t cap a p fwd, w =>
    if fwd then applyWin (curlData ℓ d t cap).1 (curlData ℓ d t cap).2.1 (curlData ℓ d t cap).2.2 a p w
    else applyWin (curlData ℓ d t cap).1 (curlData ℓ d t cap).2.2 (curlData ℓ d t cap).2.1 a p w

/-- The curl a move performs, as `(band, sense, forward)`; none for the other moves. -/
def MoveP.curlRec : MoveP L → List (L × Bool × Bool)
  | .curl ℓ d _ _ _ _ fwd => [(ℓ, d, fwd)]
  | _ => []

/-- The extra condition of a move on the word it applies to: a curl needs a closed word. -/
def MoveP.preOK : MoveP L → TWord L → Bool
  | .curl .., w => decide (BWord.bands w.erase = some [])
  | _, _ => true

/-- **A checked chain of moves**: every word reached passes `okW T S`, every curl applies to a closed word; the result
is the last word and the curls performed, in order. -/
def runP (T : List (L × L × L)) (S : List L) : List (MoveP L) → TWord L → Option (TWord L × List (L × Bool × Bool))
  | [], w => some (w, [])
  | m :: ms, w =>
    match m.apply w with
    | none => none
    | some w' =>
      if okW T S w'.erase && m.preOK w then (runP T S ms w').map fun x => (x.1, m.curlRec ++ x.2) else none

/-- **The factor of the recorded curls**: `curlFac a (ν ℓ) d` for a curl removed, its inverse for a curl created. -/
noncomputable def curlProd (a : ℂˣ) (ν : L → ℕ) (cs : List (L × Bool × Bool)) : ℂ :=
  (cs.map fun c => if c.2.2 then curlFac a (ν c.1) c.2.1 else (curlFac a (ν c.1) c.2.1)⁻¹).prod

omit [Inhabited L] [DecidableEq L] in
@[simp] theorem curlProd_nil (a : ℂˣ) (ν : L → ℕ) : curlProd a ν ([] : List (L × Bool × Bool)) = 1 := rfl

omit [Inhabited L] [DecidableEq L] in
theorem curlProd_append (a : ℂˣ) (ν : L → ℕ) (cs cs' : List (L × Bool × Bool)) :
    curlProd a ν (cs ++ cs') = curlProd a ν cs * curlProd a ν cs' := by
  simp [curlProd, List.map_append, List.prod_append]

/-- **One checked move keeps the closed value up to its curl factor**, when both words are admissible with colours
at most `r - 2`. -/
theorem MoveP.closedVal_eq {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ) {m : MoveP L}
    {w w' : TWord L} (h : m.apply w = some w') (hpre : m.preOK w = true)
    (hw : BWord.AdmFrom ν [] w.erase ∧ BWord.BoundFrom ν (r - 2) [] w.erase)
    (hw' : BWord.AdmFrom ν [] w'.erase ∧ BWord.BoundFrom ν (r - 2) [] w'.erase) :
    closedVal (BWord.eval (aHalf θ₀) ν w.erase) =
      curlProd (aHalf θ₀) ν m.curlRec * closedVal (BWord.eval (aHalf θ₀) ν w'.erase) := by
  cases m with
  | std m =>
    simp only [MoveP.curlRec, curlProd_nil, one_mul]
    exact StepX.closedVal_eq (MoveX.apply_sound h) hθ₀ hr ν hw hw'
  | pass up P d t mid u a p fwd =>
    simp only [MoveP.curlRec, curlProd_nil, one_mul]
    simp only [MoveP.apply] at h
    split at h
    · exact absurd h (by simp)
    rename_i bs v v' hdata
    have hρ := passData_sound hdata
    cases fwd
    · obtain ⟨A, B, l, r', hB, rfl, rfl⟩ := applyWin_spec h
      exact StepX.closedVal_eq (StepX.pass_rev hρ hB rfl rfl) hθ₀ hr ν hw hw'
    · obtain ⟨A, B, l, r', hB, rfl, rfl⟩ := applyWin_spec h
      exact StepX.closedVal_eq (StepX.pass hρ hB rfl rfl) hθ₀ hr ν hw hw'
  | curl ℓ d t cap a p fwd =>
    have hcl : BWord.bands w.erase = some [] := by simpa [MoveP.preOK] using hpre
    have hρ := curlData_sound ℓ d t cap
    cases fwd
    · simp only [MoveP.apply, Bool.false_eq_true, ite_false] at h
      obtain ⟨A, B, l, r', hB, rfl, rfl⟩ := applyWin_spec h
      have hs : CurlStep ℓ d (A ++ (curlData ℓ d t cap).2.1.shiftPos l.length ++ B)
          (A ++ (curlData ℓ d t cap).2.2.shiftPos l.length ++ B) := ⟨A, B, _, _, l, _, r', hρ, hB, rfl, rfl⟩
      have hcl' := hs.bands_eq.trans hcl
      have := CurlStep.closedVal_eq hθ₀ hr hs hcl' hw' hw
      simp only [MoveP.curlRec, curlProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Bool.false_eq_true, ite_false]
      rw [this, ← mul_assoc, inv_mul_cancel₀ (curlFac_ne_zero _ _ _), one_mul]
    · simp only [MoveP.apply, ite_true] at h
      obtain ⟨A, B, l, r', hB, rfl, rfl⟩ := applyWin_spec h
      have hs : CurlStep ℓ d (A ++ (curlData ℓ d t cap).2.1.shiftPos l.length ++ B)
          (A ++ (curlData ℓ d t cap).2.2.shiftPos l.length ++ B) := ⟨A, B, _, _, l, _, r', hρ, hB, rfl, rfl⟩
      have := CurlStep.closedVal_eq hθ₀ hr hs hcl hw hw'
      simp only [MoveP.curlRec, curlProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        ite_true]
      exact this

/-- **A checked chain keeps the closed value up to the factor of its curls**, at a root angle, for every colouring
under which the triples `T` satisfy the parity and triangle conditions and the labels `S` have colours at most
`r - 2`. -/
theorem runP_closedVal {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ)
    {T : List (L × L × L)} (hT : ∀ v ∈ T, TriOK ν v) {S : List L} (hS : ∀ ℓ ∈ S, ν ℓ ≤ r - 2) :
    ∀ (ms : List (MoveP L)) {w w' : TWord L} {cs : List (L × Bool × Bool)}, runP T S ms w = some (w', cs) →
      okW T S w.erase = true →
      closedVal (BWord.eval (aHalf θ₀) ν w.erase) =
        curlProd (aHalf θ₀) ν cs * closedVal (BWord.eval (aHalf θ₀) ν w'.erase)
  | [], w, w', cs, h, _ => by
    simp only [runP, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | m :: ms, w, w', cs, h, hw => by
    simp only [runP] at h
    split at h
    · exact absurd h (by simp)
    rename_i w₁ h₁
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hw₁, hpre⟩ := hc
    obtain ⟨⟨w₂, cs₂⟩, h₂, hx⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    rw [MoveP.closedVal_eq hθ₀ hr ν h₁ hpre (adm_bound_of_okW ν _ hT hS hw) (adm_bound_of_okW ν _ hT hS hw₁),
      runP_closedVal hθ₀ hr ν hT hS ms h₂ hw₁, curlProd_append, mul_assoc]

/-! ### Chains between two concrete words -/

omit [DecidableEq L] in
/-- Every triple of `BWord.triPerm w` satisfies the parity and triangle conditions when `w` is admissible. -/
theorem BWord.triPerm_triOK {ν : L → ℕ} {w : BWord L} (hadm : BWord.AdmFrom ν [] w) :
    ∀ v ∈ BWord.triPerm w, TriOK ν v := by
  intro v hv
  simp only [BWord.triPerm, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
  obtain ⟨⟨a, b, c⟩, hv', hv⟩ := hv
  have h := BWord.triOK_of_admFrom ν hadm _ hv'
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h
  · exact h.swap
  · exact h.rot
  · exact h.rot.swap
  · exact h.rot.rot
  · exact h.rot.rot.swap

/-- **The check of a chain with passes and curls between two concrete words**: the first word passes its own check,
and the moves lead from it (crossings tagged) to the second word, performing the curls `cs`. -/
def chainCheckP (ms : List (MoveP L)) (w : BWord L) (w' : TWord L) (cs : List (L × Bool × Bool)) : Bool :=
  okW (BWord.triPerm w) (BWord.labelList w) w && (BWord.bandsFrom [] w).isSome &&
    decide (runP (BWord.triPerm w) (BWord.labelList w) ms (BWord.tagX w) = some (w', cs))

/-- **A checked chain with passes and curls between two concrete words**: the closed value of the first word is the
factor of the recorded curls times that of the second, for every colouring under which the first word is admissible
with colours at most `r - 2`. -/
theorem closedVal_eq_of_checkP {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ)
    {ms : List (MoveP L)} {w : BWord L} {w' : TWord L} {cs : List (L × Bool × Bool)}
    (hc : chainCheckP ms w w' cs = true) (hadm : BWord.AdmFrom ν [] w ∧ BWord.BoundFrom ν (r - 2) [] w) :
    closedVal (BWord.eval (aHalf θ₀) ν w) =
      curlProd (aHalf θ₀) ν cs * closedVal (BWord.eval (aHalf θ₀) ν w'.erase) := by
  simp only [chainCheckP, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hc
  obtain ⟨⟨hc0, m, hm⟩, hc2⟩ := hc
  have hS : ∀ ℓ ∈ BWord.labelList w, ν ℓ ≤ r - 2 := by
    intro ℓ hℓ
    simp only [BWord.labelList, List.mem_flatMap] at hℓ
    obtain ⟨g, hg, hℓ⟩ := hℓ
    exact BWord.BoundFrom.labels_le hadm.2 hm g hg ℓ hℓ
  have := runP_closedVal hθ₀ hr ν (BWord.triPerm_triOK hadm.1) hS ms hc2 (by simpa using hc0)
  simpa using this

/-! ### Trust checks -/

/-- Non-vacuity, a pass: the band `1` crosses a block of one crossing of the bands `2` and `3` upward (the third
Reidemeister move), on the bands `[1, 2, 3, 3, 2, 1]` of three nested cups. -/
example : chainCheckP [.pass true 1 true true [2, 3] [(.X 0 true, true)] 0 0 true]
    ([.X 1 true, .X 0 true, .X 1 true, .cup 2 3, .cup 1 2, .cup 0 1] : BWord ℕ)
    [(.X 0 true, true), (.X 1 true, true), (.X 0 true, true), (.cup 2 3, false), (.cup 1 2, false),
      (.cup 0 1, false)] [] = true := by
  decide

/-- Control: the same pass at the wrong band position does not apply. -/
example : chainCheckP [.pass true 1 true true [2, 3] [(.X 0 true, true)] 0 1 true]
    ([.X 1 true, .X 0 true, .X 1 true, .cup 2 3, .cup 1 2, .cup 0 1] : BWord ℕ)
    [(.X 0 true, true), (.X 1 true, true), (.X 0 true, true), (.cup 2 3, false), (.cup 1 2, false),
      (.cup 0 1, false)] [] = false := by
  decide

/-- Control: the pass of the wrong band (the band `2` in place of `1`) does not apply. -/
example : chainCheckP [.pass true 2 true true [2, 3] [(.X 0 true, true)] 0 0 true]
    ([.X 1 true, .X 0 true, .X 1 true, .cup 2 3, .cup 1 2, .cup 0 1] : BWord ℕ)
    [(.X 0 true, true), (.X 1 true, true), (.X 0 true, true), (.cup 2 3, false), (.cup 1 2, false),
      (.cup 0 1, false)] [] = false := by
  decide

/-- Non-vacuity, a curl: a crossing on the projected legs of a cup of `5`, closed by a cap, is removed with the
recorded curl `(5, true, removed)`. -/
example : chainCheckP [.curl 5 true true false 1 0 true]
    ([.cap 0, .X 0 true, .jw 0, .jw 1, .cup 0 5] : BWord ℕ)
    [(.cap 0, false), (.jw 0, false), (.jw 1, false), (.cup 0 5, false)] [(5, true, true)] = true := by
  decide

/-- Control: the same curl recorded with the wrong sense fails the check. -/
example : chainCheckP [.curl 5 true true false 1 0 true]
    ([.cap 0, .X 0 true, .jw 0, .jw 1, .cup 0 5] : BWord ℕ)
    [(.cap 0, false), (.jw 0, false), (.jw 1, false), (.cup 0 5, false)] [(5, false, true)] = false := by
  decide

/-- Control: a curl on an open word (the closing cap removed) is refused. -/
example : chainCheckP [.curl 5 true true false 0 0 true]
    ([.X 0 true, .jw 0, .jw 1, .cup 0 5] : BWord ℕ)
    [(.jw 0, false), (.jw 1, false), (.cup 0 5, false)] [(5, true, true)] = false := by
  decide

/-- Non-vacuity, a curl created: the backward curl move puts the crossing back, recorded as `(5, true, created)`. -/
example : chainCheckP [.curl 5 true true false 1 0 false]
    ([.cap 0, .jw 0, .jw 1, .cup 0 5] : BWord ℕ)
    [(.cap 0, false), (.X 0 true, true), (.jw 0, false), (.jw 1, false), (.cup 0 5, false)]
    [(5, true, false)] = true := by
  decide

end Lightlike.TemperleyLieb
