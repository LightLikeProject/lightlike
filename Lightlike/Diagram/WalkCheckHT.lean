import Mathlib
import Lightlike.Diagram.WalkCheckPass

/-!
# Checked chains with half-twists

`Lightlike.Diagram.WalkCheckPass` checks chains of window rules, band passes and curls by computation and gives the
closed value of the first word as the product of the recorded curl factors times that of the last. This file adds the
third scaled move of `Lightlike.Diagram.WalkScaled` to such chains, the **half-twist** at a vertex (`HTRule`): a
crossing of the two legs of a vertex `V x y` splitting `e` is the half-twist factor
`htFac (ν x) (ν y) ((ν x + ν y - ν e) / 2)` times the vertex with its legs exchanged, and a crossing of the two bands
entering a dual vertex `W e` is the same factor times the dual vertex alone.

A chain is a list of `MoveH`: a move of `WalkCheckPass` (`MoveH.ofP`) or a half-twist at a list index and a band position,
forward (the crossing removed) or backward (the crossing created). `runH` applies the moves in turn, checks every word
reached against the triples and labels of the first word (`okW`, as `runP` does), checks that the word is closed before
every curl and half-twist move, and records the factors it met (`FacRec`). `closedVal_eq_of_checkH` gives, for every
colouring under which the first word is admissible with colours at most `r - 2`, the closed value of the first word as
the product of the recorded factors (`facProd`) times the closed value of the last word. Half-twist moves are made
steps by `applyWin_spec` and keep the value by `HTStep.closedVal_eq`; the other moves by `MoveP.closedVal_eq`.
-/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

variable {L : Type*} [Inhabited L] [DecidableEq L]

/-! ### The window of a half-twist -/

/-- **The window of a half-twist** with crossing sense `d` and tag `t`, with the bands entering it: at a vertex
`V x y` splitting `e` (`isW = false`, `HTRule.V`) or at a dual vertex `W e` joining `x` and `y` (`HTRule.W`), and the
same window without the crossing. -/
def htData (x y e : L) (d t isW : Bool) : List L × TWord L × TWord L :=
  match isW with
  | false => ([e], [(.X 0 d, t), (.V 0 x y, false)], [(.V 0 y x, false)])
  | true => ([x, y], [(.W 0 e, false), (.X 0 d, t)], [(.W 0 e, false)])

omit [Inhabited L] [DecidableEq L] in
/-- **The data of a half-twist is a half-twist rule.** -/
theorem htData_sound (x y e : L) (d t isW : Bool) :
    HTRule x y e d (htData x y e d t isW).1 (htData x y e d t isW).2.1 (htData x y e d t isW).2.2 := by
  cases isW
  · exact HTRule.V t
  · exact HTRule.W t

/-! ### Recorded factors -/

/-- **A recorded factor**: a curl on the band `ℓ` with sense `d`, or a half-twist of the legs `x`, `y` of `e` with sense
`d`; removed (`fwd = true`) or created. -/
inductive FacRec (L : Type*) where
  | curl (ℓ : L) (d fwd : Bool)
  | ht (x y e : L) (d fwd : Bool)
  deriving DecidableEq

/-- **The value of a recorded factor**: the curl factor or the half-twist factor for a crossing removed, its inverse
for a crossing created. -/
noncomputable def FacRec.val (a : ℂˣ) (ν : L → ℕ) : FacRec L → ℂ
  | .curl ℓ d fwd => if fwd then curlFac a (ν ℓ) d else (curlFac a (ν ℓ) d)⁻¹
  | .ht x y e d fwd =>
    if fwd then htFac a (ν x) (ν y) ((ν x + ν y - ν e) / 2) d else (htFac a (ν x) (ν y) ((ν x + ν y - ν e) / 2) d)⁻¹

/-- **The product of the recorded factors.** -/
noncomputable def facProd (a : ℂˣ) (ν : L → ℕ) (fs : List (FacRec L)) : ℂ :=
  (fs.map (FacRec.val a ν)).prod

omit [Inhabited L] [DecidableEq L] in
@[simp] theorem facProd_nil (a : ℂˣ) (ν : L → ℕ) : facProd a ν ([] : List (FacRec L)) = 1 := rfl

omit [Inhabited L] [DecidableEq L] in
theorem facProd_append (a : ℂˣ) (ν : L → ℕ) (fs fs' : List (FacRec L)) :
    facProd a ν (fs ++ fs') = facProd a ν fs * facProd a ν fs' := by
  simp [facProd, List.map_append, List.prod_append]

omit [Inhabited L] [DecidableEq L] in
/-- Curls recorded as factors have the product of `curlProd`. -/
theorem facProd_curls (a : ℂˣ) (ν : L → ℕ) (cs : List (L × Bool × Bool)) :
    facProd a ν (cs.map fun c => FacRec.curl c.1 c.2.1 c.2.2) = curlProd a ν cs := by
  simp only [facProd, curlProd, List.map_map]
  rfl

/-! ### Moves and chains -/

/-- **One move of a checked chain with half-twists**: a move of `WalkCheckPass`, or a half-twist of the legs `x`, `y` of
`e` (sense `d`, tag `t`, at a vertex or a dual vertex) at the list index `a` and band position `p`, forward (the crossing
removed) or backward. -/
inductive MoveH (L : Type*) where
  | ofP (m : MoveP L)
  | ht (x y e : L) (d t isW : Bool) (a p : ℕ) (fwd : Bool)

/-- The word after a move, `none` when it does not apply. -/
def MoveH.apply : MoveH L → TWord L → Option (TWord L)
  | .ofP m, w => m.apply w
  | .ht x y e d t isW a p fwd, w =>
    if fwd then applyWin (htData x y e d t isW).1 (htData x y e d t isW).2.1 (htData x y e d t isW).2.2 a p w
    else applyWin (htData x y e d t isW).1 (htData x y e d t isW).2.2 (htData x y e d t isW).2.1 a p w

/-- The factors a move records: its curls, or its half-twist. -/
def MoveH.facRec : MoveH L → List (FacRec L)
  | .ofP m => m.curlRec.map fun c => FacRec.curl c.1 c.2.1 c.2.2
  | .ht x y e d _ _ _ _ fwd => [FacRec.ht x y e d fwd]

/-- The extra condition of a move on the word it applies to: a curl or a half-twist needs a closed word. -/
def MoveH.preOK : MoveH L → TWord L → Bool
  | .ofP m, w => m.preOK w
  | .ht .., w => decide (BWord.bands w.erase = some [])

/-- **A checked chain of moves with half-twists**: every word reached passes `okW T S`, every curl and half-twist
applies to a closed word; the result is the last word and the factors recorded, in order. -/
def runH (T : List (L × L × L)) (S : List L) : List (MoveH L) → TWord L → Option (TWord L × List (FacRec L))
  | [], w => some (w, [])
  | m :: ms, w =>
    match m.apply w with
    | none => none
    | some w' =>
      if okW T S w'.erase && m.preOK w then (runH T S ms w').map fun x => (x.1, m.facRec ++ x.2) else none

/-- **One checked move keeps the closed value up to its recorded factors**, when both words are admissible with
colours at most `r - 2`. -/
theorem MoveH.closedVal_eq {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ) {m : MoveH L}
    {w w' : TWord L} (h : m.apply w = some w') (hpre : m.preOK w = true)
    (hw : BWord.AdmFrom ν [] w.erase ∧ BWord.BoundFrom ν (r - 2) [] w.erase)
    (hw' : BWord.AdmFrom ν [] w'.erase ∧ BWord.BoundFrom ν (r - 2) [] w'.erase) :
    closedVal (BWord.eval (aHalf θ₀) ν w.erase) =
      facProd (aHalf θ₀) ν m.facRec * closedVal (BWord.eval (aHalf θ₀) ν w'.erase) := by
  cases m with
  | ofP m =>
    rw [MoveH.facRec, facProd_curls]
    exact MoveP.closedVal_eq hθ₀ hr ν h hpre hw hw'
  | ht x y e d t isW a p fwd =>
    have hcl : BWord.bands w.erase = some [] := by simpa [MoveH.preOK] using hpre
    have hρ := htData_sound x y e d t isW
    cases fwd
    · simp only [MoveH.apply, Bool.false_eq_true, ite_false] at h
      obtain ⟨A, B, l, r', hB, rfl, rfl⟩ := applyWin_spec h
      have hs : HTStep x y e d (A ++ (htData x y e d t isW).2.1.shiftPos l.length ++ B)
          (A ++ (htData x y e d t isW).2.2.shiftPos l.length ++ B) := ⟨A, B, _, _, l, _, r', hρ, hB, rfl, rfl⟩
      have hcl' := hs.bands_eq.trans hcl
      have := HTStep.closedVal_eq hθ₀ hr hs hcl' hw' hw
      simp only [MoveH.facRec, facProd, FacRec.val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, Bool.false_eq_true, ite_false]
      rw [this, ← mul_assoc, inv_mul_cancel₀ (htFac_ne_zero _ _ _ _ _), one_mul]
    · simp only [MoveH.apply, ite_true] at h
      obtain ⟨A, B, l, r', hB, rfl, rfl⟩ := applyWin_spec h
      have hs : HTStep x y e d (A ++ (htData x y e d t isW).2.1.shiftPos l.length ++ B)
          (A ++ (htData x y e d t isW).2.2.shiftPos l.length ++ B) := ⟨A, B, _, _, l, _, r', hρ, hB, rfl, rfl⟩
      have := HTStep.closedVal_eq hθ₀ hr hs hcl hw hw'
      simp only [MoveH.facRec, facProd, FacRec.val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, ite_true]
      exact this

/-- **A checked chain with half-twists keeps the closed value up to the product of its recorded factors**, at a root
angle, for every colouring under which the triples `T` satisfy the parity and triangle conditions and the labels `S`
have colours at most `r - 2`. -/
theorem runH_closedVal {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ)
    {T : List (L × L × L)} (hT : ∀ v ∈ T, TriOK ν v) {S : List L} (hS : ∀ ℓ ∈ S, ν ℓ ≤ r - 2) :
    ∀ (ms : List (MoveH L)) {w w' : TWord L} {fs : List (FacRec L)}, runH T S ms w = some (w', fs) →
      okW T S w.erase = true →
      closedVal (BWord.eval (aHalf θ₀) ν w.erase) =
        facProd (aHalf θ₀) ν fs * closedVal (BWord.eval (aHalf θ₀) ν w'.erase)
  | [], w, w', fs, h, _ => by
    simp only [runH, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | m :: ms, w, w', fs, h, hw => by
    simp only [runH] at h
    split at h
    · exact absurd h (by simp)
    rename_i w₁ h₁
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hw₁, hpre⟩ := hc
    obtain ⟨⟨w₂, fs₂⟩, h₂, hx⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    rw [MoveH.closedVal_eq hθ₀ hr ν h₁ hpre (adm_bound_of_okW ν _ hT hS hw) (adm_bound_of_okW ν _ hT hS hw₁),
      runH_closedVal hθ₀ hr ν hT hS ms h₂ hw₁, facProd_append, mul_assoc]

/-! ### Chains between two concrete words -/

/-- **The check of a chain with half-twists between two concrete words**: the first word passes its own check, and
the moves lead from it (crossings tagged) to the second word, recording the factors `fs`. -/
def chainCheckH (ms : List (MoveH L)) (w : BWord L) (w' : TWord L) (fs : List (FacRec L)) : Bool :=
  okW (BWord.triPerm w) (BWord.labelList w) w && (BWord.bandsFrom [] w).isSome &&
    decide (runH (BWord.triPerm w) (BWord.labelList w) ms (BWord.tagX w) = some (w', fs))

/-- **A checked chain with half-twists between two concrete words**: the closed value of the first word is the product
of the recorded factors times that of the second, for every colouring under which the first word is admissible with
colours at most `r - 2`. -/
theorem closedVal_eq_of_checkH {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ)
    {ms : List (MoveH L)} {w : BWord L} {w' : TWord L} {fs : List (FacRec L)}
    (hc : chainCheckH ms w w' fs = true) (hadm : BWord.AdmFrom ν [] w ∧ BWord.BoundFrom ν (r - 2) [] w) :
    closedVal (BWord.eval (aHalf θ₀) ν w) =
      facProd (aHalf θ₀) ν fs * closedVal (BWord.eval (aHalf θ₀) ν w'.erase) := by
  simp only [chainCheckH, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hc
  obtain ⟨⟨hc0, m, hm⟩, hc2⟩ := hc
  have hS : ∀ ℓ ∈ BWord.labelList w, ν ℓ ≤ r - 2 := by
    intro ℓ hℓ
    simp only [BWord.labelList, List.mem_flatMap] at hℓ
    obtain ⟨g, hg, hℓ⟩ := hℓ
    exact BWord.BoundFrom.labels_le hadm.2 hm g hg ℓ hℓ
  have := runH_closedVal hθ₀ hr ν (BWord.triPerm_triOK hadm.1) hS ms hc2 (by simpa using hc0)
  simpa using this

/-! ### Trust checks -/

/-- Non-vacuity, a half-twist at a vertex: on a theta graph (the band `1` closed by a cup and a cap, its right strand
split into `2`, `3` and joined again), the crossing of the legs `2`, `3` just above the vertex is removed, the legs
exchanged, with the half-twist `(2, 3, 1, true, removed)` recorded. -/
example : chainCheckH [.ht 2 3 1 true true false 2 1 true]
    ([.cap 0, .W 1 1, .X 1 true, .V 1 2 3, .cup 0 1] : BWord ℕ)
    [(.cap 0, false), (.W 1 1, false), (.V 1 3 2, false), (.cup 0 1, false)] [.ht 2 3 1 true true] = true := by
  decide

/-- Non-vacuity, a half-twist at a dual vertex: the same crossing removed just below the dual vertex `W 1 1`, which
then joins the legs `2`, `3` as they leave the vertex. -/
example : chainCheckH [.ht 2 3 1 true true true 1 1 true]
    ([.cap 0, .W 1 1, .X 1 true, .V 1 2 3, .cup 0 1] : BWord ℕ)
    [(.cap 0, false), (.W 1 1, false), (.V 1 2 3, false), (.cup 0 1, false)] [.ht 2 3 1 true true] = true := by
  decide

/-- Non-vacuity, a half-twist created: the backward move puts the crossing back above the vertex, recorded as
created. -/
example : chainCheckH [.ht 2 3 1 true true false 2 1 false]
    ([.cap 0, .W 1 1, .V 1 3 2, .cup 0 1] : BWord ℕ)
    [(.cap 0, false), (.W 1 1, false), (.X 1 true, true), (.V 1 2 3, false), (.cup 0 1, false)]
    [.ht 2 3 1 true false] = true := by
  decide

/-- Control: the same half-twist recorded with the wrong sense fails the check. -/
example : chainCheckH [.ht 2 3 1 true true false 2 1 true]
    ([.cap 0, .W 1 1, .X 1 true, .V 1 2 3, .cup 0 1] : BWord ℕ)
    [(.cap 0, false), (.W 1 1, false), (.V 1 3 2, false), (.cup 0 1, false)] [.ht 2 3 1 false true] = false := by
  decide

/-- Control: the half-twist with the legs named in the wrong order does not apply. -/
example : chainCheckH [.ht 3 2 1 true true false 2 1 true]
    ([.cap 0, .W 1 1, .X 1 true, .V 1 2 3, .cup 0 1] : BWord ℕ)
    [(.cap 0, false), (.W 1 1, false), (.V 1 2 3, false), (.cup 0 1, false)] [.ht 3 2 1 true true] = false := by
  decide

/-- Control: a half-twist on an open word (the closing cap removed) is refused. -/
example : chainCheckH [.ht 2 3 1 true true false 1 1 true]
    ([.W 1 1, .X 1 true, .V 1 2 3, .cup 0 1] : BWord ℕ)
    [(.W 1 1, false), (.V 1 3 2, false), (.cup 0 1, false)] [.ht 2 3 1 true true] = false := by
  decide

/-- A move of `WalkCheckPass` inside a chain with half-twists records its curl: the curl of the non-vacuity check of
`WalkCheckPass`. -/
example : chainCheckH [.ofP (.curl 5 true true false 1 0 true)]
    ([.cap 0, .X 0 true, .jw 0, .jw 1, .cup 0 5] : BWord ℕ)
    [(.cap 0, false), (.jw 0, false), (.jw 1, false), (.cup 0 5, false)] [.curl 5 true true] = true := by
  decide

end Lightlike.TemperleyLieb
