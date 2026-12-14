import Mathlib
import Lightlike.TemperleyLieb.StrandGraph
import Lightlike.TemperleyLieb.StrandExpansion

/-!
# The strand graph of a word run inside a window of the open strands

A word `D` run on its own, from `n` open strands whose makers are the placeholders `0, …, n - 1` and with its own
generators numbered from `n` (`gRunFrom n D (windowState n)`), gives a local strand graph. Run translated by `s`
inside a larger state, with its generators numbered from `j0`, it gives the same graph relabelled: a placeholder `x`
becomes the maker of the open strand `s + x`, a local generator `n + k` becomes `j0 + k`, and the open strands
outside the window are untouched (`gRunFrom_shift`). So the part of a strand graph made by a box depends only on
the box's word and on the makers of the strands it receives.

Beyond QU2: locality of the strand graph for any word run in a window, used for any boxed or coupon network.
-/

namespace Lightlike.TemperleyLieb

/-- An `if` with a true condition. -/
lemma ite_pos' {α : Sort*} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by simp [h]

/-- An `if` with a false condition. -/
lemma ite_neg' {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by simp [h]

/-- Run a strand word from a given state, its generators numbered from `j0` in the order of application. -/
def gRunFrom (j0 : ℕ) : List SGen → GState → Option GState
  | [], st => some st
  | g :: A, st => (gRunFrom j0 A st).bind (gStep (j0 + A.length) g)

/-- Running a concatenation: first the part applied first, then the rest from its state. -/
theorem gRun_append (A B : List SGen) : gRun (A ++ B) = (gRun B).bind (gRunFrom B.length A) := by
  induction A with
  | nil => simp [gRunFrom]
  | cons g A ih =>
    rw [List.cons_append, gRun, ih, Option.bind_assoc]
    simp only [gRunFrom, List.length_append]
    rw [Nat.add_comm A.length B.length]

/-- The start of a local run: `n` open strands made by the placeholders `0, …, n - 1`, no edges. -/
def windowState (n : ℕ) : GState := ⟨n, fun t => t, []⟩

/-- The relabelling of a local vertex inside a state `st`: placeholders become the makers of the window's strands,
local generators are renumbered from `j0`. -/
def relabel (st : GState) (s n j0 x : ℕ) : ℕ := if x < n then st.src (s + x) else j0 + (x - n)

/-- A local state placed in the window `s, …, s + n - 1` of `st`. -/
def embedState (st : GState) (s n j0 : ℕ) (ls : GState) : GState :=
  ⟨st.len - n + ls.len,
    fun t => if t < s then st.src t else if t < s + ls.len then relabel st s n j0 (ls.src (t - s))
      else st.src (t - ls.len + n),
    ls.edges.map (fun e => (relabel st s n j0 e.1, relabel st s n j0 e.2)) ++ st.edges⟩

/-- Two states are equal when their counts, makers and edges are. -/
lemma GState.ext' {a b : GState} (h1 : a.len = b.len) (h2 : ∀ t, a.src t = b.src t) (h3 : a.edges = b.edges) :
    a = b := by
  cases a; cases b; simp only [GState.mk.injEq] at *; exact ⟨h1, funext h2, h3⟩

/-- The window placed in a state with nothing run yet is the state itself. -/
lemma embedState_window (st : GState) (s n j0 : ℕ) (h : s + n ≤ st.len) :
    embedState st s n j0 (windowState n) = st := by
  refine GState.ext' (by simp [embedState, windowState]; omega) (fun t => ?_) (by simp [embedState, windowState])
  simp only [embedState, windowState, relabel]
  by_cases h1 : t < s
  · simp [h1]
  by_cases h2 : t < s + n
  · simp only [h1, h2, ite_false, ite_true, show t - s < n by omega, show s + (t - s) = t by omega]
  · simp only [h1, h2, ite_false, show t - n + n = t by omega]

/-- **Locality of the strand graph**: a word translated into a window of a state runs as its local run,
relabelled. -/
theorem gRunFrom_shift (st : GState) (s n j0 : ℕ) (hst : s + n ≤ st.len) :
    ∀ (D : List SGen) (ls : GState), gRunFrom n D (windowState n) = some ls →
      gRunFrom j0 (D.map (SGen.shift s)) st = some (embedState st s n j0 ls)
  | [], ls, h => by
    simp only [gRunFrom, Option.some.injEq] at h
    subst h
    simp [gRunFrom, embedState_window st s n j0 hst]
  | g :: D, ls, h => by
    simp only [gRunFrom, Option.bind_eq_some_iff] at h
    obtain ⟨ls', h', hstep⟩ := h
    have ih := gRunFrom_shift st s n j0 hst D ls' h'
    simp only [List.map_cons, gRunFrom, ih, Option.bind_some, List.length_map]
    cases g with
    | cup i =>
      simp only [gStep] at hstep
      split_ifs at hstep with hi
      simp only [Option.some.injEq] at hstep
      subst hstep
      simp only [SGen.shift, gStep, embedState]
      rw [ite_pos' (by omega)]
      congr 1
      refine GState.ext' (by simp; omega) (fun t => ?_) rfl
      simp only [relabel]
      simp only [Nat.sub_sub, Nat.add_comm 2] at *
      split_ifs <;> (try simp_all) <;> omega
    | cap p =>
      simp only [gStep] at hstep
      split_ifs at hstep with hp
      simp only [Option.some.injEq] at hstep
      subst hstep
      simp only [SGen.shift, gStep, embedState]
      rw [ite_pos' (by omega)]
      congr 1
      have hp2 : 2 ≤ ls'.len := by omega
      refine GState.ext' (by simp; omega) (fun t => ?_) ?_
      · simp only
        by_cases h1 : t < p + s
        · have e1 : liftPos (p + s) t = t := by simp [liftPos, h1]
          rw [e1]
          by_cases h2 : t < s
          · simp [h2]
          · have e2 : liftPos p (t - s) = t - s := by unfold liftPos; split_ifs <;> omega
            rw [ite_neg' h2, ite_neg' h2, ite_pos' (show t < s + ls'.len by omega),
              ite_pos' (show t < s + (ls'.len - 2) by omega), e2]
        · have e1 : liftPos (p + s) t = t + 2 := by simp [liftPos, h1]
          rw [e1, ite_neg' (show ¬ t + 2 < s by omega), ite_neg' (show ¬ t < s by omega)]
          by_cases h3 : t < s + (ls'.len - 2)
          · have e2 : liftPos p (t - s) = t + 2 - s := by unfold liftPos; split_ifs <;> omega
            rw [ite_pos' (show t + 2 < s + ls'.len by omega), ite_pos' h3, e2]
          · rw [ite_neg' (show ¬ t + 2 < s + ls'.len by omega), ite_neg' h3]
            congr 1; omega
      · have r1 : relabel st s n j0 (n + D.length) = j0 + D.length := by simp [relabel]
        have hs0 : ∀ u, u < ls'.len → (if s + u < s then st.src (s + u) else if s + u < s + ls'.len then
            relabel st s n j0 (ls'.src (s + u - s)) else st.src (s + u - ls'.len + n)) =
              relabel st s n j0 (ls'.src u) := by
          intro u hu
          rw [ite_neg' (show ¬ s + u < s by omega), ite_pos' (show s + u < s + ls'.len by omega),
            show s + u - s = u by omega]
        have e0 := hs0 p (by omega)
        have e1 := hs0 (p + 1) (by omega)
        rw [show s + p = p + s by omega] at e0
        rw [show s + (p + 1) = p + s + 1 by omega] at e1
        simp only [List.map_cons, List.cons_append, e0, e1, r1]

end Lightlike.TemperleyLieb
