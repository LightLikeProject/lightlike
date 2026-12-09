import Mathlib
import Lightlike.Diagram.BandBoxRewrite
import Lightlike.Diagram.BandCrossQuarter

/-!
# Chains of box turns in band words

A vertex box of a band word can be turned by bending one of its legs (`BWord.eval_boxV1`, `eval_boxV2`, `eval_boxW1`,
`eval_boxW2`): a dual vertex `W` becomes a vertex `V` with a cap, a vertex `V` becomes a dual vertex `W` with a cup.
A crossing can be turned a quarter (`BWord.eval_crossQuarter`). `BTurn.at t w k` applies the turn `t` to the generator
`k` of `w` (list position, the head acting last), reading the bands below it from the word; `BWord.turnChain T steps w`
applies a list of turns, each vertex turn at a vertex whose three bands are listed in `T`. `BWord.eval_turnChain`: when
every listed vertex satisfies the parity and triangle conditions and the projectors are defined, the operator of the
word is unchanged along the chain. A chain is a certificate: it is found outside Lean and checked by evaluating
`turnChain` in the kernel, so no rewriting is done by hand.

For: putting two drawings of one network into the same vertex and crossing frames before comparing their maps
(`BWord.map` records the kind and the port order of every box).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k] {L : Type*} [Inhabited L] [DecidableEq L]

/-- The four box turns of a vertex: `V1`, `V2` turn a dual vertex into a vertex with a cap (its left or right input
bent down), `W1`, `W2` turn a vertex into a dual vertex with a cup (its left or right output bent up); `Q` turns a
crossing a quarter. -/
inductive BTurn
  | V1 | V2 | W1 | W2 | Q
  deriving DecidableEq, Repr

/-- The widths of the bands `x`, `y`, `e` of a vertex satisfy the parity and triangle conditions. -/
def TriOK (ν : L → ℕ) (v : L × L × L) : Prop :=
  Even (ν v.1 + ν v.2.1 + ν v.2.2) ∧ ν v.2.2 ≤ ν v.1 + ν v.2.1 ∧ ν v.1 ≤ ν v.2.1 + ν v.2.2 ∧
    ν v.2.1 ≤ ν v.1 + ν v.2.2

/-- The turn `t` at the generator `k` of `w`: the word with that box replaced by the bent piece, and for a vertex the
bands `(x, y, e)` of the vertex, in the order of `eval_boxV1` … `eval_boxW2`; `none` when the turn does not apply. -/
def BTurn.at (t : BTurn) (w : BWord L) (k : ℕ) : Option (BWord L × Option (L × L × L)) :=
  match BWord.bands (w.drop (k + 1)), w[k]? with
  | some bs, some (.W i o) =>
    if i + 1 < bs.length then
      match t with
      | .V1 => some (w.take k ++ [.cap i, .V (i + 1) (bs.getD i default) o] ++ w.drop (k + 1),
          some (bs.getD i default, o, bs.getD (i + 1) default))
      | .V2 => some (w.take k ++ [.cap (i + 1), .V i o (bs.getD (i + 1) default)] ++ w.drop (k + 1),
          some (o, bs.getD (i + 1) default, bs.getD i default))
      | _ => none
    else none
  | some bs, some (.V i x y) =>
    if i < bs.length then
      match t with
      | .W1 => some (w.take k ++ [.W (i + 1) y, .cup i x] ++ w.drop (k + 1), some (x, bs.getD i default, y))
      | .W2 => some (w.take k ++ [.W i x, .cup (i + 1) y] ++ w.drop (k + 1), some (bs.getD i default, y, x))
      | _ => none
    else none
  | some bs, some (.X i d) =>
    if i + 1 < bs.length then
      match t with
      | .Q => some (w.take k ++ [.cap (i + 2), .X (i + 1) (!d), .cup i (bs.getD (i + 1) default)] ++ w.drop (k + 1),
          none)
      | _ => none
    else none
  | _, _ => none

/-- The side condition of a turn: a vertex turn needs its vertex listed in `T`, a quarter turn nothing. -/
def turnOK (T : List (L × L × L)) : Option (L × L × L) → Bool
  | some v => decide (v ∈ T)
  | none => true

/-- A chain of turns `(t, k)`, each at a vertex listed in `T`; `none` as soon as a turn does not apply. -/
def BWord.turnChain (T : List (L × L × L)) : List (BTurn × ℕ) → BWord L → Option (BWord L)
  | [], w => some w
  | (t, j) :: s, w =>
    match t.at w j with
    | some (w', v) => if turnOK T v then BWord.turnChain T s w' else none
    | none => none

omit [Inhabited L] [DecidableEq L] in
lemma word_split {w : BWord L} {j : ℕ} {g : BGenB L} (hg : w[j]? = some g) :
    w = w.take j ++ [g] ++ w.drop (j + 1) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hg
  rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hj, List.take_append_drop]

omit [DecidableEq L] in
lemma bands_split2 {bs : List L} {i : ℕ} (h : i + 1 < bs.length) :
    bs = bs.take i ++ bs.getD i default :: bs.getD (i + 1) default :: bs.drop (i + 2) := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h]
  conv_lhs => rw [← List.take_append_drop i bs, List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons h]

omit [DecidableEq L] in
lemma bands_split1 {bs : List L} {i : ℕ} (h : i < bs.length) :
    bs = bs.take i ++ bs.getD i default :: bs.drop (i + 1) := by
  rw [List.getD_eq_getElem _ _ h]
  conv_lhs => rw [← List.take_append_drop i bs, List.drop_eq_getElem_cons h]

omit [DecidableEq L] in
/-- **One turn keeps the operator**. -/
theorem BTurn.eval_at (a : kˣ) (ν : L → ℕ) (hd : ∀ ℓ : L, ∀ j, j < ν ℓ → chebD (loopVal (a ^ 2)) j ≠ 0)
    {t : BTurn} {w w' : BWord L} {j : ℕ} {v : Option (L × L × L)} (h : t.at w j = some (w', v))
    (hv : ∀ u, v = some u → TriOK ν u) :
    BWord.eval a ν w' = BWord.eval a ν w := by
  unfold BTurn.at at h
  split at h
  · rename_i bs i o hB hg
    split_ifs at h with hi
    have hl : (bs.take i).length = i := by simp; omega
    have hsplit := bands_split2 hi
    rw [word_split hg]
    cases t <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · obtain ⟨hp, h1, h2, h3⟩ := hv _ rfl
      exact BWord.eval_boxV1 a ν _ _ _ _ _ hl hp h1 h2 h3 (hd _) _ (by rw [hB, ← hsplit])
    · obtain ⟨hp, h1, h2, h3⟩ := hv _ rfl
      exact BWord.eval_boxV2 a ν _ _ _ _ _ hl hp h1 h2 h3 (hd _) _ (by rw [hB, ← hsplit])
  · rename_i bs i x y hB hg
    split_ifs at h with hi
    have hl : (bs.take i).length = i := by simp; omega
    have hsplit := bands_split1 hi
    rw [word_split hg]
    cases t <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · obtain ⟨hp, h1, h2, h3⟩ := hv _ rfl
      exact BWord.eval_boxW1 a ν _ _ _ _ _ hl hp h1 h2 h3 (hd _) _ (by rw [hB, ← hsplit])
    · obtain ⟨hp, h1, h2, h3⟩ := hv _ rfl
      exact BWord.eval_boxW2 a ν _ _ _ _ _ hl hp h1 h2 h3 (hd _) _ (by rw [hB, ← hsplit])
  · rename_i bs i d hB hg
    split_ifs at h with hi
    have hl : (bs.take i).length = i := by simp; omega
    have hsplit := bands_split2 hi
    rw [word_split hg]
    cases t <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (BWord.eval_crossQuarter a ν _ _ _ _ d hl _ (by rw [hB, ← hsplit])).symm
  · simp at h

/-- **A chain of turns keeps the operator**: if every vertex listed in `T` satisfies the parity and triangle
conditions and the projectors of every band are defined, `turnChain T steps w = some w'` gives
`eval w' = eval w`. -/
theorem BWord.eval_turnChain (a : kˣ) (ν : L → ℕ) (T : List (L × L × L)) (hT : ∀ v ∈ T, TriOK ν v)
    (hd : ∀ ℓ : L, ∀ j, j < ν ℓ → chebD (loopVal (a ^ 2)) j ≠ 0) :
    ∀ (steps : List (BTurn × ℕ)) (w w' : BWord L), BWord.turnChain T steps w = some w' →
      BWord.eval a ν w' = BWord.eval a ν w
  | [], w, w', h => by simp only [BWord.turnChain, Option.some.injEq] at h; rw [h]
  | (t, j) :: s, w, w', h => by
    simp only [BWord.turnChain] at h
    split at h
    · rename_i w₁ v hat
      split_ifs at h with hv
      refine (BWord.eval_turnChain a ν T hT hd s w₁ w' h).trans (BTurn.eval_at a ν hd hat fun u hu => hT u ?_)
      subst hu; simpa [turnOK] using hv
    · simp at h

/-- Non-vacuity: a theta network `[cap 0, W 0 3, V 1 1 2, cup 0 0]` with its dual vertex turned into a vertex and a
cap. -/
example : BWord.turnChain [((0 : ℕ), 3, 1)] [(.V1, 1)] ([.cap 0, .W 0 3, .V 1 1 2, .cup 0 0] : BWord ℕ) =
    some [.cap 0, .cap 0, .V 1 0 3, .V 1 1 2, .cup 0 0] := rfl

/-- Non-vacuity: a crossing on a closed pair of bands turned a quarter (no vertex condition). -/
example : BWord.turnChain ([] : List (ℕ × ℕ × ℕ)) [(.Q, 2)] ([.cap 0, .cap 1, .X 0 true, .cup 1 1, .cup 0 0] : BWord ℕ) =
    some [.cap 0, .cap 1, .cap 2, .X 1 false, .cup 0 1, .cup 1 1, .cup 0 0] := rfl

/-- Control: a turn at a vertex not listed in `T` is refused. -/
example : BWord.turnChain [((0 : ℕ), 3, 2)] [(.V1, 1)] ([.cap 0, .W 0 3, .V 1 1 2, .cup 0 0] : BWord ℕ) = none := rfl

end Lightlike.TemperleyLieb
