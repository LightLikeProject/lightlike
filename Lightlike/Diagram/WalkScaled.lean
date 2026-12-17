import Mathlib
import Lightlike.Diagram.WalkExtra
import Lightlike.TuraevViro.FreeLoop

/-!
# Walks with scalar steps: the free projected loop

An extended walk (`WalkX`, `Lightlike.Diagram.WalkExtra`) keeps the closed value of a band word. Some moves change it
by a scalar instead. Here such a move is a window rule with its factor (`ScaledRule`), and a chain of extended walks
and scaled steps (`WalkK`) multiplies the closed value by the product of the factors (`WalkK.closedVal_eq`).

The scaled rule here is the removal of a free projected loop: a cup of the band `ℓ`, the projector on one of its legs
and the cap closing it, `[cap i, jw i, cup i ℓ]`, is `Δ_{ν ℓ}` times the empty word on any bands
(`BWord.evalFrom_freeLoop`, from `loop_eq_smul`). Its only hypothesis is that the quantum integers `Δ_j` below the
colour of the loop do not vanish, which holds at a root angle for every colour at most `r - 2`.

The curl on a projected band (the first Reidemeister move, factor `θ(m)^{±1}`) is the other scaled move of the
joins; at a root of unity its operator identity is known only on windows of basis states, so it enters by a limit
argument on the closed word and is not a rule of this file.
-/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

variable {L : Type*} [Inhabited L] [DecidableEq L]

section FreeLoop

variable {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) (l₁ l₂ : List L)

omit [DecidableEq L] in
/-- **A free loop keeps the bands**: `[cap i, jw i, cup i ℓ]` runs from `l₁ ++ l₂` back to `l₁ ++ l₂`, `i = |l₁|`. -/
theorem BWord.bandsFrom_freeLoop (ℓ : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ l₂) [.cap i, .jw i, .cup i ℓ] = BWord.bandsFrom (l₁ ++ l₂) [] := by
  subst hi; box_simp

omit [DecidableEq L] in
/-- **A free projected loop is `Δ` times nothing**: on the bands `l₁ ++ l₂`, `[cap i, jw i, cup i ℓ]` is
`Δ_{ν ℓ}` times the identity, when the quantum integers below `ν ℓ` do not vanish. -/
theorem BWord.evalFrom_freeLoop (ℓ : L) {i : ℕ} (hi : l₁.length = i)
    (hd : ∀ j, j < ν ℓ → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ l₂) [.cap i, .jw i, .cup i ℓ] =
      chebD (loopVal (a ^ 2)) (ν ℓ) • BWord.evalFrom a ν (l₁ ++ l₂) [] := by
  subst hi
  have h := loop_eq_smul (a ^ 2) hd (bandStrands ν l₁)
  box_simp
  simpa [mul_assoc] using h

end FreeLoop

/-! ### Scaled rules and the scaled rewrite -/

/-- **The scaled windows**, at band position `0`, with the bands entering them from below and the factor by which the
first word is the second. -/
inductive ScaledRule {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) : List L → TWord L → TWord L → k → Prop
  /-- A free loop of the band `ℓ` through a projector is `Δ_{ν ℓ}` times nothing. -/
  | loop (ℓ : L) (hd : ∀ j, j < ν ℓ → chebD (loopVal (a ^ 2)) j ≠ 0) :
      ScaledRule a ν [] [(.cap 0, false), (.jw 0, false), (.cup 0 ℓ, false)] [] (chebD (loopVal (a ^ 2)) (ν ℓ))

omit [DecidableEq L] in
/-- A scaled window and its rewrite run from the same bands to the same bands. -/
theorem ScaledRule.bands_spec {k : Type*} [Field k] {a : kˣ} {ν : L → ℕ} {bs : List L} {u u' : TWord L} {c : k}
    (h : ScaledRule a ν bs u u' c) :
    ∃ out, BWord.bandsFrom bs u.erase = some out ∧ BWord.bandsFrom bs u'.erase = some out := by
  cases h; exact ⟨_, rfl, rfl⟩

omit [DecidableEq L] in
/-- **A scaled rule scales the operator of its window.** -/
theorem ScaledRule.evalFrom_window {k : Type*} [Field k] {a : kˣ} {ν : L → ℕ} {bs : List L} {u u' : TWord L} {c : k}
    (h : ScaledRule a ν bs u u' c) : BWord.evalFrom a ν bs u.erase = c • BWord.evalFrom a ν bs u'.erase := by
  cases h with
  | loop ℓ hd => exact BWord.evalFrom_freeLoop a ν [] [] ℓ (i := 0) rfl hd

omit [DecidableEq L] in
/-- **A scaled rule scales the operator**, at any band position. -/
theorem ScaledRule.evalFrom_eq {k : Type*} [Field k] {a : kˣ} {ν : L → ℕ} {bs : List L} {u u' : TWord L} {c : k}
    (h : ScaledRule a ν bs u u' c) (l rr : List L) :
    BWord.evalFrom a ν (l ++ bs ++ rr) (u.shiftPos l.length).erase =
      c • BWord.evalFrom a ν (l ++ bs ++ rr) (u'.shiftPos l.length).erase := by
  obtain ⟨out, h1, h2⟩ := h.bands_spec
  rw [TWord.erase_shiftPos, TWord.erase_shiftPos, BWord.evalFrom_shiftPos _ ν l rr h1,
    BWord.evalFrom_shiftPos _ ν l rr h2, h.evalFrom_window, sh_smul]

omit [DecidableEq L] in
/-- **The scaled rewrite**: if `p`, `p'` run from `bs` to the same bands and `p` is `c` times `p'` there, then
`eval (A ++ p ++ B) = c • eval (A ++ p' ++ B)` for every word `A` and every `B` ending on `bs`. -/
theorem BWord.eval_rewrite_smul {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) {bs out : List L} {p p' : BWord L} {c : k}
    (hp : BWord.bandsFrom bs p = some out) (hp' : BWord.bandsFrom bs p' = some out)
    (he : BWord.evalFrom a ν bs p = c • BWord.evalFrom a ν bs p') (A : BWord L) {B : BWord L}
    (hB : BWord.bands B = some bs) :
    BWord.eval a ν (A ++ p ++ B) = c • BWord.eval a ν (A ++ p' ++ B) := by
  rw [BWord.eval_append a ν (A ++ p) hB, BWord.eval_append a ν (A ++ p') hB, BWord.evalFrom_append a ν A hp,
    BWord.evalFrom_append a ν A hp', he, mul_smul_comm, smul_mul_assoc]

/-- **One scaled step**: a window of `w` at band position `|l|`, on the bands `l ++ bs ++ r`, is rewritten by a scaled
rule with factor `c`, so that `w` is `c` times `w'`. -/
def ScaledStep {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) (w w' : TWord L) (c : k) : Prop :=
  ∃ (A B u u' : TWord L) (l bs r : List L), ScaledRule a ν bs u u' c ∧
    BWord.bands B.erase = some (l ++ bs ++ r) ∧
    w = A ++ u.shiftPos l.length ++ B ∧ w' = A ++ u'.shiftPos l.length ++ B

omit [DecidableEq L] in
/-- **A scaled step scales the value** of the word. -/
theorem ScaledStep.eval_eq {k : Type*} [Field k] {a : kˣ} {ν : L → ℕ} {w w' : TWord L} {c : k}
    (h : ScaledStep a ν w w' c) : BWord.eval a ν w.erase = c • BWord.eval a ν w'.erase := by
  obtain ⟨A, B, u, u', l, bs, r, hρ, hB, rfl, rfl⟩ := h
  obtain ⟨out, h1, h2⟩ := hρ.bands_spec
  have h1' := BWord.bandsFrom_shiftPos l r h1
  have h2' := BWord.bandsFrom_shiftPos l r h2
  rw [← TWord.erase_shiftPos] at h1' h2'
  simp only [TWord.erase_append]
  exact BWord.eval_rewrite_smul a ν h1' h2' (hρ.evalFrom_eq l r) A.erase hB

/-! ### Chains of walks and scaled steps -/

/-- **A scaled walk** from `w` to `w'` with factor `c`, at the root angle `θ₀` of level `r` and the colouring `ν`:
extended walks (each with the admissibility of every word it reaches, the hypothesis of `WalkX.closedVal_eq`) and
scaled steps in either direction (a backward step divides by its factor, which must not vanish). -/
inductive WalkK (r : ℕ) (θ₀ : ℝ) (ν : L → ℕ) : TWord L → TWord L → ℂ → Prop
  /-- The empty chain, factor `1`. -/
  | refl (w : TWord L) : WalkK r θ₀ ν w w 1
  /-- An extended walk, whose reachable words are admissible with colours at most `r - 2`, then a chain. -/
  | walk {w v w' : TWord L} {c : ℂ} (h : WalkX w v)
      (hadm : ∀ u, WalkX w u → BWord.AdmFrom ν [] u.erase ∧ BWord.BoundFrom ν (r - 2) [] u.erase)
      (t : WalkK r θ₀ ν v w' c) : WalkK r θ₀ ν w w' c
  /-- A scaled step forward, then a chain. -/
  | scaled {w v w' : TWord L} {c c' : ℂ} (h : ScaledStep (aHalf θ₀) ν w v c) (t : WalkK r θ₀ ν v w' c') :
      WalkK r θ₀ ν w w' (c * c')
  /-- A scaled step backward, with a nonzero factor, then a chain. -/
  | scaledRev {w v w' : TWord L} {c c' : ℂ} (h : ScaledStep (aHalf θ₀) ν v w c) (hc : c ≠ 0)
      (t : WalkK r θ₀ ν v w' c') : WalkK r θ₀ ν w w' (c⁻¹ * c')

omit [DecidableEq L] in
/-- **A scaled walk multiplies the closed value by its factor** at a root angle: the closed value of `w` is `c` times
that of `w'`. -/
theorem WalkK.closedVal_eq {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {ν : L → ℕ} {w w' : TWord L}
    {c : ℂ} (h : WalkK r θ₀ ν w w' c) :
    closedVal (BWord.eval (aHalf θ₀) ν w.erase) = c * closedVal (BWord.eval (aHalf θ₀) ν w'.erase) := by
  induction h with
  | refl => rw [one_mul]
  | walk h hadm _ ih => rw [h.closedVal_eq hθ₀ hr ν hadm, ih]
  | scaled h _ ih => rw [h.eval_eq, closedVal_smul, ih, mul_assoc]
  | @scaledRev w v w' c c' h hc _ ih =>
    have e := congrArg closedVal h.eval_eq
    rw [closedVal_smul] at e
    rw [mul_assoc, ← ih, e, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-! ### Trust checks -/

omit [DecidableEq L] in
/-- Non-vacuity: a free projected loop is a scaled walk to the empty word with factor `Δ_{ν ℓ}`, so its closed value
is `Δ_{ν ℓ}`. -/
example {r : ℕ} {θ₀ : ℝ} (ν : L → ℕ) (ℓ : L)
    (hd : ∀ j, j < ν ℓ → chebD (loopVal ((aHalf θ₀) ^ 2)) j ≠ 0) :
    WalkK r θ₀ ν [(.cap 0, false), (.jw 0, false), (.cup 0 ℓ, false)] [] (chebD (loopVal ((aHalf θ₀) ^ 2)) (ν ℓ) * 1) :=
  .scaled ⟨[], [], _, _, [], [], [], ScaledRule.loop ℓ hd, rfl, rfl, rfl⟩ (.refl _)

omit [DecidableEq L] in
/-- Control: the factor of a loop window is forced; a loop window with any other factor is no scaled rule. -/
example {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) (ℓ : L) {bs : List L} {c : k}
    (h : ScaledRule a ν bs [(.cap 0, false), (.jw 0, false), (.cup 0 ℓ, false)] [] c) :
    c = chebD (loopVal (a ^ 2)) (ν ℓ) := by
  cases h; rfl

end Lightlike.TemperleyLieb
