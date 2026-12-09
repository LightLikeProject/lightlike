import Mathlib
import Lightlike.TemperleyLieb.BandWord

/-!
# Relabelling a band word

A band word (`BWord`, `BandWord.lean`) reads its colouring `ν` only through the labels of its bands. Replacing every
label `ℓ` by `f ℓ` (`BWord.relabel`) and evaluating at `ν` is the same as evaluating the original word at `ν ∘ f`
(`BWord.eval_relabel`), and the bands are relabelled the same way (`BWord.bands_relabel`), for any `f` that keeps the
default label (the label read off the end of a list; the bands need no condition).

Use beyond any single computation: a symmetry of a colouring (a permutation of the faces of a complex, a reflection of
a state sum) acts on a drawing of a network by relabelling its word; the drawing is unchanged, so any identity of the
word at one colouring transfers to the relabelled word at the permuted colouring.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k] {L L' : Type*} [Inhabited L] [Inhabited L']

/-- A generator with every label `ℓ` replaced by `f ℓ`. -/
def BGenB.relabel (f : L → L') : BGenB L → BGenB L'
  | .cup i ℓ => .cup i (f ℓ)
  | .cap i => .cap i
  | .jw i => .jw i
  | .V i x y => .V i (f x) (f y)
  | .W i e => .W i (f e)
  | .X i d => .X i d

/-- A band word with every label `ℓ` replaced by `f ℓ`. -/
def BWord.relabel (f : L → L') (w : BWord L) : BWord L' := w.map (BGenB.relabel f)

lemma getD_map_default {f : L → L'} (hf : f default = default) (bs : List L) (i : ℕ) :
    (bs.map f).getD i default = f (bs.getD i default) := by
  rw [← hf, List.getD_map]

omit [Inhabited L] [Inhabited L'] in
lemma getD_map_lt (f : L → L') {bs : List L} {i : ℕ} (h : i < bs.length) (d : L) (d' : L') :
    (bs.map f).getD i d' = f (bs.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]

lemma BGenB.bands_relabel (f : L → L') (g : BGenB L) (bs : List L) :
    (g.relabel f).bands (bs.map f) = (g.bands bs).map (List.map f) := by
  cases g with
  | X i d =>
    simp only [BGenB.relabel, BGenB.bands, List.length_map]
    split_ifs with h
    · simp only [Option.map_some, List.map_append, List.map_take, List.map_drop, List.map_cons, List.map_nil,
        getD_map_lt f h (bs.getD i default), getD_map_lt f (by omega : i < bs.length) default]
    · rfl
  | _ => simp only [BGenB.relabel, BGenB.bands, List.length_map]; split_ifs <;> simp [List.map_take, List.map_drop]

lemma BGenB.op_relabel (a : kˣ) (ν : L' → ℕ) {f : L → L'} (hf : f default = default) (g : BGenB L)
    (bs : List L) : (g.relabel f).op a ν (bs.map f) = g.op a (ν ∘ f) bs := by
  have hs : ∀ i, strandsBelow ν (bs.map f) i = strandsBelow (ν ∘ f) bs i := fun i => by
    simp [strandsBelow, List.map_take, List.map_map]
  cases g <;> simp only [BGenB.relabel, BGenB.op, hs, getD_map_default hf, Function.comp_apply]

/-- The bands of a relabelled word are the relabelled bands. -/
theorem BWord.bands_relabel (f : L → L') :
    ∀ w : BWord L, BWord.bands (w.relabel f) = (BWord.bands w).map (List.map f)
  | [] => rfl
  | g :: w => by
    simp only [BWord.relabel, List.map_cons, BWord.bands] at *
    rw [show List.map (BGenB.relabel f) w = BWord.relabel f w from rfl, BWord.bands_relabel f w]
    cases BWord.bands w <;> simp [BGenB.bands_relabel f]

/-- **A relabelled band word evaluates at `ν` as the word at `ν ∘ f`**, for a relabelling keeping the default label. -/
theorem BWord.eval_relabel (a : kˣ) (ν : L' → ℕ) {f : L → L'} (hf : f default = default) :
    ∀ w : BWord L, BWord.eval a ν (w.relabel f) = BWord.eval a (ν ∘ f) w
  | [] => rfl
  | g :: w => by
    simp only [BWord.relabel, List.map_cons, BWord.eval] at *
    rw [show List.map (BGenB.relabel f) w = BWord.relabel f w from rfl, BWord.bands_relabel f w,
      BWord.eval_relabel a ν hf w]
    cases BWord.bands w <;> simp [BGenB.op_relabel a ν hf]

/-- Non-vacuity: relabelling a cup closed by its cap by `n ↦ n + 1` keeps the word closed. -/
example : BWord.bands (BWord.relabel (fun n : ℕ => n + 1) [.cap 0, .cup 0 0]) = some [] := by decide

end Lightlike.TemperleyLieb
