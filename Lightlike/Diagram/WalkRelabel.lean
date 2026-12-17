import Mathlib
import Lightlike.Diagram.WalkCheck

/-!
# Relabelling the bands of a word

A chain of window steps is cheapest to check with labels that the kernel compares fast (natural numbers), while the
words it is about may carry other labels (sets of faces, say). This file moves a checked chain along a map of labels
`f : L → M` that sends the default label to the default label:

* `BWord.mapLab f` relabels every band of a word;
* the bands after a relabelled word are the relabelled bands (`BWord.bands_mapLab`, `BWord.bandsFrom_mapLab`);
* its operator at a colouring `ν` of `M` is the operator of the word at `ν ∘ f` (`BWord.eval_mapLab`), and the same
  holds for the conditions of a Temperley–Lieb word (`BWord.admFrom_mapLab`);
* **`closedVal_mapLab_eq_of_stepPath`**: a path of checked steps between two words with labels in `L` gives equal
  closed values for the relabelled words, at every colouring of `M` under which the relabelled first word is
  admissible with colours at most `r - 2`.

The hypothesis `f default = default` is used where a generator reads a band past the end of its list (the junk value
`default`): the operator of a generator that does not fit is computed with it.
-/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

variable {k : Type*} [Field k] {L M : Type*} [Inhabited L] [Inhabited M]

/-- The generator with each of its labels sent through `f`. -/
def BGenB.mapLab (f : L → M) : BGenB L → BGenB M
  | .cup i ℓ => .cup i (f ℓ)
  | .cap i => .cap i
  | .jw i => .jw i
  | .V i x y => .V i (f x) (f y)
  | .W i e => .W i (f e)
  | .X i d => .X i d

/-- The word with each of its labels sent through `f`. -/
def BWord.mapLab (f : L → M) (w : BWord L) : BWord M := w.map (BGenB.mapLab f)

omit [Inhabited L] [Inhabited M] in
@[simp] theorem BWord.mapLab_nil (f : L → M) : BWord.mapLab f [] = [] := rfl

omit [Inhabited L] [Inhabited M] in
@[simp] theorem BWord.mapLab_cons (f : L → M) (g : BGenB L) (w : BWord L) :
    BWord.mapLab f (g :: w) = g.mapLab f :: BWord.mapLab f w := rfl

/-- Reading a band of a relabelled list, the default sent to the default. -/
theorem getD_map_default {f : L → M} (hf : f default = default) (bs : List L) (i : ℕ) :
    (bs.map f).getD i default = f (bs.getD i default) := by
  rw [← hf, List.getD_map]

/-- The bands after a relabelled generator are the relabelled bands. -/
theorem BGenB.bands_mapLab {f : L → M} (hf : f default = default) (g : BGenB L) (bs : List L) :
    (g.mapLab f).bands (bs.map f) = (g.bands bs).map (List.map f) := by
  cases g <;> simp only [BGenB.mapLab, BGenB.bands, List.length_map] <;> split_ifs <;>
    (try simp only [getD_map_default hf, List.getD_map]) <;> simp [List.map_take, List.map_drop]

/-- The bands after a relabelled word run from relabelled bands are the relabelled bands. -/
theorem BWord.bandsFrom_mapLab {f : L → M} (hf : f default = default) (bs : List L) :
    ∀ w : BWord L, (BWord.mapLab f w).bandsFrom (bs.map f) = (w.bandsFrom bs).map (List.map f)
  | [] => rfl
  | g :: w => by
    rw [BWord.mapLab_cons, BWord.bandsFrom, BWord.bandsFrom, BWord.bandsFrom_mapLab hf bs w]
    cases BWord.bandsFrom bs w with
    | none => rfl
    | some cs => simp [BGenB.bands_mapLab hf]

/-- The bands after a relabelled word are the relabelled bands. -/
theorem BWord.bands_mapLab {f : L → M} (hf : f default = default) (w : BWord L) :
    (BWord.mapLab f w).bands = w.bands.map (List.map f) := by
  rw [BWord.bands_eq_bandsFrom, BWord.bands_eq_bandsFrom, ← BWord.bandsFrom_mapLab hf [] w]
  rfl

omit [Inhabited L] [Inhabited M] in
/-- The strands below a band of a relabelled list, at `ν`, are those at `ν ∘ f`. -/
theorem strandsBelow_map (f : L → M) (ν : M → ℕ) (bs : List L) (i : ℕ) :
    strandsBelow ν (bs.map f) i = strandsBelow (ν ∘ f) bs i := by
  simp [strandsBelow, List.map_take, List.map_map]

/-- The operator of a relabelled generator at `ν` is the operator of the generator at `ν ∘ f`. -/
theorem BGenB.op_mapLab {f : L → M} (hf : f default = default) (a : kˣ) (ν : M → ℕ) (g : BGenB L)
    (bs : List L) : (g.mapLab f).op a ν (bs.map f) = g.op a (ν ∘ f) bs := by
  cases g <;> simp only [BGenB.mapLab, BGenB.op, strandsBelow_map, getD_map_default hf, Function.comp_apply]

/-- **The operator of a relabelled word** at `ν` is the operator of the word at `ν ∘ f`. -/
theorem BWord.eval_mapLab {f : L → M} (hf : f default = default) (a : kˣ) (ν : M → ℕ) :
    ∀ w : BWord L, BWord.eval a ν (BWord.mapLab f w) = BWord.eval a (ν ∘ f) w
  | [] => rfl
  | g :: w => by
    rw [BWord.mapLab_cons, BWord.eval, BWord.eval, BWord.eval_mapLab hf a ν w, BWord.bands_mapLab hf w]
    cases BWord.bands w with
    | none => rfl
    | some cs => simp [BGenB.op_mapLab hf]

/-- The conditions of a relabelled generator at `ν` are those of the generator at `ν ∘ f`. -/
theorem BGenB.adm_mapLab {f : L → M} (hf : f default = default) (ν : M → ℕ) (g : BGenB L) (bs : List L) :
    (g.mapLab f).Adm ν (bs.map f) ↔ g.Adm (ν ∘ f) bs := by
  cases g <;> simp only [BGenB.mapLab, BGenB.Adm, getD_map_default hf, Function.comp_apply]

/-- **A relabelled word is admissible at `ν`** exactly when the word is admissible at `ν ∘ f`. -/
theorem BWord.admFrom_mapLab {f : L → M} (hf : f default = default) (ν : M → ℕ) (bs : List L) :
    ∀ w : BWord L, BWord.AdmFrom ν (bs.map f) (BWord.mapLab f w) ↔ BWord.AdmFrom (ν ∘ f) bs w
  | [] => Iff.rfl
  | g :: w => by
    rw [BWord.mapLab_cons, BWord.AdmFrom, BWord.AdmFrom, BWord.admFrom_mapLab hf ν bs w,
      BWord.bandsFrom_mapLab hf bs w]
    cases BWord.bandsFrom bs w with
    | none => simp
    | some cs => simp [BGenB.adm_mapLab hf]

omit [Inhabited L] [Inhabited M] in
/-- The labels of a relabelled generator are the relabelled labels. -/
theorem BGenB.labels_mapLab (f : L → M) (g : BGenB L) : (g.mapLab f).labels = g.labels.map f := by
  cases g <;> rfl

/-- **A checked path keeps the closed value of the relabelled words.** A path of steps `ws` from `b₀` to `b` (labels
in `L`) whose first word and whose words pass `okW T S`, with `T` among the triples of the first word in any order
and `S` among its labels, gives equal closed values for the relabelled first and last words at a root angle, for
every colouring `ν` of `M` under which the relabelled first word is admissible with colours at most `r - 2`. -/
theorem closedVal_mapLab_eq_of_stepPath [DecidableEq L] {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    {f : L → M} (hf : f default = default) (ν : M → ℕ) {b₀ b : TWord L} {ws : List (TWord L)}
    {T : List (L × L × L)} {S : List L} (hTsub : ∀ v ∈ T, v ∈ BWord.triPerm b₀.erase)
    (hSsub : ∀ ℓ ∈ S, ℓ ∈ BWord.labelList b₀.erase)
    (hp : StepPath b₀ b ws) (h₀ : okW T S b₀.erase = true) (hok : OkAll T S ws)
    (hadm : BWord.AdmFrom ν [] (BWord.mapLab f b₀.erase) ∧
      BWord.BoundFrom ν (r - 2) [] (BWord.mapLab f b₀.erase)) :
    closedVal (BWord.eval (aHalf θ₀) ν (BWord.mapLab f b₀.erase)) =
      closedVal (BWord.eval (aHalf θ₀) ν (BWord.mapLab f b.erase)) := by
  rw [BWord.eval_mapLab hf, BWord.eval_mapLab hf]
  have hadm' : BWord.AdmFrom (ν ∘ f) [] b₀.erase :=
    (BWord.admFrom_mapLab hf ν [] b₀.erase).1 hadm.1
  have hT : ∀ v ∈ T, TriOK (ν ∘ f) v := by
    intro v hv
    have hv := hTsub v hv
    simp only [BWord.triPerm, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
    obtain ⟨⟨x, y, z⟩, hv', hv⟩ := hv
    have h := BWord.triOK_of_admFrom (ν ∘ f) hadm' _ hv'
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h
    · exact h.swap
    · exact h.rot
    · exact h.rot.swap
    · exact h.rot.rot
    · exact h.rot.rot.swap
  have h₀' : (BWord.admRun T S [] b₀.erase).isSome = true := h₀
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 h₀'
  have hb := (BWord.admRun_sound T S [] b₀.erase hm).1
  have hb' : BWord.bandsFrom [] (BWord.mapLab f b₀.erase) = some (m.map f) := by
    have := BWord.bandsFrom_mapLab hf [] b₀.erase
    simpa [hb] using this
  have hS : ∀ ℓ ∈ S, (ν ∘ f) ℓ ≤ r - 2 := by
    intro ℓ hℓ
    have hℓ := hSsub ℓ hℓ
    simp only [BWord.labelList, List.mem_flatMap] at hℓ
    obtain ⟨g, hg, hℓ⟩ := hℓ
    exact BWord.BoundFrom.labels_le hadm.2 hb' (g.mapLab f)
      (show g.mapLab f ∈ b₀.erase.map (BGenB.mapLab f) from List.mem_map.2 ⟨g, hg, rfl⟩) (f ℓ)
      (by rw [BGenB.labels_mapLab]; exact List.mem_map.2 ⟨ℓ, hℓ, rfl⟩)
  exact closedVal_eq_of_stepPath hθ₀ hr (ν ∘ f) hT hS ws b₀ b hp h₀ hok

/-! ### Trust checks -/

/-- Non-vacuity: relabelling a cup, a vertex and a crossing by doubling relabels the bands after them. -/
example : BWord.bands (BWord.mapLab (fun n : ℕ => 2 * n) ([.X 0 true, .V 0 1 2, .cup 0 3] : BWord ℕ)) =
    some [4, 2, 6] := by decide

/-- The relabelled bands are those of `BWord.bands_mapLab`: here the bands of the word itself are `[2, 1, 3]`
(the cup makes `[3, 3]`, the vertex splits the first band into `1, 2`, the crossing swaps the first two). -/
example : BWord.bands ([.X 0 true, .V 0 1 2, .cup 0 3] : BWord ℕ) = some [2, 1, 3] := by decide

/-- A wrong map is seen: relabelling by a constant identifies two labels, and the relabelled word is a different
word (the triple `(1, 2, 3)` of the vertex becomes `(0, 0, 0)`). -/
example : BWord.mapLab (fun _ : ℕ => 0) ([.V 0 1 2, .cup 0 3] : BWord ℕ) ≠ [.V 0 1 2, .cup 0 3] := by decide

end Lightlike.TemperleyLieb
