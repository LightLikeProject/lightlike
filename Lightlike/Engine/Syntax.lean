import Lightlike.TemperleyLieb.Crossing
import Lightlike.TemperleyLieb.Kappa
import Lightlike.TemperleyLieb.ChannelFusion
import Lightlike.TemperleyLieb.Closed
import Lightlike.TemperleyLieb.Shift
import Lightlike.TemperleyLieb.ShiftComm

/-!
# The string-diagram engine: words, typing and evaluation

Terms of the braided string-diagram engine (statement card `docs/cards/string-diagram-engine.md`, section (c)).

* **Labels and objects.** `L` is a type of labels; an object is a `List L`, the labelled strands from left to right.
  A label's colour is supplied only at evaluation, by `ν : L → ℕ`: a strand labelled `ℓ` is a band of `ν ℓ` model
  strands.
* **Generators** (`Gen`): `cup ℓ : [] → [ℓ, ℓ]`, `cap ℓ : [ℓ, ℓ] → []`, `jw ℓ : [ℓ] → [ℓ]`, `V x y e : [e] → [x, y]`,
  `W x y e : [x, y] → [e]`, the crossing `X ℓ m s : [ℓ, m] → [m, ℓ]` (sense `s`; `pos` means the strand `ℓ`,
  entering on the left, passes over), the twist `tw ℓ s : [ℓ] → [ℓ]`, and the coupons of a signature `Sig`.
* **Words** (`Word`): lists of slices `(k, g)`, the generator `g` placed with `k` labelled strands to its left.
  Positions count labelled strands, never model strands.

**Conventions.**
* *Diagrammatic order.* The first slice of a word is applied first: a word `w : X → Y` read from its first slice to
  its last takes the strands `X` to `Y` (`Word.cod`). Composition `f ≫ g` is concatenation `f ++ g`, so the
  evaluation reverses the order: `eval (f ++ g) = eval g * eval f` (`Word.evalFrom_append`), the operator product.
* *Generators in the model* (`Gen.op`, `q = a²`): `cup ℓ ↦ jwAt q 0 (ν ℓ) * nestCup q 0 (ν ℓ)`,
  `cap ℓ ↦ nestCap q 0 (ν ℓ)`, `jw ℓ ↦ jwAt q 0 (ν ℓ)`, `V x y e ↦ Vop q (ν x) (ν y) f` and `W x y e ↦ Wop q (ν x) (ν y) f`
  with `f = (ν x + ν y - ν e) / 2` when `(ν x, ν y, ν e)` is admissible (`Adm`) and `0` otherwise,
  `X ℓ m pos ↦ bundleX a e 0 (ν ℓ) (ν m)` and `X ℓ m neg ↦ bundleX a⁻¹ e 0 (ν ℓ) (ν m)`
  (`e = modelE q`), `tw ℓ s ↦ θ_{ν ℓ}^{±1} · 1` with `θ_n = (-1)^n a^{n(n+2)}`, and a coupon `c` by its operator
  `D c` between the projectors of its strands, `P_{tgt c} · D c · P_{src c}` (so the signature stays arbitrary).
* *Projected evaluation.* A strand labelled `ℓ` is a band of `ν ℓ` model strands carrying the projector `p_{ν ℓ}`.
  A word `w : X → Y` evaluates as `eval w = evalFrom X w · P_X` (`Word.eval`), `P_X` the projectors of the strands of
  `X` (`projOn`), so the identity evaluates to `P_X`. The reason is the zigzag: with the projector in the cup,
  `cup ; cap` on `[ℓ]` evaluates to `p_{ν ℓ}`, so the zigzag identity of the rigid structure holds only up to the
  projector, and only the projected evaluation sends it to the evaluation of the identity.
* *Level.* The projectors exist below the level: the statements assume `chebD (loopVal a²) j ≠ 0` for `j` below
  the colours involved (`Level`).
* *Placement.* A slice `(k, g)` on the strands `X` acts as `sh s (Gen.op g)`, with `s` the colour sum of the first
  `k` strands of `X`.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.Engine

/-- The sense of a crossing: `pos`, the strand entering on the left passes over; `neg`, under. -/
inductive Sense
  | pos
  | neg
  deriving DecidableEq

/-- The opposite sense. -/
def Sense.neg' : Sense → Sense
  | .pos => .neg
  | .neg => .pos

/-- **A coupon signature** over the labels `L`: coupon names with their source and target strands. -/
structure Sig (L : Type) where
  /-- The coupon names. -/
  C : Type
  /-- The strands entering a coupon. -/
  src : C → List L
  /-- The strands leaving a coupon. -/
  tgt : C → List L
  /-- Coupon names have decidable equality (for the kernel check of certificates). -/
  [decC : DecidableEq C]

attribute [instance] Sig.decC

variable {L : Type} {S : Sig L}

/-- **The generators** of the engine. -/
inductive Gen (L : Type) (S : Sig L)
  | cup (ℓ : L)
  | cap (ℓ : L)
  | jw (ℓ : L)
  | V (x y e : L)
  | W (x y e : L)
  | X (ℓ m : L) (s : Sense)
  | tw (ℓ : L) (s : Sense)
  | coupon (c : S.C)
  deriving DecidableEq

/-- The source strands of a generator. -/
def Gen.src : Gen L S → List L
  | .cup _ => []
  | .cap ℓ => [ℓ, ℓ]
  | .jw ℓ => [ℓ]
  | .V _ _ e => [e]
  | .W x y _ => [x, y]
  | .X ℓ m _ => [ℓ, m]
  | .tw ℓ _ => [ℓ]
  | .coupon c => S.src c

/-- The target strands of a generator. -/
def Gen.tgt : Gen L S → List L
  | .cup ℓ => [ℓ, ℓ]
  | .cap _ => []
  | .jw ℓ => [ℓ]
  | .V x y _ => [x, y]
  | .W _ _ e => [e]
  | .X ℓ m _ => [m, ℓ]
  | .tw ℓ _ => [ℓ]
  | .coupon c => S.tgt c

/-- **A slice**: the generator `g` with `k` labelled strands to its left. -/
structure Slice (L : Type) (S : Sig L) where
  /-- The number of labelled strands to the left of the generator. -/
  k : ℕ
  /-- The generator. -/
  g : Gen L S
  deriving DecidableEq

/-- **A word**: a list of slices, the first applied first. -/
abbrev Word (L : Type) (S : Sig L) := List (Slice L S)

/-- The strands after a slice acts on `X` (the strands `X.take k`, then the generator's target, then the strands
after its source). -/
def Slice.apply (s : Slice L S) (X : List L) : List L :=
  X.take s.k ++ s.g.tgt ++ X.drop (s.k + s.g.src.length)

/-- A slice fits the strands `X` when the strands at its position are its generator's source. -/
def Slice.Fits [DecidableEq L] (s : Slice L S) (X : List L) : Prop :=
  s.k + s.g.src.length ≤ X.length ∧ (X.drop s.k).take s.g.src.length = s.g.src

/-- **The typing of a word**: `some Y` if every slice fits, starting from the strands `X`, and `Y` are the strands at
the end; `none` otherwise. -/
def Word.cod [DecidableEq L] : Word L S → List L → Option (List L)
  | [], X => some X
  | s :: w, X =>
    if s.k + s.g.src.length ≤ X.length ∧ (X.drop s.k).take s.g.src.length = s.g.src then
      Word.cod w (s.apply X) else none

/-- A word is typed `X → Y`. -/
def Word.Typed [DecidableEq L] (w : Word L S) (X Y : List L) : Prop := w.cod X = some Y

/-- Shift every slice of a word by `n` strands to the right (the word placed to the right of `n` strands). -/
def Word.shiftR (n : ℕ) (w : Word L S) : Word L S := w.map fun s => ⟨s.k + n, s.g⟩

section Eval

variable {k : Type*} [Field k]

/-- The colour sum of a list of strands. -/
def colSum (ν : L → ℕ) (X : List L) : ℕ := (X.map ν).sum

/-- The twist eigenvalue `θ_n = (-1)^n a^{n(n+2)}` of a band of `n` strands carrying the projector. -/
noncomputable def twistScal (a : kˣ) (n : ℕ) : k := (-1) ^ n * (a : k) ^ (n * (n + 2))

/-- The projectors of the strands `X`: `p_{ν ℓ}` on the band of each strand `ℓ`, placed at the colour sum of the
strands to its left. -/
noncomputable def projOn (a : kˣ) (ν : L → ℕ) : List L → Module.End k (ModelSpace k)
  | [] => 1
  | ℓ :: X => sh (ν ℓ) (projOn a ν X) * jwAt (a ^ 2) 0 (ν ℓ)

/-- Admissibility of a triple of colours: even sum and the triangle inequalities. -/
def Adm (x y e : ℕ) : Prop := (x + y + e) % 2 = 0 ∧ e ≤ x + y ∧ x ≤ y + e ∧ y ≤ x + e

instance (x y e : ℕ) : Decidable (Adm x y e) := by unfold Adm; infer_instance

/-- **The operator of a generator** in the Temperley–Lieb model, at the left edge (`q = a²`; see the module
docstring). `D` interprets the coupons; a coupon acts as `D c` between the projectors of its strands. A vertex whose
colours are not admissible evaluates to `0` (the Kauffman–Lins convention; without it `Vop` and `Wop` are not local
to their strands, `Lightlike.Engine.not_isLocal_Vop_inadmissible`). -/
noncomputable def Gen.op (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) :
    Gen L S → Module.End k (ModelSpace k)
  | .cup ℓ => jwAt (a ^ 2) 0 (ν ℓ) * nestCup (a ^ 2) 0 (ν ℓ)
  | .cap ℓ => nestCap (a ^ 2) 0 (ν ℓ)
  | .jw ℓ => jwAt (a ^ 2) 0 (ν ℓ)
  | .V x y e => if Adm (ν x) (ν y) (ν e) then Vop (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν e) / 2) else 0
  | .W x y e => if Adm (ν x) (ν y) (ν e) then Wop (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν e) / 2) else 0
  | .X ℓ m .pos => bundleX (a : k) (fun i => modelE (a ^ 2) i) 0 (ν ℓ) (ν m)
  | .X ℓ m .neg => bundleX ((a⁻¹ : kˣ) : k) (fun i => modelE (a ^ 2) i) 0 (ν ℓ) (ν m)
  | .tw ℓ .pos => twistScal a (ν ℓ) • 1
  | .tw ℓ .neg => (twistScal a (ν ℓ))⁻¹ • 1
  | .coupon c => projOn a ν (S.tgt c) * D c * projOn a ν (S.src c)

/-- **The evaluation of a word** starting on the strands `X`: the slices in order, each placed with `sh` at the
colour sum of the strands to its left; the operator product reverses the order. -/
noncomputable def Word.evalFrom (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) :
    List L → Word L S → Module.End k (ModelSpace k)
  | _, [] => 1
  | X, s :: w => Word.evalFrom a ν D (s.apply X) w * sh (colSum ν (X.take s.k)) (s.g.op a ν D)

/-- The strands after a word, without the typing check (the fold of `Slice.apply`). -/
def Word.applyAll (w : Word L S) (X : List L) : List L := w.foldl (fun X s => s.apply X) X

/-- **The evaluation of a concatenation** is the operator product in the reverse order. -/
theorem Word.evalFrom_append (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (X : List L)
    (w₁ w₂ : Word L S) :
    Word.evalFrom a ν D X (w₁ ++ w₂) = Word.evalFrom a ν D (w₁.applyAll X) w₂ * Word.evalFrom a ν D X w₁ := by
  induction w₁ generalizing X with
  | nil => simp [Word.evalFrom, Word.applyAll]
  | cons s w ih =>
    simp only [List.cons_append, Word.evalFrom, ih, Word.applyAll, List.foldl_cons, mul_assoc]

/-- **The evaluation of a word placed to the right of strands `X`** is the evaluation of the word, translated by
the colour sum of `X`. -/
theorem Word.evalFrom_shiftR (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (X Y : List L)
    (w : Word L S) [DecidableEq L] (hw : ∃ Z, w.Typed Y Z) :
    Word.evalFrom a ν D (X ++ Y) (w.shiftR X.length) = sh (colSum ν X) (Word.evalFrom a ν D Y w) := by
  obtain ⟨_, h⟩ := hw
  clear h
  induction w generalizing Y with
  | nil => simp [Word.evalFrom, Word.shiftR, sh_one]
  | cons s w ih =>
    have happ : (⟨s.k + X.length, s.g⟩ : Slice L S).apply (X ++ Y) = X ++ s.apply Y := by
      simp only [Slice.apply, List.take_append, List.drop_append, Nat.add_sub_cancel, List.append_assoc]
      simp [show s.k + X.length + s.g.src.length - X.length =
        s.k + s.g.src.length by omega, List.take_of_length_le (show X.length ≤ s.k + X.length by omega),
        List.drop_eq_nil_of_le (show X.length ≤ s.k + X.length + s.g.src.length by omega)]
    have htake : (X ++ Y).take (s.k + X.length) = X ++ Y.take s.k := by
      rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel]
    have hcol : colSum ν (X ++ Y.take s.k) = colSum ν X + colSum ν (Y.take s.k) := by
      simp [colSum]
    simp only [Word.shiftR, List.map_cons] at ih ⊢
    rw [Word.evalFrom, happ, ih, htake, hcol, Word.evalFrom, sh_mul, sh_sh]

/-- **A word acting on the left of further strands** evaluates as on its own strands: the strands to its right
pass through. -/
theorem Word.evalFrom_append_right (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (X Y : List L)
    (w : Word L S) [DecidableEq L] (hw : ∃ Z, w.Typed X Z) :
    Word.evalFrom a ν D (X ++ Y) w = Word.evalFrom a ν D X w := by
  obtain ⟨Z, hZ⟩ := hw
  induction w generalizing X with
  | nil => rfl
  | cons s w ih =>
    unfold Word.Typed Word.cod at hZ
    split_ifs at hZ with hfit
    have hle : s.k + s.g.src.length ≤ X.length := hfit.1
    have happ : s.apply (X ++ Y) = s.apply X ++ Y := by
      simp only [Slice.apply, List.take_append, List.drop_append, List.append_assoc,
        show s.k - X.length = 0 by omega, show s.k + s.g.src.length - X.length = 0 by omega,
        List.take_zero, List.drop_zero, List.append_nil]
    have htake : (X ++ Y).take s.k = X.take s.k := by
      rw [List.take_append, show s.k - X.length = 0 by omega]; simp
    rw [Word.evalFrom, Word.evalFrom, happ, ih _ hZ, htake]

/-- **The evaluation of a word** `w : X → Y` (projected): `evalFrom X w · P_X`. -/
noncomputable def Word.eval (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (X : List L)
    (w : Word L S) : Module.End k (ModelSpace k) :=
  Word.evalFrom a ν D X w * projOn a ν X

/-- **The level condition** on `(a, ν)` up to the colour `N`: the Chebyshev values `Δ_j` of the loop value `-a² - a⁻²`
are nonzero for `j < N`, so that the projectors `p_n`, `n ≤ N`, exist (`jwAt_idem`). -/
def Level (a : kˣ) (N : ℕ) : Prop := ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0

end Eval

end Lightlike.Engine
