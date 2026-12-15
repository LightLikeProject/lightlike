import Lightlike.Engine.Bridges
import Lightlike.TuraevViro.CraneYetterGlueNode

/-!
# The glued 15j networks as engine terms

Statement card `docs/cards/string-diagram-engine.md`, (a)5 and (f): the networks `NodeKind.word J θ D` of the glued
Crane–Yetter families are engine terms with one coupon per slot. The labels are the ten triangles `Finset (Fin 5)`
with the colours `ν = J`; the coupon `(r, m)` is the slot `m̂`, from its lower to its upper legs (`r = false`) or,
in a reflected network, from its upper to its lower legs (`r = true`), interpreted by `D m`.

`net15jTerm` is the factor list `net15jShape` read at band level: each nested cup, cap and bundle crossing is one
generator on the labelled strand at its position (positions in `net15jShape` are colour sums; here they are strand
indices). A reflected network is the reversed word with cups and caps exchanged and the two strands of each crossing
exchanged (`net15jDR`, `Blk15.evalR`). The mirror image (`κ.inv`, coefficient `a⁻¹`) has every crossing of sense
`neg`.

`closedVal_word_eq_eval` needs the slot operators to absorb the projectors of their legs (true of the dumbbells
`net15jDumb`, which are built from `Vop` and `Wop`), and the level condition at the colours. No other hypothesis:
the term has no free loop (`net15jTerm_freeLoops`, by the kernel), so the projectors of the engine are absorbed.
-/

open Lightlike.TemperleyLieb Lightlike.TV

namespace Lightlike.Engine

/-- The triangle `{x, y, z}`. -/
abbrev tri (x y z : Fin 5) : Finset (Fin 5) := {x, y, z}

/-- The lower legs of the slot `m̂`, as labels (`slotLow`). -/
def slotLowL : Fin 5 → List (Finset (Fin 5)) :=
  ![[tri 1 2 4, tri 2 3 4], [tri 2 3 4, tri 0 2 4], [tri 0 1 4, tri 1 3 4], [tri 1 2 4, tri 0 1 4],
    [tri 0 1 3, tri 1 2 3]]

/-- The upper legs of the slot `m̂`, as labels (`slotUp`). -/
def slotUpL : Fin 5 → List (Finset (Fin 5)) :=
  ![[tri 1 2 3, tri 1 3 4], [tri 0 3 4, tri 0 2 3], [tri 0 1 3, tri 0 3 4], [tri 0 2 4, tri 0 1 2],
    [tri 0 1 2, tri 0 2 3]]

/-- **The signature of the slots**: the coupon `(r, m)` goes from the lower to the upper legs of `m̂` (`r = false`)
or from the upper to the lower legs (`r = true`). -/
def sig15 : Sig (Finset (Fin 5)) where
  C := Bool × Fin 5
  src c := if c.1 then slotUpL c.2 else slotLowL c.2
  tgt c := if c.1 then slotLowL c.2 else slotUpL c.2

/-- **The plain 15j network as an engine word**, crossings of sense `s` (`net15jShape`, in the order of application). -/
def net15jWord (s : Sense) : Word (Finset (Fin 5)) sig15 :=
  sl 0 (.cup (tri 0 2 4)) ++ sl 1 (.cup (tri 1 2 4)) ++ sl 3 (.cup (tri 2 3 4)) ++ sl 2 (.cup (tri 0 1 4)) ++
  sl 1 (.coupon (false, 3)) ++ sl 4 (.coupon (false, 0)) ++ sl 6 (.coupon (false, 1)) ++ sl 0 (.cap (tri 0 2 4)) ++
  sl 2 (.X (tri 1 2 3) (tri 1 3 4) s) ++ sl 3 (.X (tri 1 2 3) (tri 0 3 4) s) ++ sl 4 (.cup (tri 0 1 3)) ++
  sl 1 (.coupon (false, 2)) ++ sl 5 (.coupon (false, 4)) ++ sl 2 (.cap (tri 0 3 4)) ++ sl 1 (.cap (tri 0 1 3)) ++
  sl 2 (.cap (tri 0 2 3)) ++ sl 0 (.cap (tri 0 1 2))

/-- The vertical reflection of a slice of `net15jWord`. -/
def vreflSlice (s : Slice (Finset (Fin 5)) sig15) : Slice (Finset (Fin 5)) sig15 :=
  match s.g with
  | .cup ℓ => ⟨s.k, .cap ℓ⟩
  | .cap ℓ => ⟨s.k, .cup ℓ⟩
  | .X ℓ m σ => ⟨s.k, .X m ℓ σ⟩
  | .coupon c => ⟨s.k, .coupon (!c.1, c.2)⟩
  | g => ⟨s.k, g⟩

/-- **The network of a node as an engine word**: plain or reflected, with crossings of sense `neg` for the mirror
image. -/
def net15jTerm (κ : NodeKind) : Word (Finset (Fin 5)) sig15 :=
  let w := net15jWord (if κ.inv then .neg else .pos)
  if κ.refl then (w.map vreflSlice).reverse else w

/-- The engine terms of the four kinds are closed words. -/
theorem net15jTerm_typed (κ : NodeKind) : Word.Typed (net15jTerm κ) [] [] := by
  unfold Word.Typed
  rcases κ with ⟨_ | _, _ | _⟩ <;> decide +kernel

/-- **No free loop**: every band of a 15j network ends at slots (by the kernel, for the four kinds). -/
theorem net15jTerm_freeLoops (κ : NodeKind) : Word.freeLoops [] (net15jTerm κ) = some 0 := by
  rcases κ with ⟨_ | _, _ | _⟩ <;> decide +kernel

/-- **The glued 15j networks are engine terms**: the closed value of the network of a node is that of the engine's
evaluation of its term, with the slot `m̂` interpreted by `D m`, for slot operators that absorb the projectors of
their legs and the ten triangle colours within the level. -/
theorem closedVal_word_eq_eval (κ : NodeKind) (J : Finset (Fin 5) → ℕ) (θ : ℝ)
    (D : Fin 5 → Module.End ℂ (ModelSpace ℂ)) (hlev : ∀ t : Finset (Fin 5), t.card = 3 → Level (aHalf θ) (J t))
    (hD : ∀ m, projOn (aHalf θ) J (sig15.tgt (κ.refl, m)) * D m * projOn (aHalf θ) J (sig15.src (κ.refl, m)) =
      D m) :
    closedVal (κ.word J θ D) = closedVal (Word.eval (S := sig15) (aHalf θ) J (fun c : Bool × Fin 5 => D c.2) [] (net15jTerm κ)) := by
  sorry

end Lightlike.Engine
