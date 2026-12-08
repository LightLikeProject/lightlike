import Mathlib
import Lightlike.TemperleyLieb.BandMap
import Lightlike.TemperleyLieb.StrandBoxes
import Lightlike.TemperleyLieb.CrossingRotate

/-!
# Band generators as bends and boxes

A cup or a cap of a band of `n` strands is `n` single cups or caps, the bends of a word with boxes
(`BGenB.bendW`, `BGenB.op_bend`). A projector, a vertex, a dual vertex or a crossing of bands is a box on the strands
of its bands: its operator is its expansion into strand words (`BGenB.boxExp`, from `StrandExpansion.lean`),
translated to its strands (`BGenB.op_box`).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k] {L : Type*} [Inhabited L]

/-- The single cup or cap of a strand word as a generator of a word with boxes. -/
def SGen.toBGen : SGen → BGen
  | .cup i => .cup i
  | .cap i => .cap i

/-- The bends of a band cup or cap, on the bands `bs`. -/
def BGenB.bendW (ν : L → ℕ) (bs : List L) : BGenB L → List SGen
  | .cup i ℓ => nestCupW (strandsBelow ν bs i) (ν ℓ)
  | .cap i => nestCapW (strandsBelow ν bs i) (ν (bs.getD i default))
  | _ => []

/-- **A band cup or cap is its bends.** -/
lemma BGenB.op_bend (a : kˣ) (ν : L → ℕ) (bs : List L) (g : BGenB L) (hg : g.isBend = true) :
    (g.op a ν bs : Module.End k (ModelSpace k)) = sWordEval (a ^ 2) (g.bendW ν bs) := by
  cases g with
  | cup i ℓ => simp [BGenB.op, BGenB.bendW, nestCup_eq_eval]
  | cap i => simp [BGenB.op, BGenB.bendW, nestCap_eq_eval]
  | _ => simp [BGenB.isBend] at hg

/-- The input and output strands of a box generator on the bands `bs`. -/
def BGenB.boxPorts (ν : L → ℕ) (bs : List L) : BGenB L → ℕ × ℕ
  | .jw i => (ν (bs.getD i default), ν (bs.getD i default))
  | .V i x y => (ν (bs.getD i default), ν x + ν y)
  | .W i e => (ν (bs.getD i default) + ν (bs.getD (i + 1) default), ν e)
  | .X i _ => (ν (bs.getD i default) + ν (bs.getD (i + 1) default),
      ν (bs.getD i default) + ν (bs.getD (i + 1) default))
  | _ => (0, 0)

/-- The expansion of a box generator into strand words on its own strands (offset `0`). -/
noncomputable def BGenB.boxExp (a : kˣ) (ν : L → ℕ) (bs : List L) : BGenB L → SPoly k
  | .jw i => jwExp (a ^ 2) 0 (ν (bs.getD i default))
  | .V i x y => VopExp (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν (bs.getD i default)) / 2)
  | .W i e => WopExp (a ^ 2) (ν (bs.getD i default)) (ν (bs.getD (i + 1) default))
      ((ν (bs.getD i default) + ν (bs.getD (i + 1) default) - ν e) / 2)
  | .X i d => bundleXExp (if d then (a : k) else ((a : k)⁻¹)) 0 (ν (bs.getD i default))
      (ν (bs.getD (i + 1) default))
  | _ => [(1, [])]

/-- **A box generator is its expansion, translated to its strands.** -/
lemma BGenB.op_box (a : kˣ) (ν : L → ℕ) (bs : List L) (g : BGenB L) (hg : g.isBend = false) :
    (g.op a ν bs : Module.End k (ModelSpace k)) =
      sh (strandsBelow ν bs g.pos) (SPoly.eval (a ^ 2) (g.boxExp a ν bs)) := by
  cases g with
  | jw i => simp [BGenB.op, BGenB.boxExp, BGenB.pos, ← jwAt_eq_eval, sh_jwAt]
  | V i x y => simp [BGenB.op, BGenB.boxExp, BGenB.pos, ← Vop_eq_eval]
  | W i e => simp [BGenB.op, BGenB.boxExp, BGenB.pos, ← Wop_eq_eval]
  | X i d =>
    simp only [BGenB.op, BGenB.boxExp, BGenB.pos, ← bundleX_eq_eval, sh_bundleX_gen]
  | cup i ℓ => simp [BGenB.isBend] at hg
  | cap i => simp [BGenB.isBend] at hg

end Lightlike.TemperleyLieb
