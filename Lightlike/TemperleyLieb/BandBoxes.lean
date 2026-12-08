import Mathlib
import Lightlike.TemperleyLieb.BandMap
import Lightlike.TemperleyLieb.StrandBoxes
import Lightlike.TemperleyLieb.CrossingRotate
import Lightlike.TemperleyLieb.BoxLinear

/-!
# Band generators as bends and boxes

A cup or a cap of a band of `n` strands is `n` single cups or caps, the bends of a word with boxes
(`BGenB.bendW`, `BGenB.op_bend`). A projector, a vertex, a dual vertex or a crossing of bands is a box on the strands
of its bands: its operator is its expansion into strand words (`BGenB.boxExp`, from `StrandExpansion.lean`),
translated to its strands (`BGenB.op_box`).

Beyond QU2: any band word as a word with boxes, the bridge from network syntax to drawing independence.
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

/-- The word with boxes of a band word with colours `ν`: bends for band cups and caps, the box named `nm j` for the
`j`-th generator (in the order of application) otherwise. -/
def BWord.toBox (ν : L → ℕ) (nm : ℕ → ℕ) : BWord L → List BGen
  | [] => []
  | g :: w =>
    let bs := (BWord.bands w).getD []
    (if g.isBend then (g.bendW ν bs).map SGen.toBGen else [BGen.box (nm w.length) (strandsBelow ν bs g.pos)]) ++
      BWord.toBox ν nm w

/-- What the box named `nm j` holds: the expansion of the `j`-th generator on its bands. -/
noncomputable def BWord.boxContent (a : kˣ) (ν : L → ℕ) (nm : ℕ → ℕ) : BWord L → ℕ → SPoly k
  | [], _ => [(1, [])]
  | g :: w, b => if !g.isBend && nm w.length = b then g.boxExp a ν ((BWord.bands w).getD [])
      else BWord.boxContent a ν nm w b

/-- A bend word translated to generators of a word with boxes, evaluated with any box contents. -/
lemma boxOp_bends (q : kˣ) (T : ℕ → Module.End k (ModelSpace k)) (t : List SGen) (w : List BGen) :
    boxOp q T (t.map SGen.toBGen ++ w) = sWordEval q t * boxOp q T w := by
  induction t with
  | nil => simp [sWordEval]
  | cons g t ih =>
    cases g <;> simp [SGen.toBGen, boxOp, ih, sWordEval, SGen.op, mul_assoc]

/-- Bends contribute no boxes. -/
lemma boxesW_bends (t : List SGen) (w : List BGen) : boxesW (t.map SGen.toBGen ++ w) = boxesW w := by
  induction t with
  | nil => rfl
  | cons g t ih => cases g <;> simpa [SGen.toBGen, boxesW] using ih

/-- The boxes of the translation are named by the generators of the word. -/
lemma boxesW_toBox (ν : L → ℕ) (nm : ℕ → ℕ) : ∀ (w : BWord L) {b : ℕ}, b ∈ boxesW (BWord.toBox ν nm w) →
    ∃ j, j < w.length ∧ nm j = b
  | [], b, h => by simp [BWord.toBox, boxesW] at h
  | g :: w, b, h => by
    simp only [BWord.toBox] at h
    split_ifs at h
    · rw [boxesW_bends] at h
      obtain ⟨j, hj, hb⟩ := boxesW_toBox ν nm w h
      exact ⟨j, by simp; omega, hb⟩
    · simp only [List.singleton_append, boxesW, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨w.length, by simp, rfl⟩
      · obtain ⟨j, hj, hb⟩ := boxesW_toBox ν nm w h
        exact ⟨j, by simp; omega, hb⟩

/-- **A band word is its word with boxes**, each box holding its expansion, when the box names are distinct and the
word fits its bands. -/
theorem BWord.eval_eq_boxOp (a : kˣ) (ν : L → ℕ) (nm : ℕ → ℕ) : ∀ (w : BWord L),
    (∀ i j, i < w.length → j < w.length → nm i = nm j → i = j) → (BWord.bands w).isSome →
      (BWord.eval a ν w : Module.End k (ModelSpace k)) =
        boxOp (a ^ 2) (fun b => SPoly.eval (a ^ 2) (BWord.boxContent a ν nm w b)) (BWord.toBox ν nm w)
  | [], _, _ => by simp [BWord.eval, BWord.toBox, boxOp]
  | g :: w, hnm, hb => by
    obtain ⟨bs, hbs⟩ : ∃ bs, BWord.bands w = some bs := by
      simp only [BWord.bands, Option.isSome_iff_exists, Option.bind_eq_some_iff] at hb
      obtain ⟨_, bs, hbs, _⟩ := hb; exact ⟨bs, hbs⟩
    have hnm' : ∀ i j, i < w.length → j < w.length → nm i = nm j → i = j :=
      fun i j hi hj h => hnm i j (by simp; omega) (by simp; omega) h
    have ih := BWord.eval_eq_boxOp a ν nm w hnm' (by simp [hbs])
    -- the contents of the boxes of `w` are unchanged by the new generator
    have hcongr : boxOp (a ^ 2) (fun b => SPoly.eval (a ^ 2) (BWord.boxContent a ν nm (g :: w) b))
        (BWord.toBox ν nm w) =
          boxOp (a ^ 2) (fun b => SPoly.eval (a ^ 2) (BWord.boxContent a ν nm w b)) (BWord.toBox ν nm w) := by
      refine boxOp_congr _ _ fun b hbw => ?_
      obtain ⟨j, hj, rfl⟩ := boxesW_toBox ν nm w hbw
      have hne : nm w.length ≠ nm j := fun h => by
        have := hnm w.length j (by simp) (by simp; omega) h; omega
      simp [BWord.boxContent, hne]
    simp only [BWord.eval, hbs, Option.map_some, Option.getD_some, BWord.toBox, Option.getD_some]
    split_ifs with hg
    · rw [boxOp_bends, hcongr, ← ih, BGenB.op_bend a ν bs g hg]
    · simp only [List.singleton_append, boxOp]
      rw [hcongr, ← ih, BGenB.op_box a ν bs g (by simpa using hg)]
      simp [BWord.boxContent, hg, hbs]

end Lightlike.TemperleyLieb
