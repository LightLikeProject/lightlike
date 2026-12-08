import Mathlib
import Lightlike.TemperleyLieb.StrandMarks

/-!
# Strand words with boxes

A box is a strand word `D b` on its own window of strands (`BoxSpec`). A word with boxes (`BGen`) places single
cups, single caps (the bends) and boxes; its strand word (`substW`) puts each box translated to its window,
enclosed by zigzag marks on its port strands (`boxW`). Since zigzags are the identity, the marks do not change the
value: a box evaluates to its translated word (`sWordEval_piece_box`).

In the strand graph, the box's part is its local run relabelled into the word (`gRunFrom_shift`); the local run of
a marked box starts with the input zigzags, whose cups become the makers of the box's strands
(`gRunFrom_boxW_inputs`).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- The boxes of a word: for each box name, its numbers of input and output strands and its strand word. -/
structure BoxSpec where
  /-- the input strands of each box -/
  nIn : ℕ → ℕ
  /-- the output strands of each box -/
  nOut : ℕ → ℕ
  /-- the strand word of each box, on its own window -/
  word : ℕ → List SGen

/-- A generator of a word with boxes: a bend cup, a bend cap, or the box `b` on the strands from `s`. -/
inductive BGen
  | cup (i : ℕ)
  | cap (i : ℕ)
  | box (b s : ℕ)

/-- A marked box on its own window: zigzags on the input strands (applied first), the box's word, zigzags on the
output strands. -/
def boxW (σ : BoxSpec) (b : ℕ) : List SGen := marksW 0 (σ.nOut b) ++ σ.word b ++ marksW 0 (σ.nIn b)

/-- The strand word of one generator of a word with boxes. -/
def piece (σ : BoxSpec) : BGen → List SGen
  | .cup i => [.cup i]
  | .cap i => [.cap i]
  | .box b s => (boxW σ b).map (SGen.shift s)

/-- The strand word of a word with boxes. -/
def substW (σ : BoxSpec) : List BGen → List SGen
  | [] => []
  | g :: w => piece σ g ++ substW σ w

/-- Zigzags on a block of strands are the identity. -/
lemma sWordEval_marksW (q : kˣ) (s : ℕ) : ∀ t, (sWordEval q (marksW s t) : Module.End k (ModelSpace k)) = 1
  | 0 => by simp [marksW, sWordEval]
  | t + 1 => by rw [marksW, sWordEval_append, sWordEval_zigzag, sWordEval_marksW q s t, one_mul]

/-- A translated block of zigzags is the block on the translated strands. -/
lemma marksW_shift (s : ℕ) : ∀ t, (marksW 0 t).map (SGen.shift s) = marksW s t
  | 0 => rfl
  | t + 1 => by simp [marksW, zigzag, SGen.shift, marksW_shift s t, Nat.add_comm]; omega

/-- **A marked box evaluates to its translated word.** -/
lemma sWordEval_piece_box (q : kˣ) (σ : BoxSpec) (b s : ℕ) :
    (sWordEval q (piece σ (.box b s)) : Module.End k (ModelSpace k)) =
      sh s (sWordEval q (σ.word b)) := by
  simp only [piece, boxW, List.map_append, sWordEval_append, marksW_shift, sWordEval_marksW, one_mul,
    mul_one, sWordEval_shift]

/-- The input zigzags of a marked box, run on its own window numbered from `n`: the cup of the `t`-th zigzag,
`n + 2t`, makes the window's strand `t`. -/
lemma gRunFrom_boxW_inputs (n : ℕ) :
    gRunFrom n (marksW 0 n) (windowState n) = some ⟨n, fun u => if u < n then n + 2 * u else u,
      marksEdges (windowState n) 0 n n⟩ := by
  rw [gRunFrom_marksW n (windowState n) 0 n (by simp [windowState])]
  congr 1
  refine GState.ext' (by simp [windowState]) (fun u => ?_) (by simp [windowState])
  simp only [windowState, Nat.zero_le, true_and, zero_add, Nat.sub_zero]

end Lightlike.TemperleyLieb
