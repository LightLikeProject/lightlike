import Mathlib
import Lightlike.TemperleyLieb.StrandLocal

/-!
# Marks on strands: zigzags that make a strand pass through two new vertices

A zigzag on the strand `i` (a cup at `i + 1`, then a cap at `i`) is the identity operator (`cap_cup_succ`), so it
can be put on any strand of a word without changing its value (`sWordEval_zigzag`). In the strand graph it puts
two new vertices on the strand: the cap, joined to the old maker of the strand, and the cup, joined to the cap and
now the maker of the strand (`gStep_zigzag`). Zigzags on the port strands of a box separate the box's part of the
graph from the wiring: every path from the box to the rest passes through the outer vertex of a zigzag.

Beyond QU2: marks separate any box (coupon) of a network word from its wiring.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- A zigzag on the strand `i`: the cup at `i + 1` applied first, then the cap at `i`. -/
def zigzag (i : ℕ) : List SGen := [.cap i, .cup (i + 1)]

/-- **A zigzag is the identity.** -/
lemma sWordEval_zigzag (q : kˣ) (i : ℕ) : (sWordEval q (zigzag i) : Module.End k (ModelSpace k)) = 1 := by
  simp [zigzag, sWordEval, SGen.op, cap_cup_succ]

/-- **A zigzag in the strand graph**: the strand `i` gets a new maker, the zigzag's cup (numbered `j`), and the
zigzag's cap (numbered `j + 1`) is joined to the cup and to the old maker. -/
lemma gRunFrom_zigzag (j : ℕ) (st : GState) (i : ℕ) (hi : i < st.len) :
    gRunFrom j (zigzag i) st =
      some ⟨st.len, fun t => if t = i then j else st.src t, (j, j + 1) :: (j + 1, st.src i) :: st.edges⟩ := by
  simp only [zigzag, gRunFrom, List.length_cons, List.length_nil, Option.bind_some]
  simp only [gStep]
  rw [ite_pos' (show i + 1 ≤ st.len by omega), Option.bind_some]
  simp only [gStep]
  rw [ite_pos' (show i + 1 < st.len + 2 by omega)]
  congr 1
  refine GState.ext' (by simp) (fun t => ?_) ?_
  · simp only [liftPos]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · simp

/-- Running a concatenation from a state: first the part applied first, then the rest. -/
theorem gRunFrom_append (j : ℕ) (A B : List SGen) (st : GState) :
    gRunFrom j (A ++ B) st = (gRunFrom j B st).bind (gRunFrom (j + B.length) A) := by
  induction A with
  | nil => simp [gRunFrom]
  | cons g A ih =>
    rw [List.cons_append, gRunFrom, ih, Option.bind_assoc]
    simp only [gRunFrom, List.length_append]
    rw [Nat.add_assoc, Nat.add_comm A.length B.length]

/-- Zigzags on the strands `s, …, s + k - 1`, the lowest applied first. -/
def marksW (s : ℕ) : ℕ → List SGen
  | 0 => []
  | t + 1 => zigzag (s + t) ++ marksW s t

/-- The number of generators of `k` zigzags. -/
lemma marksW_length (s : ℕ) : ∀ k, (marksW s k).length = 2 * k
  | 0 => rfl
  | t + 1 => by simp [marksW, zigzag, marksW_length s t]; ring

/-- The edges added by zigzags on the strands `s, …, s + k - 1` numbered from `j`, the last zigzag first. -/
def marksEdges (st : GState) (s j : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | t + 1 => (j + 2 * t, j + 2 * t + 1) :: (j + 2 * t + 1, st.src (s + t)) :: marksEdges st s j t

/-- **Zigzags on a block of strands**: each strand of the block gets its zigzag's cup as maker; each zigzag's cap
is joined to its cup and to the old maker. -/
theorem gRunFrom_marksW (j : ℕ) (st : GState) (s : ℕ) : ∀ k, s + k ≤ st.len →
    gRunFrom j (marksW s k) st = some ⟨st.len,
      fun u => if s ≤ u ∧ u < s + k then j + 2 * (u - s) else st.src u, marksEdges st s j k ++ st.edges⟩
  | 0, _ => by
    simp only [marksW, gRunFrom]
    congr 1
    refine GState.ext' rfl (fun u => ?_) (by simp [marksEdges])
    simp only
    rw [ite_neg' (by omega)]
  | t + 1, h => by
    rw [marksW, gRunFrom_append, gRunFrom_marksW j st s t (by omega), Option.bind_some, marksW_length,
      gRunFrom_zigzag _ _ _ (by simp; omega)]
    congr 1
    refine GState.ext' rfl (fun u => ?_) ?_
    · simp only
      by_cases hu : u = s + t
      · subst hu; rw [ite_pos' rfl, ite_pos' (by omega)]; congr 1; omega
      · rw [ite_neg' hu]
        by_cases hu' : s ≤ u ∧ u < s + t
        · rw [ite_pos' hu', ite_pos' (by omega)]
        · rw [ite_neg' hu', ite_neg' (by omega)]
    · simp only [marksEdges, List.cons_append]
      rw [ite_neg' (by omega)]

end Lightlike.TemperleyLieb
