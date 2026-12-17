import Lightlike.TuraevViro.BentVertexSlide

/-!
# The far ends of the crossed bands of the 15j word

The 15j network of the positively ordered 4-simplex as a band word on the faces of the 4-simplex
(`net15jBWord`, with crossings of either sense; the same word as `net15j_word` of `scripts/diagram/net15j.py`, in
Lean list order, the head acting last). Two of its crossed bands enter, at their far end, a vertex whose other leg is
turned by a cup or a cap: c034 at slot 2 and c123 at slot 4. At both ends the band can be redrawn on the other side of
the node, with no scalar:

* `net15jBWord_eval_nf12b`: the word equals `net15jNF12b`, where c034 has no crossing and no bend (three far
  commutations and the bent-vertex slide BS-V2);
* `net15jBWord_eval_nf04b`: the word equals `net15jNF04b`, where c123 has no crossing and no bend (one far commutation,
  the bent-vertex slide BS-W1 and the vertex slide).

For: the joins of the Crane–Yetter vertex-ordering argument that need a crossed band freed at its far end.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

open Finset

/-- A face of the 4-simplex. -/
abbrev Face5 := Finset (Fin 5)

/-- **The 15j word** of the positively ordered 4-simplex, crossings of sense `d` (Lean list order). Apply order
(first acts first): cups 0 c024, 1 c124, 3 c234, 2 c014; the dumbbells of slots 3, 0, 1; cap 0; crossings X 2, X 3;
cup 4 c013; the dumbbells of slots 2, 4; caps 2, 1, 2, 0. -/
def net15jBWord (d : Bool) : BWord Face5 :=
  [.cap 0, .cap 2, .cap 1, .cap 2,
   .V 5 {0, 1, 2} {0, 2, 3}, .W 5 {0, 1, 2, 3},
   .V 1 {0, 1, 3} {0, 3, 4}, .W 1 {0, 1, 3, 4},
   .cup 4 {0, 1, 3}, .X 3 d, .X 2 d, .cap 0,
   .V 6 {0, 3, 4} {0, 2, 3}, .W 6 {0, 2, 3, 4},
   .V 4 {1, 2, 3} {1, 3, 4}, .W 4 {1, 2, 3, 4},
   .V 1 {0, 2, 4} {0, 1, 2}, .W 1 {0, 1, 2, 4},
   .cup 2 {0, 1, 4}, .cup 3 {2, 3, 4}, .cup 1 {1, 2, 4}, .cup 0 {0, 2, 4}]

/-- The first twelve generators (apply steps 0–11) of the 15j word: cups, the three dumbbells, cap 0, crossing 11. -/
def net15jHead (d : Bool) : BWord Face5 :=
  [.X 2 d, .cap 0,
   .V 6 {0, 3, 4} {0, 2, 3}, .W 6 {0, 2, 3, 4},
   .V 4 {1, 2, 3} {1, 3, 4}, .W 4 {1, 2, 3, 4},
   .V 1 {0, 2, 4} {0, 1, 2}, .W 1 {0, 1, 2, 4},
   .cup 2 {0, 1, 4}, .cup 3 {2, 3, 4}, .cup 1 {1, 2, 4}, .cup 0 {0, 2, 4}]

/-- **NF12b**: the far-end normal form at slot 2. The band c034 has no crossing and no bend; c123 crosses c134, the
slot-2 channel c0134 (backwards) and c013. Apply order after the head:
`W 1 c0134, X 1 ¬d, W 2 c013, X 1 d, cup 2 c013, W 3 c0123, V 3 c012 c023, cap 1, cap 2, cap 0`. -/
def net15jNF12b (d : Bool) : BWord Face5 :=
  [.cap 0, .cap 2, .cap 1,
   .V 3 {0, 1, 2} {0, 2, 3}, .W 3 {0, 1, 2, 3},
   .cup 2 {0, 1, 3}, .X 1 d, .W 2 {0, 1, 3}, .X 1 (!d), .W 1 {0, 1, 3, 4}] ++ net15jHead d

/-- **NF04b**: the far-end normal form at slot 4. The band c123 has no crossing and no bend; c134 and c034 each cross
the slot-4 channel c0123 and c013. Apply order after steps 0–10:
`V 2 c013 c0123, X 3 d, X 2 d, X 4 d, X 3 d, W 1 c0134, V 1 c013 c034, V 5 c012 c023, cap 2, cap 1, cap 2, cap 0`. -/
def net15jNF04b (d : Bool) : BWord Face5 :=
  [.cap 0, .cap 2, .cap 1, .cap 2,
   .V 5 {0, 1, 2} {0, 2, 3},
   .V 1 {0, 1, 3} {0, 3, 4}, .W 1 {0, 1, 3, 4},
   .X 3 d, .X 4 d, .X 2 d, .X 3 d,
   .V 2 {0, 1, 3} {0, 1, 2, 3}] ++ (net15jHead d).tail

/-- Sanity (decidable): the three words are closed. -/
example (d : Bool) : BWord.bands (net15jBWord d) = some [] := by cases d <;> decide
example (d : Bool) : BWord.bands (net15jNF12b d) = some [] := by cases d <;> decide
example (d : Bool) : BWord.bands (net15jNF04b d) = some [] := by cases d <;> decide

/-- **The far end of the band c034 at slot 2** (in place): the 15j word and NF12b have the same operator, for every
colouring with the triangle conditions at the two vertices of slot 2 and the bent colour c034 below the first zero of
the quantum integers. Route: three far commutations (`BWord.evalFrom_interchange`) and the bent-vertex slide BS-V2. -/
theorem net15jBWord_eval_nf12b (a : kˣ) (ν : Face5 → ℕ) (d : Bool)
    (hw : ∃ f, f ≤ ν {0, 1, 4} ∧ f ≤ ν {1, 3, 4} ∧ ν {0, 1, 3, 4} + 2 * f = ν {0, 1, 4} + ν {1, 3, 4})
    (hv : ∃ f, f ≤ ν {0, 1, 3} ∧ f ≤ ν {0, 3, 4} ∧ ν {0, 1, 3, 4} + 2 * f = ν {0, 1, 3} + ν {0, 3, 4})
    (hd : ∀ j, j < ν {0, 3, 4} → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.eval a ν (net15jBWord d) = BWord.eval a ν (net15jNF12b d) := by
  -- step 1: the cap of c034 before the slot-4 dumbbell (disjoint bands)
  have e1 : BWord.eval a ν (net15jBWord d) =
      BWord.eval a ν ([.cap 0, .cap 2, .cap 1] ++
        ([.V 3 {0, 1, 2} {0, 2, 3}, .W 3 {0, 1, 2, 3}, .cap 2]) ++
        ([.V 1 {0, 1, 3} {0, 3, 4}, .W 1 {0, 1, 3, 4}, .cup 4 {0, 1, 3}, .X 3 d] ++ net15jHead d)) := by
    have hp : BWord.bandsFrom ([{0, 1, 2}, {0, 1, 3}, {0, 3, 4}, {0, 3, 4}] : List Face5) [.cap 2] =
        some [{0, 1, 2}, {0, 1, 3}] := by decide
    have hr : BWord.bandsFrom ([{0, 1, 3}, {0, 1, 3}, {1, 2, 3}, {0, 2, 3}] : List Face5)
        [.V 1 {0, 1, 2} {0, 2, 3}, .W 1 {0, 1, 2, 3}] = some [{0, 1, 3}, {0, 1, 2}, {0, 2, 3}, {0, 2, 3}] := by
      decide
    have hadm : BWord.AdmFrom ν ([{0, 1, 2}, {0, 1, 3}, {0, 3, 4}, {0, 3, 4}] : List Face5) [.cap 2] := by
      simp [BWord.AdmFrom, BWord.bandsFrom, BGenB.Adm]
    have hB : BWord.bands ([.V 1 {0, 1, 3} {0, 3, 4}, .W 1 {0, 1, 3, 4}, .cup 4 {0, 1, 3}, .X 3 d] ++
        net15jHead d) = some ([{0, 1, 2}, {0, 1, 3}, {0, 3, 4}, {0, 3, 4}] ++ [{0, 1, 3}, {0, 1, 3}, {1, 2, 3}, {0, 2, 3}]) := by
      cases d <;> decide
    exact (BWord.eval_rewrite a ν (BWord.bandsFrom_interchange hp hr) (BWord.evalFrom_interchange a ν hp hadm hr)
      [.cap 0, .cap 2, .cap 1] hB).symm
  -- step 2: the dual vertex of slot 2 before the crossing of c123 and c034, and the cup of c013 (disjoint bands)
  have e2 : BWord.eval a ν ([.cap 0, .cap 2, .cap 1] ++
        ([.V 3 {0, 1, 2} {0, 2, 3}, .W 3 {0, 1, 2, 3}, .cap 2]) ++
        ([.V 1 {0, 1, 3} {0, 3, 4}, .W 1 {0, 1, 3, 4}, .cup 4 {0, 1, 3}, .X 3 d] ++ net15jHead d)) =
      BWord.eval a ν ([.cap 0, .cap 2, .cap 1, .V 3 {0, 1, 2} {0, 2, 3}, .W 3 {0, 1, 2, 3}, .cap 2,
        .V 1 {0, 1, 3} {0, 3, 4}] ++ [.cup 3 {0, 1, 3}, .X 2 d, .W 1 {0, 1, 3, 4}] ++ net15jHead d) := by
    have hp : BWord.bandsFrom ([{0, 1, 2}, {0, 1, 4}, {1, 3, 4}] : List Face5) [.W 1 {0, 1, 3, 4}] =
        some [{0, 1, 2}, {0, 1, 3, 4}] := by decide
    have hr : BWord.bandsFrom ([{1, 2, 3}, {0, 3, 4}, {0, 2, 3}] : List Face5) [.cup 1 {0, 1, 3}, .X 0 d] =
        some [{0, 3, 4}, {0, 1, 3}, {0, 1, 3}, {1, 2, 3}, {0, 2, 3}] := by cases d <;> decide
    have hadm : BWord.AdmFrom ν ([{0, 1, 2}, {0, 1, 4}, {1, 3, 4}] : List Face5) [.W 1 {0, 1, 3, 4}] := by
      simpa [BWord.AdmFrom, BWord.bandsFrom, BGenB.Adm] using hw
    have hB : BWord.bands (net15jHead d) =
        some ([{0, 1, 2}, {0, 1, 4}, {1, 3, 4}] ++ [{1, 2, 3}, {0, 3, 4}, {0, 2, 3}]) := by cases d <;> decide
    have := BWord.eval_rewrite a ν (BWord.bandsFrom_interchange hp hr) (BWord.evalFrom_interchange a ν hp hadm hr)
      [.cap 0, .cap 2, .cap 1, .V 3 {0, 1, 2} {0, 2, 3}, .W 3 {0, 1, 2, 3}, .cap 2, .V 1 {0, 1, 3} {0, 3, 4}] hB
    simpa [BWord.shiftIdx, BGenB.shiftIdx] using this.symm
  -- step 3: the cup of c013 after the vertex and the cap of slot 2 (disjoint bands)
  have e3 : BWord.eval a ν ([.cap 0, .cap 2, .cap 1, .V 3 {0, 1, 2} {0, 2, 3}, .W 3 {0, 1, 2, 3}, .cap 2,
        .V 1 {0, 1, 3} {0, 3, 4}] ++ [.cup 3 {0, 1, 3}, .X 2 d, .W 1 {0, 1, 3, 4}] ++ net15jHead d) =
      BWord.eval a ν ([.cap 0, .cap 2, .cap 1, .V 3 {0, 1, 2} {0, 2, 3}, .W 3 {0, 1, 2, 3}, .cup 2 {0, 1, 3}] ++
        [.cap 2, .V 1 {0, 1, 3} {0, 3, 4}, .X 2 d] ++ ([.W 1 {0, 1, 3, 4}] ++ net15jHead d)) := by
    have hp : BWord.bandsFrom ([{0, 1, 2}, {0, 1, 3, 4}, {0, 3, 4}] : List Face5)
        [.cap 2, .V 1 {0, 1, 3} {0, 3, 4}] = some [{0, 1, 2}, {0, 1, 3}] := by decide
    have hr : BWord.bandsFrom ([{1, 2, 3}, {0, 2, 3}] : List Face5) [.cup 0 {0, 1, 3}] =
        some [{0, 1, 3}, {0, 1, 3}, {1, 2, 3}, {0, 2, 3}] := by decide
    have hadm : BWord.AdmFrom ν ([{0, 1, 2}, {0, 1, 3, 4}, {0, 3, 4}] : List Face5)
        [.cap 2, .V 1 {0, 1, 3} {0, 3, 4}] := by
      simpa [BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm] using hv
    have hB : BWord.bands ([.X 2 d, .W 1 {0, 1, 3, 4}] ++ net15jHead d) =
        some ([{0, 1, 2}, {0, 1, 3, 4}, {0, 3, 4}] ++ [{1, 2, 3}, {0, 2, 3}]) := by cases d <;> decide
    have := BWord.eval_rewrite a ν (BWord.bandsFrom_interchange hp hr) (BWord.evalFrom_interchange a ν hp hadm hr)
      [.cap 0, .cap 2, .cap 1, .V 3 {0, 1, 2} {0, 2, 3}, .W 3 {0, 1, 2, 3}] hB
    simpa [BWord.shiftIdx, BGenB.shiftIdx] using this.symm
  -- step 4: the bent-vertex slide BS-V2 at slot 2 (e = c0134, c = c123, y = c034, x = c013)
  have e4 : BWord.eval a ν ([.cap 0, .cap 2, .cap 1, .V 3 {0, 1, 2} {0, 2, 3}, .W 3 {0, 1, 2, 3}, .cup 2 {0, 1, 3}] ++
        [.cap 2, .V 1 {0, 1, 3} {0, 3, 4}, .X 2 d] ++ ([.W 1 {0, 1, 3, 4}] ++ net15jHead d)) =
      BWord.eval a ν (net15jNF12b d) := by
    obtain ⟨f, hf1, hf2, hf3⟩ := hv
    have hB : BWord.bands ([.W 1 {0, 1, 3, 4}] ++ net15jHead d) =
        some ([{0, 1, 2}] ++ ({0, 1, 3, 4} : Face5) :: {1, 2, 3} :: {0, 3, 4} :: [{0, 2, 3}]) := by cases d <;> decide
    exact BWord.eval_rewrite a ν
      (BWord.bandsFrom_bentV2 [{0, 1, 2}] [{0, 2, 3}] {0, 1, 3} {0, 3, 4} {0, 1, 3, 4} {1, 2, 3} d rfl)
      (BWord.evalFrom_bentV2 a ν [{0, 1, 2}] [{0, 2, 3}] {0, 1, 3} {0, 3, 4} {0, 1, 3, 4} {1, 2, 3} d rfl
        ⟨ν {0, 1, 3} + ν {0, 3, 4} - f, by omega⟩ (by omega) (by omega) (by omega) hd)
      [.cap 0, .cap 2, .cap 1, .V 3 {0, 1, 2} {0, 2, 3}, .W 3 {0, 1, 2, 3}, .cup 2 {0, 1, 3}] hB
  rw [e1, e2, e3, e4]

/-- **The far end of the band c123 at slot 4** (in place): the 15j word and NF04b have the same operator, for every
colouring with the triangle conditions at the two vertices of slot 2 and the dual vertex of slot 4, and the colour
c013 below the first zero of the quantum integers. Route: one far commutation, the bent-vertex slide BS-W1, and the
vertex slide. -/
theorem net15jBWord_eval_nf04b (a : kˣ) (ν : Face5 → ℕ) (d : Bool)
    (hw : ∃ f, f ≤ ν {0, 1, 4} ∧ f ≤ ν {1, 3, 4} ∧ ν {0, 1, 3, 4} + 2 * f = ν {0, 1, 4} + ν {1, 3, 4})
    (hv : ∃ f, f ≤ ν {0, 1, 3} ∧ f ≤ ν {0, 3, 4} ∧ ν {0, 1, 3, 4} + 2 * f = ν {0, 1, 3} + ν {0, 3, 4})
    (hw4 : ∃ f, f ≤ ν {0, 1, 3} ∧ f ≤ ν {1, 2, 3} ∧ ν {0, 1, 2, 3} + 2 * f = ν {0, 1, 3} + ν {1, 2, 3})
    (hd : ∀ j, j < ν {0, 1, 3} → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.eval a ν (net15jBWord d) = BWord.eval a ν (net15jNF04b d) := by
  -- step 1: the dual vertex of slot 4 before the dumbbell of slot 2 (disjoint bands)
  have e1 : BWord.eval a ν (net15jBWord d) =
      BWord.eval a ν ([.cap 0, .cap 2, .cap 1, .cap 2, .V 5 {0, 1, 2} {0, 2, 3}, .V 1 {0, 1, 3} {0, 3, 4},
        .W 1 {0, 1, 3, 4}] ++ [.W 5 {0, 1, 2, 3}, .cup 4 {0, 1, 3}, .X 3 d] ++ net15jHead d) := by
    have hp : BWord.bandsFrom ([{0, 1, 2}, {0, 1, 4}, {1, 3, 4}] : List Face5)
        [.V 1 {0, 1, 3} {0, 3, 4}, .W 1 {0, 1, 3, 4}] = some [{0, 1, 2}, {0, 1, 3}, {0, 3, 4}] := by decide
    have hr : BWord.bandsFrom ([{0, 3, 4}, {0, 1, 3}, {0, 1, 3}, {1, 2, 3}, {0, 2, 3}] : List Face5)
        [.W 2 {0, 1, 2, 3}] = some [{0, 3, 4}, {0, 1, 3}, {0, 1, 2, 3}, {0, 2, 3}] := by decide
    have hadm : BWord.AdmFrom ν ([{0, 1, 2}, {0, 1, 4}, {1, 3, 4}] : List Face5)
        [.V 1 {0, 1, 3} {0, 3, 4}, .W 1 {0, 1, 3, 4}] := by
      simp only [BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm]
      refine ⟨⟨trivial, ?_⟩, ?_⟩ <;> simp <;> first | exact hw | exact hv | simpa using hv |
        (intro bs' h; simp [BGenB.bands] at h; subst h; simpa using hv)
    have hB : BWord.bands ([.cup 4 {0, 1, 3}, .X 3 d] ++ net15jHead d) =
        some ([{0, 1, 2}, {0, 1, 4}, {1, 3, 4}] ++ [{0, 3, 4}, {0, 1, 3}, {0, 1, 3}, {1, 2, 3}, {0, 2, 3}]) := by
      cases d <;> decide
    have := BWord.eval_rewrite a ν (BWord.bandsFrom_interchange hp hr) (BWord.evalFrom_interchange a ν hp hadm hr)
      [.cap 0, .cap 2, .cap 1, .cap 2, .V 5 {0, 1, 2} {0, 2, 3}] hB
    simpa [BWord.shiftIdx, BGenB.shiftIdx, net15jBWord, net15jHead] using this
  -- step 2: the bent-vertex slide BS-W1 at slot 4 (y = c123, c = c034, x = c013, e = c0123)
  have e2 : BWord.eval a ν ([.cap 0, .cap 2, .cap 1, .cap 2, .V 5 {0, 1, 2} {0, 2, 3}, .V 1 {0, 1, 3} {0, 3, 4},
        .W 1 {0, 1, 3, 4}] ++ [.W 5 {0, 1, 2, 3}, .cup 4 {0, 1, 3}, .X 3 d] ++ net15jHead d) =
      BWord.eval a ν ([.cap 0, .cap 2, .cap 1, .cap 2, .V 5 {0, 1, 2} {0, 2, 3}, .V 1 {0, 1, 3} {0, 3, 4},
        .W 1 {0, 1, 3, 4}, .X 3 d, .X 4 d] ++ [.V 3 {0, 1, 3} {0, 1, 2, 3}, .X 2 d] ++ (net15jHead d).tail) := by
    obtain ⟨f, hf1, hf2, hf3⟩ := hw4
    have hB : BWord.bands (net15jHead d) =
        some ([{0, 1, 2}, {0, 1, 4}, {1, 3, 4}] ++ ({1, 2, 3} : Face5) :: {0, 3, 4} :: [{0, 2, 3}]) := by cases d <;> decide
    have := BWord.eval_rewrite a ν
      (BWord.bandsFrom_bentW1 [{0, 1, 2}, {0, 1, 4}, {1, 3, 4}] [{0, 2, 3}] {0, 1, 3} {1, 2, 3} {0, 1, 2, 3}
        {0, 3, 4} d rfl)
      (BWord.evalFrom_bentW1 a ν [{0, 1, 2}, {0, 1, 4}, {1, 3, 4}] [{0, 2, 3}] {0, 1, 3} {1, 2, 3} {0, 1, 2, 3}
        {0, 3, 4} d rfl ⟨ν {0, 1, 3} + ν {1, 2, 3} - f, by omega⟩ (by omega) (by omega) (by omega) hd)
      [.cap 0, .cap 2, .cap 1, .cap 2, .V 5 {0, 1, 2} {0, 2, 3}, .V 1 {0, 1, 3} {0, 3, 4}, .W 1 {0, 1, 3, 4}] hB
    simpa [net15jHead] using this
  -- step 3: the vertex slide of the band c134 through the rotated vertex of slot 4
  have e3 : BWord.eval a ν ([.cap 0, .cap 2, .cap 1, .cap 2, .V 5 {0, 1, 2} {0, 2, 3}, .V 1 {0, 1, 3} {0, 3, 4},
        .W 1 {0, 1, 3, 4}, .X 3 d, .X 4 d] ++ [.V 3 {0, 1, 3} {0, 1, 2, 3}, .X 2 d] ++ (net15jHead d).tail) =
      BWord.eval a ν (net15jNF04b d) := by
    obtain ⟨f, hf1, hf2, hf3⟩ := hw4
    have hB : BWord.bands (net15jHead d).tail =
        some ([{0, 1, 2}, {0, 1, 4}] ++ ({1, 2, 3} : Face5) :: {1, 3, 4} :: [{0, 3, 4}, {0, 2, 3}]) := by cases d <;> decide
    have := BWord.eval_rewrite a ν
      (BWord.bandsFrom_slideV [{0, 1, 2}, {0, 1, 4}] [{0, 3, 4}, {0, 2, 3}] {0, 1, 3} {1, 2, 3} {0, 1, 2, 3}
        {1, 3, 4} d rfl)
      (BWord.evalFrom_slideV a ν [{0, 1, 2}, {0, 1, 4}] [{0, 3, 4}, {0, 2, 3}] {0, 1, 3} {1, 2, 3} {0, 1, 2, 3}
        {1, 3, 4} d rfl ⟨(ν {0, 1, 3} + ν {0, 1, 2, 3} - ν {1, 2, 3}) / 2, by omega, by omega, by omega⟩)
      [.cap 0, .cap 2, .cap 1, .cap 2, .V 5 {0, 1, 2} {0, 2, 3}, .V 1 {0, 1, 3} {0, 3, 4}, .W 1 {0, 1, 3, 4},
        .X 3 d, .X 4 d] hB
    simpa [net15jNF04b] using this
  rw [e1, e2, e3]

end Lightlike.TemperleyLieb
