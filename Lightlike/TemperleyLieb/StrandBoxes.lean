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

/-- Runs only prepend edges: the new edges join makers of the state or the run's own generators. If all makers of
the open strands are at least `n` and the generators are numbered from `j ≥ n`, all makers stay at least `n` and
every new edge joins vertices at least `n`. -/
theorem gRunFrom_ge {n j : ℕ} (hj : n ≤ j) : ∀ (A : List SGen) (st st' : GState),
    (∀ u, u < st.len → n ≤ st.src u) → gRunFrom j A st = some st' →
      (∀ u, u < st'.len → n ≤ st'.src u) ∧ ∃ E, st'.edges = E ++ st.edges ∧ ∀ e ∈ E, n ≤ e.1 ∧ n ≤ e.2
  | [], st, st', h, hr => by
    simp only [gRunFrom, Option.some.injEq] at hr
    subst hr
    exact ⟨h, [], by simp, by simp⟩
  | g :: A, st, st', h, hr => by
    simp only [gRunFrom, Option.bind_eq_some_iff] at hr
    obtain ⟨st1, h1, h2⟩ := hr
    obtain ⟨hs1, E1, hE1, hE1n⟩ := gRunFrom_ge hj A st st1 h h1
    cases g with
    | cup i =>
      simp only [gStep] at h2
      split_ifs at h2 with hi
      simp only [Option.some.injEq] at h2
      subst h2
      refine ⟨fun u hu => ?_, E1, hE1, hE1n⟩
      simp only at hu ⊢
      split_ifs <;> first | exact hs1 _ (by omega) | omega
    | cap p =>
      simp only [gStep] at h2
      split_ifs at h2 with hp
      simp only [Option.some.injEq] at h2
      subst h2
      refine ⟨fun u hu => hs1 _ (by simp only at hu; unfold liftPos; split_ifs <;> omega),
        (st1.src (p + 1), j + A.length) :: (j + A.length, st1.src p) :: E1, by simp [hE1], ?_⟩
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact ⟨hs1 _ hp, by omega⟩
      · exact ⟨by omega, hs1 _ (by omega)⟩
      · exact hE1n e he

/-- The marked generators of a marked box, by their index from `0` in the order of application: the cups of the
input zigzags, the box's word, and the caps of the output zigzags. -/
def markedLoc (σ : BoxSpec) (b k : ℕ) : Prop :=
  (k < 2 * σ.nIn b ∧ k % 2 = 0) ∨ (2 * σ.nIn b ≤ k ∧ k < 2 * σ.nIn b + (σ.word b).length) ∨
    (2 * σ.nIn b + (σ.word b).length ≤ k ∧ k < 2 * σ.nIn b + (σ.word b).length + 2 * σ.nOut b ∧
      (k - 2 * σ.nIn b - (σ.word b).length) % 2 = 1)

instance (σ : BoxSpec) (b k : ℕ) : Decidable (markedLoc σ b k) := by unfold markedLoc; infer_instance

/-- The edges added by a block of zigzags. -/
lemma mem_marksEdges {st : GState} {s j : ℕ} {e : ℕ × ℕ} : ∀ {t}, e ∈ marksEdges st s j t →
    ∃ u < t, e = (j + 2 * u, j + 2 * u + 1) ∨ e = (j + 2 * u + 1, st.src (s + u))
  | 0, h => by simp [marksEdges] at h
  | t + 1, h => by
    simp only [marksEdges, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact ⟨t, by omega, Or.inl rfl⟩
    · exact ⟨t, by omega, Or.inr rfl⟩
    · obtain ⟨u, hu, h⟩ := mem_marksEdges h
      exact ⟨u, by omega, h⟩

/-- **The box touches the outside only through unmarked vertices**: in the local run of a marked box, an edge with a
placeholder end has its other end unmarked (it is the cap of an input zigzag). -/
theorem boxW_edges_placeholder (σ : BoxSpec) (b : ℕ) (ls : GState)
    (h : gRunFrom (σ.nIn b) (boxW σ b) (windowState (σ.nIn b)) = some ls) :
    ∀ e ∈ ls.edges, (e.1 < σ.nIn b → σ.nIn b ≤ e.2 ∧ ¬ markedLoc σ b (e.2 - σ.nIn b)) ∧
      (e.2 < σ.nIn b → σ.nIn b ≤ e.1 ∧ ¬ markedLoc σ b (e.1 - σ.nIn b)) := by
  set n := σ.nIn b
  have h' := h
  unfold boxW at h'
  rw [gRunFrom_append] at h'
  rw [show σ.nIn b = n from rfl, gRunFrom_boxW_inputs, Option.bind_some, marksW_length] at h'
  clear h
  have h := h'
  obtain ⟨_, E, hE, hEn⟩ := gRunFrom_ge (n := n) (j := n + 2 * n) (by omega) _ _ _
    (fun u hu => by simp only at hu ⊢; rw [ite_pos' hu]; omega) h
  intro e he
  rw [hE, List.mem_append] at he
  rcases he with he | he
  · have := hEn e he; exact ⟨fun h => by omega, fun h => by omega⟩
  · obtain ⟨u, hu, rfl | rfl⟩ := mem_marksEdges he
    · exact ⟨fun h => by simp at h, fun h => by simp at h; omega⟩
    · simp only [windowState]
      refine ⟨fun h => by omega, fun _ => ⟨by omega, ?_⟩⟩
      unfold markedLoc
      omega

/-- The number of open strands after a word with boxes, checking that each bend and each box fits; `none` when one
does not. -/
def fitsW (σ : BoxSpec) : List BGen → Option ℕ
  | [] => some 0
  | g :: w => (fitsW σ w).bind fun len => match g with
    | .cup i => if i ≤ len then some (len + 2) else none
    | .cap p => if p + 1 < len then some (len - 2) else none
    | .box b s => if s + σ.nIn b ≤ len then some (len - σ.nIn b + σ.nOut b) else none

/-- The tags of the generators of one piece, in the order of application: `some (b, k)` for the `k`-th generator of
the box `b` when it is marked, `none` otherwise. -/
def pieceTags (σ : BoxSpec) : BGen → List (Option (ℕ × ℕ))
  | .cup _ => [none]
  | .cap _ => [none]
  | .box b _ => (List.range (boxW σ b).length).map fun k => if markedLoc σ b k then some (b, k) else none

/-- The tags of the generators of the strand word of a word with boxes, in the order of application. -/
def tagsW (σ : BoxSpec) : List BGen → List (Option (ℕ × ℕ))
  | [] => []
  | g :: w => tagsW σ w ++ pieceTags σ g

/-- The tag of the generator numbered `j`. -/
def tagAt (σ : BoxSpec) (w : List BGen) (j : ℕ) : Option (ℕ × ℕ) := (tagsW σ w).getD j none

/-- A piece has as many tags as generators. -/
lemma pieceTags_length (σ : BoxSpec) (g : BGen) : (pieceTags σ g).length = (piece σ g).length := by
  cases g <;> simp [pieceTags, piece]

/-- A word has as many tags as generators. -/
lemma tagsW_length (σ : BoxSpec) : ∀ w, (tagsW σ w).length = (substW σ w).length
  | [] => rfl
  | g :: w => by rw [tagsW, substW, List.length_append, List.length_append, tagsW_length σ w, pieceTags_length,
      Nat.add_comm]

/-- Tags of the earlier generators are unchanged by a new piece. -/
lemma tagAt_cons_lt (σ : BoxSpec) (g : BGen) (w : List BGen) {j : ℕ} (hj : j < (substW σ w).length) :
    tagAt σ (g :: w) j = tagAt σ w j := by
  simp only [tagAt, tagsW]
  rw [List.getD_append _ _ _ _ (by rw [tagsW_length]; exact hj)]

/-- Tags of the new piece. -/
lemma tagAt_cons_ge (σ : BoxSpec) (g : BGen) (w : List BGen) {j : ℕ} (hj : (substW σ w).length ≤ j) :
    tagAt σ (g :: w) j = (pieceTags σ g).getD (j - (substW σ w).length) none := by
  simp only [tagAt, tagsW]
  rw [List.getD_append_right _ _ _ _ (by rw [tagsW_length]; exact hj), tagsW_length]

/-- The local edges of a box: the edges of its local run (empty when the run fails). -/
def localEdges (σ : BoxSpec) (b : ℕ) : List (ℕ × ℕ) :=
  ((gRunFrom (σ.nIn b) (boxW σ b) (windowState (σ.nIn b))).map GState.edges).getD []

end Lightlike.TemperleyLieb
