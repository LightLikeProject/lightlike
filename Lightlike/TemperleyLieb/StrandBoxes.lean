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

/-- The tag of a generator of a box piece. -/
lemma pieceTags_box_getD (σ : BoxSpec) (b s k : ℕ) :
    (pieceTags σ (.box b s)).getD k none =
      if k < (boxW σ b).length ∧ markedLoc σ b k then some (b, k) else none := by
  simp only [pieceTags]
  by_cases hk : k < (boxW σ b).length
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp [hk]
  · rw [List.getD_eq_default _ _ (by simpa using hk)]
    simp [hk]

/-- A marked local generator lies within the box's word. -/
lemma markedLoc_lt (σ : BoxSpec) {b k : ℕ} (h : markedLoc σ b k) : k < (boxW σ b).length := by
  simp only [boxW, List.length_append, marksW_length]
  unfold markedLoc at h; omega

/-- The box `b` occurs in the word. -/
def BoxIn (b : ℕ) (w : List BGen) : Prop := ∃ s, BGen.box b s ∈ w

/-- The local runs of the boxes succeed and end on their output strands. -/
def BoxSpec.Valid (σ : BoxSpec) : Prop :=
  ∀ b, ∃ ls, gRunFrom (σ.nIn b) (boxW σ b) (windowState (σ.nIn b)) = some ls ∧ ls.len = σ.nOut b

/-- **The marked part of the strand graph of a word with boxes**: when the bends and boxes fit, the strand word
runs; an edge between two tagged generators joins two marked generators of one box and is one of the box's local
edges; and every local edge between marked generators of a box of the word is an edge of the graph. -/
theorem substW_run (σ : BoxSpec) (hσ : σ.Valid) : ∀ (w : List BGen) (len : ℕ), fitsW σ w = some len →
    ∃ st, gRun (substW σ w) = some st ∧ st.len = len ∧
      (∀ a c, (a, c) ∈ st.edges → ∀ t1 t2, tagAt σ w a = some t1 → tagAt σ w c = some t2 →
        t1.1 = t2.1 ∧ (σ.nIn t1.1 + t1.2, σ.nIn t1.1 + t2.2) ∈ localEdges σ t1.1) ∧
      (∀ b x y, BoxIn b w → (x, y) ∈ localEdges σ b → σ.nIn b ≤ x → σ.nIn b ≤ y →
        markedLoc σ b (x - σ.nIn b) → markedLoc σ b (y - σ.nIn b) →
          ∃ a c, (a, c) ∈ st.edges ∧ tagAt σ w a = some (b, x - σ.nIn b) ∧ tagAt σ w c = some (b, y - σ.nIn b))
  | [], len, h => by
    simp only [fitsW, Option.some.injEq] at h
    subst h
    refine ⟨⟨0, fun _ => 0, []⟩, rfl, rfl, fun a c he => by simp at he, fun b x y hb => ?_⟩
    obtain ⟨s, hs⟩ := hb; simp at hs
  | g :: w, len, h => by
    simp only [fitsW, Option.bind_eq_some_iff] at h
    obtain ⟨len0, h0, hg⟩ := h
    obtain ⟨st0, hst0, hlen0, hI1, hI2⟩ := substW_run σ hσ w len0 h0
    set L := (substW σ w).length with hL
    obtain ⟨_, _, _, _, _, hsrc, hedge, _, _⟩ := gRun_inv (substW σ w) L le_rfl st0 hst0
    have hrun : gRun (substW σ (g :: w)) = gRunFrom L (piece σ g) st0 := by
      rw [substW, gRun_append, hst0, Option.bind_some]
    -- old edges keep their tags
    have old1 : ∀ a c, (a, c) ∈ st0.edges → ∀ t1 t2, tagAt σ (g :: w) a = some t1 →
        tagAt σ (g :: w) c = some t2 → t1.1 = t2.1 ∧ (σ.nIn t1.1 + t1.2, σ.nIn t1.1 + t2.2) ∈ localEdges σ t1.1 := by
      intro a c he t1 t2 h1 h2
      have hb := hedge _ he
      rw [tagAt_cons_lt σ g w hb.1] at h1
      rw [tagAt_cons_lt σ g w hb.2] at h2
      exact hI1 a c he t1 t2 h1 h2
    have old2 : ∀ b x y, BoxIn b w → (x, y) ∈ localEdges σ b → σ.nIn b ≤ x → σ.nIn b ≤ y →
        markedLoc σ b (x - σ.nIn b) → markedLoc σ b (y - σ.nIn b) →
          ∃ a c, (a, c) ∈ st0.edges ∧ tagAt σ (g :: w) a = some (b, x - σ.nIn b) ∧
            tagAt σ (g :: w) c = some (b, y - σ.nIn b) := by
      intro b x y hb hxy hx hy mx my
      obtain ⟨a, c, he, ha, hc⟩ := hI2 b x y hb hxy hx hy mx my
      have hb' := hedge _ he
      exact ⟨a, c, he, by rw [tagAt_cons_lt σ g w hb'.1]; exact ha, by rw [tagAt_cons_lt σ g w hb'.2]; exact hc⟩
    have boxIn_cons : ∀ b, BoxIn b (g :: w) → (∃ s, g = .box b s) ∨ BoxIn b w := by
      rintro b ⟨s, hs⟩
      rcases List.mem_cons.1 hs with hs | hs
      · exact Or.inl ⟨s, hs.symm⟩
      · exact Or.inr ⟨s, hs⟩
    cases g with
    | cup i =>
      simp only at hg
      split_ifs at hg with hi
      simp only [Option.some.injEq] at hg
      subst hg
      have hr : gRun (substW σ (.cup i :: w)) = gStep L (.cup i) st0 := by rw [hrun]; simp [piece, gRunFrom]
      rw [gStep, ite_pos' (show i ≤ st0.len by omega)] at hr
      refine ⟨_, hr, by simp only; omega, ?_, ?_⟩
      · intro a c he; exact old1 a c he
      · intro b x y hb
        rcases boxIn_cons b hb with ⟨s, hs⟩ | hb
        · cases hs
        · exact old2 b x y hb
    | cap p =>
      simp only at hg
      split_ifs at hg with hp
      simp only [Option.some.injEq] at hg
      subst hg
      have hr : gRun (substW σ (.cap p :: w)) = gStep L (.cap p) st0 := by rw [hrun]; simp [piece, gRunFrom]
      rw [gStep, ite_pos' (show p + 1 < st0.len by omega)] at hr
      refine ⟨_, hr, by simp only; omega, ?_, ?_⟩
      · intro a c he t1 t2 h1 h2
        simp only [List.mem_cons, Prod.mk.injEq] at he
        have hLt : tagAt σ (.cap p :: w) L = none := by
          rw [tagAt_cons_ge σ _ w le_rfl, Nat.sub_self]; rfl
        rcases he with ⟨_, rfl⟩ | ⟨rfl, _⟩ | he
        · simp [hLt] at h2
        · simp [hLt] at h1
        · exact old1 a c he t1 t2 h1 h2
      · intro b x y hb
        rcases boxIn_cons b hb with ⟨s, hs⟩ | hb
        · cases hs
        · intro hxy hx hy mx my
          obtain ⟨a, c, he, ha, hc⟩ := old2 b x y hb hxy hx hy mx my
          exact ⟨a, c, by simp [he], ha, hc⟩
    | box b s =>
      simp only at hg
      split_ifs at hg with hfit
      simp only [Option.some.injEq] at hg
      subst hg
      obtain ⟨ls, hls, hlsl⟩ := hσ b
      have hloc : localEdges σ b = ls.edges := by simp [localEdges, hls]
      have hglob := gRunFrom_shift st0 s (σ.nIn b) L (by omega) (boxW σ b) ls hls
      refine ⟨_, by rw [hrun]; exact hglob, by simp [embedState, hlen0, hlsl], ?_, ?_⟩
      · intro a c he t1 t2 h1 h2
        simp only [embedState, List.mem_append, List.mem_map] at he
        rcases he with ⟨⟨x, y⟩, hxy, he⟩ | he
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have hpl := boxW_edges_placeholder σ b ls hls (x, y) hxy
          have tagNew : ∀ z, σ.nIn b ≤ z → tagAt σ (.box b s :: w) (relabel st0 s (σ.nIn b) L z) =
              if z - σ.nIn b < (boxW σ b).length ∧ markedLoc σ b (z - σ.nIn b) then some (b, z - σ.nIn b)
                else none := by
            intro z hz
            simp only [relabel, ite_neg' (show ¬ z < σ.nIn b by omega)]
            rw [tagAt_cons_ge σ _ w (by omega), pieceTags_box_getD, show L + (z - σ.nIn b) - L = z - σ.nIn b by omega]
          by_cases hx : x < σ.nIn b
          · obtain ⟨hy, my⟩ := hpl.1 hx
            rw [tagNew y hy] at h2; simp [my] at h2
          by_cases hy : y < σ.nIn b
          · obtain ⟨hx', mx⟩ := hpl.2 hy
            rw [tagNew x hx'] at h1; simp [mx] at h1
          push Not at hx hy
          rw [tagNew x hx] at h1
          rw [tagNew y hy] at h2
          split_ifs at h1 h2 with c1 c2; simp only [Option.some.injEq] at h1 h2
          subst h1; subst h2
          refine ⟨rfl, ?_⟩
          simp only
          rw [hloc, show σ.nIn b + (x - σ.nIn b) = x by omega, show σ.nIn b + (y - σ.nIn b) = y by omega]
          exact hxy
        · exact old1 a c he t1 t2 h1 h2
      · intro b' x y hb hxy hx hy mx my
        rcases boxIn_cons b' hb with ⟨s', hs⟩ | hb
        · cases hs
          refine ⟨L + (x - σ.nIn b), L + (y - σ.nIn b), ?_, ?_, ?_⟩
          · simp only [embedState, List.mem_append, List.mem_map]
            refine Or.inl ⟨(x, y), by rw [← hloc]; exact hxy, ?_⟩
            simp [relabel, show ¬ x < σ.nIn b by omega, show ¬ y < σ.nIn b by omega]
          · rw [tagAt_cons_ge σ _ w (by omega), pieceTags_box_getD, show L + (x - σ.nIn b) - L = x - σ.nIn b by omega,
              ite_pos' ⟨markedLoc_lt σ mx, mx⟩]
          · rw [tagAt_cons_ge σ _ w (by omega), pieceTags_box_getD, show L + (y - σ.nIn b) - L = y - σ.nIn b by omega,
              ite_pos' ⟨markedLoc_lt σ my, my⟩]
        · obtain ⟨a, c, he, ha, hc⟩ := old2 b' x y hb hxy hx hy mx my
          exact ⟨a, c, by simp [embedState, he], ha, hc⟩

/-- The box names of a word with boxes. -/
def boxesW : List BGen → List ℕ
  | [] => []
  | .box b _ :: w => b :: boxesW w
  | _ :: w => boxesW w

/-- A box occurs in the word exactly when its name is among the box names. -/
lemma boxIn_iff (b : ℕ) : ∀ w, BoxIn b w ↔ b ∈ boxesW w
  | [] => by simp [BoxIn, boxesW]
  | g :: w => by
    have ih := boxIn_iff b w
    cases g with
    | cup i => simp only [boxesW, ← ih, BoxIn, List.mem_cons, reduceCtorEq, false_or]
    | cap i => simp only [boxesW, ← ih, BoxIn, List.mem_cons, reduceCtorEq, false_or]
    | box c s =>
      simp only [boxesW, List.mem_cons, ← ih, BoxIn, BGen.box.injEq]
      constructor
      · rintro ⟨s', ⟨hb, _⟩ | hs⟩
        · exact Or.inl hb
        · exact Or.inr ⟨s', hs⟩
      · rintro (hb | ⟨s', hs⟩)
        · exact ⟨s, Or.inl ⟨hb, rfl⟩⟩
        · exact ⟨s', Or.inr hs⟩

/-- **What a tag says**: a tagged generator is a marked generator of a box of the word. -/
lemma tagAt_some (σ : BoxSpec) : ∀ (w : List BGen) {j : ℕ} {t : ℕ × ℕ}, tagAt σ w j = some t →
    t.1 ∈ boxesW w ∧ markedLoc σ t.1 t.2 ∧ j < (substW σ w).length
  | [], j, t, h => by simp [tagAt, tagsW] at h
  | g :: w, j, t, h => by
    by_cases hj : j < (substW σ w).length
    · rw [tagAt_cons_lt σ g w hj] at h
      obtain ⟨h1, h2, h3⟩ := tagAt_some σ w h
      refine ⟨?_, h2, by simp [substW]; omega⟩
      cases g <;> simp [boxesW, h1]
    · push Not at hj
      rw [tagAt_cons_ge σ g w hj] at h
      cases g with
      | cup i => simp [pieceTags, List.getD] at h
      | cap i => simp [pieceTags, List.getD] at h
      | box b s =>
        rw [pieceTags_box_getD] at h
        split_ifs at h with hc
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨by simp [boxesW], hc.2, ?_⟩
        simp only [substW, piece, List.length_append, List.length_map]
        omega

/-- **Every marked generator of every box is tagged.** -/
lemma tagAt_exists (σ : BoxSpec) : ∀ (w : List BGen) {b k : ℕ}, b ∈ boxesW w → markedLoc σ b k →
    ∃ j, j < (substW σ w).length ∧ tagAt σ w j = some (b, k)
  | [], b, k, h, _ => by simp [boxesW] at h
  | g :: w, b, k, h, hk => by
    have lift : ∀ j, j < (substW σ w).length → tagAt σ w j = some (b, k) →
        ∃ j, j < (substW σ (g :: w)).length ∧ tagAt σ (g :: w) j = some (b, k) := fun j hj ht =>
      ⟨j, by simp [substW]; omega, by rw [tagAt_cons_lt σ g w hj]; exact ht⟩
    cases g with
    | cup i => obtain ⟨j, hj, ht⟩ := tagAt_exists σ w (by simpa [boxesW] using h) hk; exact lift j hj ht
    | cap i => obtain ⟨j, hj, ht⟩ := tagAt_exists σ w (by simpa [boxesW] using h) hk; exact lift j hj ht
    | box c s =>
      by_cases hc : b = c
      · subst hc
        refine ⟨(substW σ w).length + k, ?_, ?_⟩
        · have := markedLoc_lt σ hk
          simp only [substW, piece, List.length_append, List.length_map]; omega
        · rw [tagAt_cons_ge σ _ w (by omega), pieceTags_box_getD, Nat.add_sub_cancel_left,
            ite_pos' ⟨markedLoc_lt σ hk, hk⟩]
      · obtain ⟨j, hj, ht⟩ := tagAt_exists σ w (by simp [boxesW, hc] at h; exact h) hk
        exact lift j hj ht

/-- **Tags are unique** when every box occurs once. -/
lemma tagAt_inj (σ : BoxSpec) : ∀ (w : List BGen), (boxesW w).Nodup → ∀ {j j' : ℕ} {t : ℕ × ℕ},
    tagAt σ w j = some t → tagAt σ w j' = some t → j = j'
  | [], _, j, j', t, h, _ => by simp [tagAt, tagsW] at h
  | g :: w, hnd, j, j', t, h, h' => by
    have hnd' : (boxesW w).Nodup := by cases g <;> simp_all [boxesW]
    have hnew : ∀ i, (substW σ w).length ≤ i → tagAt σ (g :: w) i = some t →
        (∃ b s, g = .box b s ∧ t.1 = b ∧ i = (substW σ w).length + t.2) := by
      intro i hi hti
      rw [tagAt_cons_ge σ g w hi] at hti
      cases g with
      | cup _ => simp [pieceTags, List.getD] at hti
      | cap _ => simp [pieceTags, List.getD] at hti
      | box b s =>
        rw [pieceTags_box_getD] at hti
        split_ifs at hti with hc
        simp only [Option.some.injEq] at hti
        subst hti
        exact ⟨b, s, rfl, rfl, by omega⟩
    by_cases hj : j < (substW σ w).length <;> by_cases hj' : j' < (substW σ w).length
    · rw [tagAt_cons_lt σ g w hj] at h
      rw [tagAt_cons_lt σ g w hj'] at h'
      exact tagAt_inj σ w hnd' h h'
    · rw [tagAt_cons_lt σ g w hj] at h
      obtain ⟨b, s, rfl, hb, _⟩ := hnew j' (by omega) h'
      have := (tagAt_some σ w h).1
      simp [boxesW] at hnd
      exact absurd (hb ▸ this) hnd.1
    · rw [tagAt_cons_lt σ g w hj'] at h'
      obtain ⟨b, s, rfl, hb, _⟩ := hnew j (by omega) h
      have := (tagAt_some σ w h').1
      simp [boxesW] at hnd
      exact absurd (hb ▸ this) hnd.1
    · obtain ⟨_, _, _, _, e1⟩ := hnew j (by omega) h
      obtain ⟨_, _, _, _, e2⟩ := hnew j' (by omega) h'
      omega

end Lightlike.TemperleyLieb
