import Mathlib
import Lightlike.TemperleyLieb.ClassKeys
import Lightlike.TemperleyLieb.StrandBoxes

/-!
# The wiring of a word with boxes, read off a run

A word with boxes is wired by its bends: following a strand from a port of a box through cups and caps only, one
reaches another port, or the strand closes into a loop of bends. The run `oRun` reads this wiring without looking
inside the boxes. It keeps, for each open strand, the key of its class: a port `(b, p)` of a box (input `p < nIn b`,
output `nIn b + u`) when the strand's lower part reaches a box, or a number when it is made of bends only; and the key
of every port met so far. A cap or a box input merges two classes (renaming one key to the other, a port key
surviving); a cap on the two ends of one class of bends closes a loop.

`oRun_inv` relates the run to the strand graph of the word with any valid contents: among the open strands and the
marks of the ports, connectivity through edges with an unmarked end is equality of keys, and the components without
a marked vertex are the loops counted, the classes of bends still open and the generators still to come.

Beyond QU2: the wiring of any planar diagram with coupons, by a run over its letters, independent of what the
coupons hold.
-/

namespace Lightlike.TemperleyLieb

/-- The key of a class: a port of a box, or a number for a class of bends. -/
abbrev OKey := (ℕ × ℕ) ⊕ ℕ

/-- The state of the wiring run: the keys of the open strands, the keys of the ports met, the loops of bends. -/
structure ORun where
  /-- the key of each open strand -/
  ends : List OKey
  /-- each port met, with the key of its class -/
  marks : List ((ℕ × ℕ) × OKey)
  /-- the loops made of bends only -/
  loops : ℕ
  deriving DecidableEq

/-- Rename the key `x` to `y` everywhere. -/
def ORun.rename (x y : OKey) (o : ORun) : ORun :=
  ⟨o.ends.map (ren x y), o.marks.map fun m => (m.1, ren x y m.2), o.loops⟩

/-- The renaming that merges the classes with keys `a` and `b`, keeping a port key (none when they agree). -/
def mergeRen (a b : OKey) : OKey → OKey := if a = b then id else if a.isLeft then ren b a else ren a b

/-- Merge the classes with keys `a` and `b`. -/
def ORun.merge (a b : OKey) (o : ORun) : ORun :=
  ⟨o.ends.map (mergeRen a b), o.marks.map fun m => (m.1, mergeRen a b m.2), o.loops⟩

/-- A cap on the open strands `p`, `p + 1`. -/
def ORun.cap (p : ℕ) (o : ORun) : ORun :=
  let a := o.ends.getD p (.inr 0)
  let b := o.ends.getD (p + 1) (.inr 0)
  let o' := o.merge a b
  ⟨o'.ends.take p ++ o'.ends.drop (p + 2), o'.marks, o.loops + if a = b ∧ a.isRight then 1 else 0⟩

/-- The first `t` inputs of the box `b` on the strands from `s`, the lowest first: each input port joins the class
of its strand. -/
def ORun.boxIns (b s : ℕ) : ℕ → ORun → ORun
  | 0, o => o
  | t + 1, o =>
    let o1 := ORun.boxIns b s t o
    ORun.merge (.inl (b, t)) (o1.ends.getD (s + t) (.inr 0))
      ⟨o1.ends, ((b, t), .inl (b, t)) :: o1.marks, o1.loops⟩

/-- The box `b` with `n` inputs and `m` outputs on the strands from `s`. -/
def ORun.box (n m b s : ℕ) (o : ORun) : ORun :=
  let o1 := ORun.boxIns b s n o
  ⟨o1.ends.take s ++ (List.range m).map (fun u => .inl (b, n + u)) ++ o1.ends.drop (s + n),
    (List.range m).map (fun u => ((b, n + u), .inl (b, n + u))) ++ o1.marks, o1.loops⟩

/-- One generator of a word with boxes, the `j`-th of the word. -/
def oStep (σ : BoxSpec) (j : ℕ) : BGen → ORun → Option ORun
  | .cup i, o => if i ≤ o.ends.length then
      some ⟨o.ends.take i ++ [.inr j, .inr j] ++ o.ends.drop i, o.marks, o.loops⟩ else none
  | .cap p, o => if p + 1 < o.ends.length then some (o.cap p) else none
  | .box b s, o => if s + σ.nIn b ≤ o.ends.length then some (o.box (σ.nIn b) (σ.nOut b) b s) else none

/-- **The wiring run** of a word with boxes, in the order of application; it uses only the numbers of inputs and
outputs of the boxes. -/
def oRun (σ : BoxSpec) : List BGen → Option ORun
  | [] => some ⟨[], [], 0⟩
  | g :: w => (oRun σ w).bind (oStep σ w.length g)

/-- Non-vacuity: a cup closed by a box that caps two strands, with and without a zigzag bend, wires the box's two
inputs together; a bare loop of bends is one loop. -/
example : (oRun capBox [.box 0 0, .cup 0]).map (·.marks) = some [((0, 1), .inl (0, 1)), ((0, 0), .inl (0, 1))] ∧
    (oRun capBox [.box 0 0, .cap 1, .cup 2, .cup 0]).map (·.marks) =
      some [((0, 1), .inl (0, 1)), ((0, 0), .inl (0, 1))] ∧
    (oRun capBox [.cap 0, .cup 0]).map (·.loops) = some 1 := by decide

/-! ### The invariant -/

/-- The edges with an unmarked end, on the vertices below `N`. -/
def oRel (N : ℕ) (E : List (ℕ × ℕ)) (P : Fin N → Prop) (u v : Fin N) : Prop := (u.1, v.1) ∈ E ∧ (¬ P u ∨ ¬ P v)

/-- A port `(b, p)` of a box is one of its `nIn b + nOut b` strands. -/
def IsPort (σ : BoxSpec) (d : ℕ × ℕ) : Prop := d.2 < σ.nIn d.1 + σ.nOut d.1

/-- The tag of the mark of a port: the cup of an input's zigzag, or the cap of an output's zigzag. -/
def portTag (σ : BoxSpec) (d : ℕ × ℕ) : ℕ × ℕ :=
  if d.2 < σ.nIn d.1 then (d.1, 2 * d.2)
  else (d.1, 2 * σ.nIn d.1 + (σ.word d.1).length + 2 * (d.2 - σ.nIn d.1) + 1)

/-- Ports have distinct tags. -/
lemma portTag_inj (σ : BoxSpec) {d d' : ℕ × ℕ} (h : portTag σ d = portTag σ d') : d = d' := by
  obtain ⟨b, p⟩ := d
  obtain ⟨b', p'⟩ := d'
  simp only [portTag] at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, h⟩ := h <;>
    simp only [Prod.mk.injEq, true_and] <;> omega

/-- The watched vertices of the strand graph: generators run so far that are unmarked or marks of ports. -/
def Watched (σ : BoxSpec) (w : List BGen) {N : ℕ} (x : Fin N) : Prop :=
  x.1 < (substW σ w).length ∧ (tagAt σ w x.1 = none ∨ ∃ d, IsPort σ d ∧ tagAt σ w x.1 = some (portTag σ d))

/-- The unmarked vertices from `L` on. -/
noncomputable def upc (N : ℕ) (P : Fin N → Prop) (L : ℕ) : ℕ := Nat.card {x : Fin N // L ≤ x.1 ∧ ¬ P x}

/-- One more vertex run, unmarked. -/
lemma upc_succ_un {N : ℕ} (P : Fin N → Prop) {L : ℕ} (hL : L < N) (hp : ¬ P ⟨L, hL⟩) :
    upc N P L = upc N P (L + 1) + 1 := by
  classical
  unfold upc
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun x : Fin N => L ≤ x.1 ∧ ¬ P x) =
      insert ⟨L, hL⟩ (Finset.univ.filter fun x : Fin N => L + 1 ≤ x.1 ∧ ¬ P x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge L x.1 with h | h
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl (Fin.ext (by simp; omega))
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hp⟩
      · exact ⟨by omega, h2⟩
  rw [this, Finset.card_insert_of_notMem (by simp)]

/-- One more vertex run, marked. -/
lemma upc_succ_mk {N : ℕ} (P : Fin N → Prop) {L : ℕ} (hL : L < N) (hp : P ⟨L, hL⟩) :
    upc N P L = upc N P (L + 1) := by
  unfold upc
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩)
  rcases Nat.lt_or_ge L x.1 with h | h
  · exact h
  · exact absurd (show x = ⟨L, hL⟩ from Fin.ext (by simp; omega)) (fun e => h2 (e ▸ hp))

/-- An entry of a list with two entries inserted. -/
lemma getD_insert2 {β : Type*} (l : List β) {i : ℕ} (hi : i ≤ l.length) (a c d : β) (s : ℕ) :
    (l.take i ++ [a, c] ++ l.drop i).getD s d =
      if s < i then l.getD s d else if s = i then a else if s = i + 1 then c else l.getD (s - 2) d := by
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  by_cases h1 : s < i
  · rw [ite_pos' h1, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h1]
  rw [ite_neg' h1, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_take, Nat.min_eq_left hi]
  by_cases h2 : s = i
  · subst h2; simp
  by_cases h3 : s = i + 1
  · subst h3; simp
  rw [ite_neg' h2, ite_neg' h3, List.getElem?_append_right (by simp; omega), List.getElem?_drop]
  simp only [List.length_cons, List.length_nil]
  congr 2; omega

/-- **The invariant of the wiring run** against the strand graph `st` of a word `w` with boxes, the marking `P`
agreeing with the tags on the generators run, and keys `k` of the watched vertices. -/
structure OInv (σ : BoxSpec) (w : List BGen) (N : ℕ) (P : Fin N → Prop) (st : GState) (o : ORun)
    (k : Fin N → OKey) : Prop where
  len : o.ends.length = st.len
  src_lt : ∀ s < st.len, st.src s < (substW σ w).length
  src_un : ∀ s < st.len, tagAt σ w (st.src s) = none
  edge_lt : ∀ e ∈ st.edges, e.1 < (substW σ w).length ∧ e.2 < (substW σ w).length
  edge_w : ∀ e ∈ st.edges, ∀ (h1 : e.1 < N) (h2 : e.2 < N), (¬ P ⟨e.1, h1⟩ ∨ ¬ P ⟨e.2, h2⟩) →
    Watched σ w (⟨e.1, h1⟩ : Fin N) ∧ Watched σ w (⟨e.2, h2⟩ : Fin N)
  rep : KeyRep (oRel N st.edges P) (Watched σ w) k
  ends : ∀ s (_ : s < st.len) (h : st.src s < N), k ⟨st.src s, h⟩ = o.ends.getD s (.inr 0)
  marks : ∀ (x : Fin N) d, x.1 < (substW σ w).length → IsPort σ d → tagAt σ w x.1 = some (portTag σ d) →
    o.marks.lookup d = some (k x)
  inl_mark : ∀ x, Watched σ w x → ∀ d, k x = .inl d →
    ∃ y : Fin N, y.1 < (substW σ w).length ∧ IsPort σ d ∧ tagAt σ w y.1 = some (portTag σ d) ∧ k y = .inl d
  port_inl : ∀ (x : Fin N) d, x.1 < (substW σ w).length → IsPort σ d → tagAt σ w x.1 = some (portTag σ d) →
    (k x).isLeft
  inr_lt : ∀ x, Watched σ w x → ∀ c, k x = .inr c → c < w.length
  inl_box : ∀ x, Watched σ w x → ∀ d, k x = .inl d → d.1 ∈ boxesW w
  two : ∀ c, o.ends.count (.inr c) = 0 ∨ o.ends.count (.inr c) = 2
  count : 2 * unmarked (oRel N st.edges P) P =
    2 * o.loops + o.ends.countP (fun x => x.isRight) + 2 * upc N P (substW σ w).length

variable {σ : BoxSpec}

/-- A vertex on no edge is connected only to itself. -/
lemma oRel_isolated {N : ℕ} {E : List (ℕ × ℕ)} {P : Fin N → Prop} {v : ℕ} (hv : ∀ e ∈ E, e.1 ≠ v ∧ e.2 ≠ v)
    {x y : Fin N} (h : Relation.EqvGen (oRel N E P) x y) : x.1 = v ↔ y.1 = v :=
  eqvGen_edgeRel_isolated hv (eqvGen_of_outer (r := edgeRel N E) h)

/-- Watching is unchanged on the generators run before a new one. -/
lemma watched_cons_lt {w : List BGen} (g : BGen) {N : ℕ} {x : Fin N} (hx : x.1 < (substW σ w).length) :
    Watched σ (g :: w) x ↔ Watched σ w x := by
  have hl : (substW σ w).length ≤ (substW σ (g :: w)).length := by simp [substW]
  simp only [Watched, tagAt_cons_lt σ g w hx]
  exact ⟨fun h => ⟨hx, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

/-- The keys of the open strands are keys of watched vertices. -/
lemma OInv.end_key {w : List BGen} {N : ℕ} {P : Fin N → Prop} {st : GState} {o : ORun} {k : Fin N → OKey}
    (I : OInv σ w N P st o k) (hN : (substW σ w).length ≤ N) {e : OKey} (he : e ∈ o.ends) :
    ∃ x, Watched σ w x ∧ k x = e := by
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem he
  have hs' : s < st.len := I.len ▸ hs
  have h := I.src_lt s hs'
  refine ⟨⟨st.src s, by omega⟩, ⟨h, Or.inl (I.src_un s hs')⟩, ?_⟩
  rw [I.ends s hs', List.getD_eq_getElem _ _ hs]

/-- **A bend cup**: its vertex makes two strands of a new class of bends. -/
lemma OInv.cup {w : List BGen} {N : ℕ} {P : Fin N → Prop} {st : GState} {o : ORun} {k : Fin N → OKey}
    (I : OInv σ w N P st o k) {i : ℕ} (hi : i ≤ st.len) (hN : (substW σ w).length + 1 ≤ N)
    (hP : ∀ x : Fin N, x.1 < (substW σ w).length + 1 → (P x ↔ (tagAt σ (.cup i :: w) x.1).isSome)) :
    OInv σ (.cup i :: w) N P
      ⟨st.len + 2, fun s => if s < i then st.src s else if s < i + 2 then (substW σ w).length else st.src (s - 2),
        st.edges⟩
      ⟨o.ends.take i ++ [.inr w.length, .inr w.length] ++ o.ends.drop i, o.marks, o.loops⟩
      (Function.update k ⟨(substW σ w).length, by omega⟩ (.inr w.length)) := by
  set L := (substW σ w).length with hL
  have hlen : (substW σ (.cup i :: w)).length = L + 1 := by simp [substW, piece, hL]
  have htL : tagAt σ (.cup i :: w) L = none := by rw [tagAt_cons_ge σ _ w le_rfl, Nat.sub_self]; rfl
  set x0 : Fin N := ⟨L, by omega⟩
  have hw : ∀ x : Fin N, Watched σ (.cup i :: w) x → Watched σ w x ∨ x = x0 := by
    intro x hx
    by_cases h : x.1 < L
    · exact Or.inl ((watched_cons_lt _ h).1 hx)
    · exact Or.inr (Fin.ext (by have := hx.1; rw [hlen] at this; simp [x0]; omega))
  have hne : ∀ x : Fin N, x.1 < L → x ≠ x0 := fun x hx h => by rw [h] at hx; simp [x0] at hx
  have hendlt : ∀ c, Sum.inr c ∈ o.ends → c < w.length := by
    intro c hc
    obtain ⟨x, hx, hk⟩ := I.end_key (by omega) hc
    exact I.inr_lt x hx c hk
  have hil : i ≤ o.ends.length := I.len ▸ hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [I.len]; omega
  · intro s hs
    simp only at hs ⊢
    rw [hlen]
    split_ifs
    · have := I.src_lt s (by omega); omega
    · omega
    · have := I.src_lt (s - 2) (by omega); omega
  · intro s hs
    simp only at hs ⊢
    split_ifs
    · rw [tagAt_cons_lt σ _ w (I.src_lt s (by omega))]; exact I.src_un s (by omega)
    · exact htL
    · rw [tagAt_cons_lt σ _ w (I.src_lt (s - 2) (by omega))]; exact I.src_un (s - 2) (by omega)
  · intro e he; have := I.edge_lt e he; rw [hlen]; omega
  · intro e he h1 h2 hu
    obtain ⟨w1, w2⟩ := I.edge_w e he h1 h2 hu
    exact ⟨(watched_cons_lt _ w1.1).2 w1, (watched_cons_lt _ w2.1).2 w2⟩
  · have hiso : ∀ y, Relation.EqvGen (oRel N st.edges P) x0 y → y = x0 := fun y hy =>
      Fin.ext ((oRel_isolated (v := L) (fun e he => by have := I.edge_lt e he; omega) hy).1 rfl)
    have := I.rep.insert hiso (c := .inr w.length) (fun u hu _ h => by
      have := I.inr_lt u hu _ h; omega)
    exact this.mono (fun u hu => (hw u hu).imp id id) (fun _ _ => rfl)
  · intro s hs h
    simp only at hs ⊢
    rw [getD_insert2 _ hil]
    by_cases h1 : s < i
    · have hs1 := I.src_lt s (by omega)
      rw [show (⟨_, h⟩ : Fin N) = ⟨st.src s, by omega⟩ from Fin.ext (by simp only; rw [ite_pos' h1]),
        ite_pos' h1, Function.update_of_ne (hne _ hs1)]
      exact I.ends s (by omega) _
    by_cases h2 : s < i + 2
    · rw [show (⟨_, h⟩ : Fin N) = x0 from Fin.ext (by simp only [x0]; rw [ite_neg' h1, ite_pos' h2]),
        Function.update_self, ite_neg' h1]
      by_cases h3 : s = i
      · rw [ite_pos' h3]
      · rw [ite_neg' h3, ite_pos' (by omega)]
    · have hs1 := I.src_lt (s - 2) (by omega)
      rw [show (⟨_, h⟩ : Fin N) = ⟨st.src (s - 2), by omega⟩ from
          Fin.ext (by simp only; rw [ite_neg' h1, ite_neg' h2]),
        ite_neg' h1, ite_neg' (by omega), ite_neg' (by omega), Function.update_of_ne (hne _ hs1)]
      exact I.ends (s - 2) (by omega) _
  · intro x d hx hd ht
    by_cases h : x.1 < L
    · rw [tagAt_cons_lt σ _ w h] at ht
      rw [Function.update_of_ne (hne x h)]; exact I.marks x d h hd ht
    · rw [hlen] at hx
      rw [show x.1 = L by omega, htL] at ht; cases ht
  · intro x hx d hk
    rcases hw x hx with hx | rfl
    · rw [Function.update_of_ne (hne x hx.1)] at hk
      obtain ⟨y, hy, hd, ht, hky⟩ := I.inl_mark x hx d hk
      exact ⟨y, by rw [hlen]; omega, hd, by rw [tagAt_cons_lt σ _ w hy]; exact ht,
        by rw [Function.update_of_ne (hne y hy)]; exact hky⟩
    · simp at hk
  · intro x d hx hd ht
    by_cases h : x.1 < L
    · rw [tagAt_cons_lt σ _ w h] at ht
      rw [Function.update_of_ne (hne x h)]; exact I.port_inl x d h hd ht
    · rw [hlen] at hx
      rw [show x.1 = L by omega, htL] at ht; cases ht
  · intro x hx c hk
    rcases hw x hx with hx | rfl
    · rw [Function.update_of_ne (hne x hx.1)] at hk
      have := I.inr_lt x hx c hk; simp only [List.length_cons]; omega
    · simp at hk; simp [hk]
  · intro x hx d hk
    rcases hw x hx with hx | rfl
    · rw [Function.update_of_ne (hne x hx.1)] at hk
      exact I.inl_box x hx d hk
    · simp at hk
  · intro c
    have ha := List.count_append (a := (Sum.inr c : OKey)) (l₁ := o.ends.take i) (l₂ := o.ends.drop i)
    rw [List.take_append_drop] at ha
    simp only [List.count_append, List.count_cons, List.count_nil]
    by_cases hc : c = w.length
    · subst hc
      have : o.ends.count (.inr w.length) = 0 :=
        List.count_eq_zero.2 fun h => by have := hendlt _ h; omega
      simp only [beq_self_eq_true, ite_true]
      omega
    · have : (Sum.inr w.length : OKey) ≠ .inr c := fun h => hc (Sum.inr_injective h).symm
      simp only [beq_iff_eq, this, ite_false]
      rcases I.two c with h | h <;> omega
  · have hcnt := I.count
    have ha := List.countP_append (p := fun x : OKey => x.isRight) (l₁ := o.ends.take i) (l₂ := o.ends.drop i)
    rw [List.take_append_drop] at ha
    simp only [List.countP_append, List.countP_cons, List.countP_nil]
    have hd : upc N P (substW σ (.cup i :: w)).length = upc N P (L + 1) := by rw [hlen]
    have hu := upc_succ_un P (L := L) (by omega) (by rw [hP x0 (by simp [x0]), htL]; simp)
    have hu' : upc N P (substW σ w).length = upc N P (L + 1) + 1 := hu
    simp only [Sum.isRight_inr, ite_true]
    omega

end Lightlike.TemperleyLieb
