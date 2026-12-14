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

/-- The keys after the first `t` inputs of the box `b` on the strands from `s` of the ends `E`: the key of each
input's strand becomes the input's port, the last such input winning. -/
def ORun.boxKey (E : List OKey) (b s : ℕ) : ℕ → OKey → OKey
  | 0, z => z
  | t + 1, z => if z = E.getD (s + t) (.inr 0) then .inl (b, t) else ORun.boxKey E b s t z

/-- The box `b` with `n` inputs and `m` outputs on the strands from `s`: each input port joins the class of its
strand, each output port starts a strand. -/
def ORun.box (n m b s : ℕ) (o : ORun) : ORun :=
  let G := ORun.boxKey o.ends b s n
  ⟨(o.ends.map G).take s ++ (List.range m).map (fun u => .inl (b, n + u)) ++ (o.ends.map G).drop (s + n),
    (List.range m).map (fun u => ((b, n + u), .inl (b, n + u))) ++
      (List.range n).map (fun t => ((b, t), G (o.ends.getD (s + t) (.inr 0)))) ++
        o.marks.map (fun d => (d.1, G d.2)), o.loops⟩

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
example : (oRun capBox [.box 0 0, .cup 0]).map (·.marks) = some [((0, 0), .inl (0, 1)), ((0, 1), .inl (0, 1))] ∧
    (oRun capBox [.box 0 0, .cap 1, .cup 2, .cup 0]).map (·.marks) =
      some [((0, 0), .inl (0, 1)), ((0, 1), .inl (0, 1))] ∧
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

/-! ### Helpers for merges -/

/-- A vertex on no edge is connected only to itself. -/
lemma eqvGen_eq_of_noEdge {α : Type*} {r : α → α → Prop} {y : α} (hy : ∀ z, ¬ r y z ∧ ¬ r z y) {z : α}
    (h : Relation.EqvGen r y z) : z = y := by
  have key : ∀ a b, Relation.EqvGen r a b → (a = y ↔ b = y) := by
    intro a b hab
    induction hab with
    | rel a b h => exact ⟨fun ha => absurd (ha ▸ h) (hy b).1, fun hb => absurd (hb ▸ h) (hy a).2⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact ((key _ _ h).1 rfl)

/-- **Marked classes read on keys**: when every marked vertex is a watched vertex with a port key or is isolated,
and every port key in use is held by a marked watched vertex, an unmarked watched vertex reaches a marked one exactly
when its key is a port. -/
lemma hasMark_iff_key {α : Type*} {r : α → α → Prop} {P R : α → Prop} {k : α → OKey} (h : KeyRep r R k)
    (hmk : ∀ y, P y → (R y ∧ (k y).isLeft) ∨ ∀ z, Relation.EqvGen r y z → z = y)
    (hinl : ∀ x, R x → ∀ d, k x = .inl d → ∃ y, P y ∧ R y ∧ k y = .inl d) {x : α} (hx : R x) (hxP : ¬ P x) :
    HasMark r P x ↔ (k x).isLeft := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    rcases hmk y hy with ⟨hR, hl⟩ | hiso
    · rwa [← (h y x hR hx).1 hyx]
    · exact absurd (hiso x hyx ▸ hy) hxP
  · intro hl
    obtain ⟨d, hd⟩ : ∃ d, k x = .inl d := by cases hk : k x <;> simp_all
    obtain ⟨y, hy, hR, hky⟩ := hinl x hx d hd
    exact ⟨y, hy, (h y x hR hx).2 (hky.trans hd.symm)⟩

/-- The renaming of a merge: the key that is not kept goes to the kept one. -/
lemma mergeRen_eq {a b : OKey} (hab : a ≠ b) :
    mergeRen a b = ren (if a.isLeft then b else a) (if a.isLeft then a else b) := by
  unfold mergeRen; rw [ite_neg' hab]; split_ifs <;> rfl

/-- A merge keeps port keys ports. -/
lemma mergeRen_isLeft {a b z : OKey} (hz : z.isLeft) : (mergeRen a b z).isLeft := by
  unfold mergeRen ren
  by_cases h1 : a = b
  · rw [ite_pos' h1]; exact hz
  rw [ite_neg' h1]
  by_cases h2 : a.isLeft
  · rw [ite_pos' h2]; by_cases h : z = b
    · rw [ite_pos' h]; exact h2
    · rw [ite_neg' h]; exact hz
  · rw [ite_neg' h2]; by_cases h : z = a
    · subst h; exact absurd hz h2
    · rw [ite_neg' h]; exact hz

/-- A merge sends a key to itself or to the kept key. -/
lemma mergeRen_cases (a b z : OKey) : mergeRen a b z = z ∨ (z = a ∨ z = b) ∧ mergeRen a b z = mergeRen a b a := by
  unfold mergeRen ren
  by_cases h1 : z = a <;> by_cases h2 : z = b <;> split_ifs <;> simp_all

/-- Both merged keys go to the kept key. -/
lemma mergeRen_right (a b : OKey) : mergeRen a b b = mergeRen a b a := by
  unfold mergeRen ren; split_ifs <;> simp_all

/-- Looking up a renamed list of marks. -/
lemma lookup_map_snd (f : OKey → OKey) (d : ℕ × ℕ) :
    ∀ l : List ((ℕ × ℕ) × OKey), (l.map fun m => (m.1, f m.2)).lookup d = (l.lookup d).map f
  | [] => rfl
  | m :: l => by
    simp only [List.map_cons, List.lookup]
    by_cases h : d = m.1
    · simp [h]
    · have : (d == m.1) = false := by simpa using h
      simp only [this]; exact lookup_map_snd f d l

/-- Counting a key after a renaming. -/
lemma count_map_ren {x y : OKey} (hxy : x ≠ y) (z : OKey) : ∀ l : List OKey,
    (l.map (ren x y)).count z = (if z = x then 0 else l.count z) + (if z = y then l.count x else 0)
  | [] => by simp
  | e :: l => by
    have ih := count_map_ren hxy z l
    have hyx := Ne.symm hxy
    simp only [List.map_cons, List.count_cons, beq_iff_eq, ih, ren]
    by_cases h1 : e = x <;> by_cases h2 : z = x <;> by_cases h3 : z = y <;> by_cases h4 : e = z <;>
      subst_vars <;> simp_all <;> first | omega | (intro h; subst h; simp_all)

/-- Counting the strands of bends after a renaming. -/
lemma countP_map_ren {x y : OKey} : ∀ l : List OKey,
    (l.map (ren x y)).countP (fun z => z.isRight) + (if x.isRight ∧ y.isLeft then l.count x else 0) =
      l.countP (fun z => z.isRight) + (if x.isLeft ∧ y.isRight then l.count x else 0)
  | [] => by simp
  | e :: l => by
    have ih := countP_map_ren (x := x) (y := y) l
    simp only [List.map_cons, List.countP_cons, List.count_cons, beq_iff_eq, ren]
    by_cases h1 : e = x
    · subst h1; simp only [ite_true]
      cases e <;> cases y <;> simp_all <;> omega
    · simp only [h1, ite_false, add_zero]
      split_ifs at ih ⊢ <;> omega

/-- A list without its entries `p`, `p + 1`, read by position. -/
lemma getD_erase2 {β : Type*} (l : List β) {p : ℕ} (hp : p + 1 < l.length) (d : β) (s : ℕ) :
    (l.take p ++ l.drop (p + 2)).getD s d = l.getD (liftPos p s) d := by
  simp only [List.getD_eq_getElem?_getD, liftPos]
  by_cases h : s < p
  · rw [ite_pos' h, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h]
  · rw [ite_neg' h, List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    simp only [List.length_take, Nat.min_eq_left (by omega : p ≤ l.length)]
    congr 2; omega

/-- A list is its entries before `p`, the entries `p`, `p + 1`, and the rest. -/
lemma split2 {β : Type*} (l : List β) {p : ℕ} (hp : p + 1 < l.length) :
    l = l.take p ++ l[p] :: l[p + 1] :: l.drop (p + 2) := by
  conv_lhs => rw [← List.take_append_drop p l]
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]

/-- In a list where each key of bends occurs twice or not at all, merging two keys that occur. -/
lemma merge_count (E : List OKey) (htwo : ∀ c, E.count (.inr c) = 0 ∨ E.count (.inr c) = 2) {a1 a2 : OKey}
    (h1 : a1 ∈ E) (h2 : a2 ∈ E) (c : ℕ) :
    (E.map (mergeRen a1 a2)).count (.inr c) = 2 * (if mergeRen a1 a2 a1 = .inr c then 1 else 0) ∨
      (E.map (mergeRen a1 a2)).count (.inr c) = 2 + 2 * (if mergeRen a1 a2 a1 = .inr c then 1 else 0) := by
  have two : ∀ c', Sum.inr c' ∈ E → E.count (.inr c') = 2 := fun c' h => by
    rcases htwo c' with t | t
    · exact absurd (List.count_pos_iff.2 h) (by omega)
    · exact t
  by_cases h12 : a1 = a2
  · subst h12
    simp only [mergeRen, ite_true, List.map_id, id]
    by_cases hc : a1 = .inr c
    · subst hc; simp [two c h1]
    · simp only [hc, ite_false, mul_zero, add_zero]; rcases htwo c with t | t <;> simp [t]
  have hf := mergeRen_eq h12
  rcases a1 with d1 | c1 <;> rcases a2 with d2 | c2
  · simp only [Sum.isLeft_inl, ite_true] at hf
    rw [hf, count_map_ren (Ne.symm h12)]
    simp only [reduceCtorEq, ite_false, add_zero, ren, ite_true, mul_zero]
    rcases htwo c with t | t <;> simp [t]
  · simp only [Sum.isLeft_inl, ite_true] at hf
    rw [hf, count_map_ren (Ne.symm h12)]
    simp only [ren, ite_true, reduceCtorEq, ite_false, mul_zero, add_zero, Sum.inr.injEq]
    by_cases hc : c = c2
    · simp [hc]
    · simp only [hc, ite_false]; rcases htwo c with t | t <;> simp [t]
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at hf
    rw [hf, count_map_ren h12]
    simp only [ren, ite_true, reduceCtorEq, ite_false, mul_zero, add_zero, Sum.inr.injEq]
    by_cases hc : c = c1
    · simp [hc]
    · simp only [hc, ite_false]; rcases htwo c with t | t <;> simp [t]
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at hf
    rw [hf, count_map_ren h12]
    have hc12 : c1 ≠ c2 := fun h => h12 (by rw [h])
    simp only [ren, ite_true, Sum.inr.injEq]
    by_cases hc : c = c2
    · subst hc
      simp only [Ne.symm hc12, ite_false, ite_true, two c1 h1, two c h2]
      first | trivial | (right; rfl)
    · by_cases hc' : c = c1
      · subst hc'; have : c2 ≠ c := fun h => hc h.symm
        simp [this, hc]
      · simp only [hc, hc', ite_false, add_zero, mul_zero]
        rcases htwo c with t | t <;> simp [t, Ne.symm hc]

/-- Merging two keys that occur changes the number of strands of bends by two unless both are ports (or they agree
and are a port). -/
lemma merge_countP (E : List OKey) (htwo : ∀ c, E.count (.inr c) = 0 ∨ E.count (.inr c) = 2) {a1 a2 : OKey}
    (h1 : a1 ∈ E) (h2 : a2 ∈ E) :
    (E.map (mergeRen a1 a2)).countP (fun x => x.isRight) +
      2 * (if a1 ≠ a2 ∧ a1.isLeft ≠ a2.isLeft then 1 else 0) = E.countP (fun x => x.isRight) := by
  have two : ∀ c', Sum.inr c' ∈ E → E.count (.inr c') = 2 := fun c' h => by
    rcases htwo c' with t | t
    · exact absurd (List.count_pos_iff.2 h) (by omega)
    · exact t
  by_cases h12 : a1 = a2
  · subst h12; simp [mergeRen]
  have hf := mergeRen_eq h12
  have hP := countP_map_ren (x := if a1.isLeft then a2 else a1) (y := if a1.isLeft then a1 else a2) E
  rw [← hf] at hP
  rcases a1 with d1 | c1 <;> rcases a2 with d2 | c2
  · simp only [Sum.isLeft_inl, ite_true, Sum.isRight_inl, Bool.false_eq_true, false_and, ite_false, add_zero,
      and_false] at hP ⊢
    simpa using hP
  · have := two c2 h2
    simp only [Sum.isLeft_inl, ite_true, Sum.isRight_inr, Sum.isLeft_inr, Sum.isRight_inl, and_self, ite_false,
      Bool.false_eq_true, and_false, add_zero] at hP ⊢
    simp only [ne_eq, h12, not_false_eq_true, Bool.true_eq_false, true_and, ite_true]; omega
  · have := two c1 h1
    simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false, Sum.isRight_inr, Sum.isLeft_inl, and_self, ite_true,
      Sum.isRight_inl, and_false, add_zero] at hP ⊢
    simp only [ne_eq, h12, not_false_eq_true, Bool.false_eq_true, true_and, ite_true]; omega
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false, Sum.isRight_inr, and_false, add_zero,
      false_and] at hP ⊢
    simpa using hP

/-- **The keys of the open strands after a cap** on the strands `p`, `p + 1`. -/
lemma cap_counts (E : List OKey) {p : ℕ} (hp : p + 1 < E.length)
    (htwo : ∀ c, E.count (.inr c) = 0 ∨ E.count (.inr c) = 2) :
    (∀ c, ((E.map (mergeRen E[p] E[p + 1])).take p ++ (E.map (mergeRen E[p] E[p + 1])).drop (p + 2)).count
        (.inr c) = 0 ∨
      ((E.map (mergeRen E[p] E[p + 1])).take p ++ (E.map (mergeRen E[p] E[p + 1])).drop (p + 2)).count (.inr c) = 2) ∧
    ((E.map (mergeRen E[p] E[p + 1])).take p ++ (E.map (mergeRen E[p] E[p + 1])).drop (p + 2)).countP
        (fun x => x.isRight) + 2 * (if (mergeRen E[p] E[p + 1] E[p]).isRight then 1 else 0) +
        2 * (if E[p] ≠ E[p + 1] ∧ E[p].isLeft ≠ E[p + 1].isLeft then 1 else 0) = E.countP (fun x => x.isRight) := by
  have hM : p + 1 < (E.map (mergeRen E[p] E[p + 1])).length := by simpa using hp
  have hM1 : (E.map (mergeRen E[p] E[p + 1]))[p] = mergeRen E[p] E[p + 1] E[p] := by simp
  have hM2 : (E.map (mergeRen E[p] E[p + 1]))[p + 1] = mergeRen E[p] E[p + 1] E[p] := by
    simp only [List.getElem_map]; exact mergeRen_right _ _
  have h1 : E[p] ∈ E := List.getElem_mem _
  have h2 : E[p + 1] ∈ E := List.getElem_mem _
  refine ⟨fun c => ?_, ?_⟩
  · have hs := congrArg (List.count (Sum.inr c)) (split2 _ hM)
    rw [hM1, hM2] at hs
    simp only [List.count_append, List.count_cons, beq_iff_eq] at hs
    simp only [List.count_append]
    rcases merge_count E htwo h1 h2 c with t | t <;> split_ifs at hs t <;> omega
  · have hs := congrArg (List.countP (fun x : OKey => x.isRight)) (split2 _ hM)
    rw [hM1, hM2] at hs
    simp only [List.countP_append, List.countP_cons] at hs
    have := merge_countP E htwo h1 h2
    simp only [List.countP_append]
    split_ifs at hs this ⊢ <;> omega

/-! ### The cap step -/

/-- Marked vertices are watched ports or on no edge of the wiring. -/
lemma OInv.marked {w : List BGen} {N : ℕ} {P : Fin N → Prop} {st : GState} {o : ORun} {k : Fin N → OKey}
    (I : OInv σ w N P st o k) (hPw : ∀ x : Fin N, x.1 < (substW σ w).length → (P x ↔ (tagAt σ w x.1).isSome))
    (y : Fin N) (hy : P y) :
    (Watched σ w y ∧ (k y).isLeft) ∨ ∀ z, ¬ oRel N st.edges P y z ∧ ¬ oRel N st.edges P z y := by
  by_cases hp : ∃ d, y.1 < (substW σ w).length ∧ IsPort σ d ∧ tagAt σ w y.1 = some (portTag σ d)
  · obtain ⟨d, h1, h2, h3⟩ := hp
    exact Or.inl ⟨⟨h1, Or.inr ⟨d, h2, h3⟩⟩, I.port_inl y d h1 h2 h3⟩
  refine Or.inr fun z => ⟨fun ⟨he, hu⟩ => ?_, fun ⟨he, hu⟩ => ?_⟩
  · obtain ⟨wy, -⟩ := I.edge_w _ he y.2 z.2 hu
    rcases wy.2 with h | ⟨d, hd, ht⟩
    · have := (hPw y wy.1).1 hy; simp [h] at this
    · exact hp ⟨d, wy.1, hd, ht⟩
  · obtain ⟨-, wy⟩ := I.edge_w _ he z.2 y.2 hu
    rcases wy.2 with h | ⟨d, hd, ht⟩
    · have := (hPw y wy.1).1 hy; simp [h] at this
    · exact hp ⟨d, wy.1, hd, ht⟩

/-- Port keys in use are held by marked watched vertices. -/
lemma OInv.inl_marked {w : List BGen} {N : ℕ} {P : Fin N → Prop} {st : GState} {o : ORun} {k : Fin N → OKey}
    (I : OInv σ w N P st o k) (hPw : ∀ x : Fin N, x.1 < (substW σ w).length → (P x ↔ (tagAt σ w x.1).isSome))
    (x : Fin N) (hx : Watched σ w x) (d : ℕ × ℕ) (hd : k x = .inl d) :
    ∃ y, P y ∧ Watched σ w y ∧ k y = .inl d := by
  obtain ⟨y, hy, hp, ht, hk⟩ := I.inl_mark x hx d hd
  exact ⟨y, (hPw y hy).2 (by simp [ht]), ⟨hy, Or.inr ⟨d, hp, ht⟩⟩, hk⟩

/-- **A bend cap**: its vertex joins the classes of its two strands. -/
lemma OInv.cap {w : List BGen} {N : ℕ} {P : Fin N → Prop} {st : GState} {o : ORun} {k : Fin N → OKey}
    (I : OInv σ w N P st o k) {p : ℕ} (hp : p + 1 < st.len) (hN : (substW σ w).length + 1 ≤ N)
    (hP : ∀ x : Fin N, x.1 < (substW σ w).length + 1 → (P x ↔ (tagAt σ (.cap p :: w) x.1).isSome)) :
    ∃ k', OInv σ (.cap p :: w) N P
      ⟨st.len - 2, fun s => st.src (liftPos p s),
        (st.src (p + 1), (substW σ w).length) :: ((substW σ w).length, st.src p) :: st.edges⟩ (o.cap p) k' := by
  set L := (substW σ w).length with hL
  have hlen : (substW σ (.cap p :: w)).length = L + 1 := by simp [substW, piece, hL]
  have htL : tagAt σ (.cap p :: w) L = none := by rw [tagAt_cons_ge σ _ w le_rfl, Nat.sub_self]; rfl
  have hPw : ∀ x : Fin N, x.1 < L → (P x ↔ (tagAt σ w x.1).isSome) := fun x hx => by
    rw [hP x (by omega), tagAt_cons_lt σ _ w hx]
  set x0 : Fin N := ⟨L, by omega⟩
  have hx0 : ¬ P x0 := by rw [hP x0 (by simp [x0]), htL]; simp
  have hA := I.src_lt (p + 1) hp
  have hB := I.src_lt p (by omega)
  set A : Fin N := ⟨st.src (p + 1), by omega⟩
  set B : Fin N := ⟨st.src p, by omega⟩
  have wA : Watched σ w A := ⟨hA, Or.inl (I.src_un _ hp)⟩
  have wB : Watched σ w B := ⟨hB, Or.inl (I.src_un _ (by omega))⟩
  have hel : p + 1 < o.ends.length := I.len ▸ hp
  set a1 := o.ends.getD p (.inr 0) with ha1
  set a2 := o.ends.getD (p + 1) (.inr 0) with ha2
  have kA : k A = a2 := I.ends (p + 1) hp _
  have kB : k B = a1 := I.ends p (by omega) _
  have hne : ∀ x : Fin N, x.1 < L → x ≠ x0 := fun x hx h => by rw [h] at hx; simp [x0] at hx
  have hw : ∀ x : Fin N, Watched σ (.cap p :: w) x → Watched σ w x ∨ x = x0 := by
    intro x hx
    by_cases h : x.1 < L
    · exact Or.inl ((watched_cons_lt _ h).1 hx)
    · exact Or.inr (Fin.ext (by have := hx.1; rw [hlen] at this; simp [x0]; omega))
  set O := oRel N st.edges P
  -- the new wiring: two edges at the new unmarked vertex
  have hO : oRel N ((st.src (p + 1), L) :: (L, st.src p) :: st.edges) P =
      addEdge (addEdge O A x0) x0 B := by
    funext u v
    simp only [oRel, List.mem_cons, addEdge, O, Prod.mk.injEq, Fin.ext_iff, A, B, x0]
    apply propext
    constructor
    · rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩ | h), h3⟩
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl (Or.inl ⟨h, h3⟩)
    · rintro ((⟨h, h3⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨Or.inr (Or.inr h), h3⟩
      · refine ⟨Or.inl ⟨h1, h2⟩, Or.inr ?_⟩
        rwa [show v = x0 from Fin.ext h2]
      · refine ⟨Or.inr (Or.inl ⟨h1, h2⟩), Or.inl ?_⟩
        rwa [show u = x0 from Fin.ext h1]
  have hnoL : ∀ e ∈ st.edges, e.1 ≠ L ∧ e.2 ≠ L := fun e he => by have := I.edge_lt e he; omega
  have hiso : ∀ y, Relation.EqvGen O x0 y → y = x0 := fun y hy =>
    Fin.ext ((oRel_isolated (v := L) hnoL hy).1 rfl)
  -- keys
  have rep1 := I.rep.insert hiso (c := .inr w.length) (fun u hu _ h => by have := I.inr_lt u hu _ h; omega)
  have rep2 := rep1.addEdge (a := A) (b := x0) (Or.inl wA) (Or.inr rfl)
  set k2 := Function.update k x0 a2
  have hk2 : ∀ u, (Watched σ w u ∨ u = x0) →
      (ren (Function.update k x0 (.inr w.length) x0) (Function.update k x0 (.inr w.length) A) ∘
        Function.update k x0 (.inr w.length)) u = k2 u := by
    intro u hu
    simp only [Function.comp, Function.update_self, Function.update_of_ne (hne A hA), kA, k2, ren]
    by_cases hux : u = x0
    · subst hux; simp
    · rw [Function.update_of_ne hux, Function.update_of_ne hux, ite_neg']
      intro h; have := I.inr_lt u (hu.resolve_right hux) _ h; omega
  have rep2' : KeyRep (addEdge O A x0) (fun u => Watched σ w u ∨ u = x0) k2 :=
    rep2.mono (fun _ h => h) fun u hu => (hk2 u hu).symm
  have k2x0 : k2 x0 = a2 := by simp [k2]
  have k2B : k2 B = a1 := by simp only [k2]; rw [Function.update_of_ne (hne B hB), kB]
  set f := mergeRen a1 a2
  have rep3 : KeyRep (addEdge (addEdge O A x0) x0 B) (fun u => Watched σ w u ∨ u = x0) (f ∘ k2) := by
    by_cases h12 : a1 = a2
    · have hf : f = id := by simp [f, mergeRen, h12]
      rw [hf]
      refine rep2'.congr fun u v => (eqvGen_addEdge_iff_of_eqvGen ?_).symm
      exact (rep2' x0 B (Or.inr rfl) (Or.inl wB)).2 (by rw [k2x0, k2B, h12])
    · by_cases hl : a1.isLeft
      · have := rep2'.addEdge' (a := x0) (b := B) (Or.inr rfl) (Or.inl wB)
        rwa [k2x0, k2B, show ren a2 a1 = f by simp only [f]; rw [mergeRen_eq h12]; simp [hl]] at this
      · have := rep2'.addEdge (a := x0) (b := B) (Or.inr rfl) (Or.inl wB)
        rwa [k2x0, k2B, show ren a1 a2 = f by simp only [f]; rw [mergeRen_eq h12]; simp [hl]] at this
  -- every new key is the merge of an old key
  have hold : ∀ x, Watched σ w x ∨ x = x0 → ∃ z, Watched σ w z ∧ k2 x = k z := by
    rintro x (hx | rfl)
    · exact ⟨x, hx, by simp only [k2]; rw [Function.update_of_ne (hne x hx.1)]⟩
    · exact ⟨A, wA, by rw [k2x0, kA]⟩
  -- the kept key is the key of one of the two strands
  have hkept : ∀ z, f z ≠ z → (z = a1 ∨ z = a2) ∧ f z = f a1 := fun z hz =>
    ((mergeRen_cases a1 a2 z).resolve_left hz)
  have hfa : f a1 = a1 ∨ f a1 = a2 := by
    by_cases h : a1 = a2
    · left; simp [f, mergeRen, h]
    · simp only [f]; rw [mergeRen_eq h]
      by_cases hl : a1.isLeft
      · left; simp [hl, ren, h]
      · right; simp [hl, ren]
  have hff : f (f a1) = f a1 := by
    rcases hfa with h | h
    · rw [h, h]
    · rw [h]; exact (mergeRen_right a1 a2).trans h
  have hea1 : o.ends[p] = a1 := by rw [ha1, List.getD_eq_getElem]
  have hea2 : o.ends[p + 1] = a2 := by rw [ha2, List.getD_eq_getElem]
  have hlenM : p + 1 < (o.ends.map f).length := by simpa using hel
  have hM1 : (o.ends.map f)[p]'(Nat.lt_of_succ_lt hlenM) = f a1 := by rw [List.getElem_map, hea1]
  have hM2 : (o.ends.map f)[p + 1]'hlenM = f a1 := by rw [List.getElem_map, hea2]; exact mergeRen_right a1 a2
  set E' := (o.ends.map f).take p ++ (o.ends.map f).drop (p + 2) with hE'
  have hsplit : ∀ z, (o.ends.map f).count z = E'.count z + 2 * (if f a1 = z then 1 else 0) := by
    intro z
    conv_lhs => rw [split2 _ hlenM, hM1, hM2]
    simp only [hE', List.count_append, List.count_cons, beq_iff_eq]; omega
  have hsplitP : (o.ends.map f).countP (fun x => x.isRight) =
      E'.countP (fun x => x.isRight) + 2 * (if (f a1).isRight then 1 else 0) := by
    conv_lhs => rw [split2 _ hlenM, hM1, hM2]
    simp only [hE', List.countP_append, List.countP_cons]; split_ifs <;> omega
  have hmem1 : a1 ∈ o.ends := by rw [ha1, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hmem2 : a2 ∈ o.ends := by rw [ha2, List.getD_eq_getElem _ _ hel]; exact List.getElem_mem _
  have hc2 : ∀ z ∈ o.ends, z.isRight → o.ends.count z = 2 := by
    intro z hz hr
    obtain ⟨c, rfl⟩ : ∃ c, z = .inr c := by cases z <;> simp_all
    rcases I.two c with h | h
    · exact absurd (List.count_pos_iff.2 hz) (by omega)
    · exact h
  have hwB' : Watched σ w B := wB
  -- marked classes after the first edge
  have hmk2 : ∀ y, P y → ((Watched σ w y ∨ y = x0) ∧ (k2 y).isLeft) ∨
      ∀ z, Relation.EqvGen (addEdge O A x0) y z → z = y := by
    intro y hy
    have hyx : y ≠ x0 := fun h => hx0 (h ▸ hy)
    have hyA : y ≠ A := fun h => by
      have := (hPw A hA).1 (h ▸ hy); rw [I.src_un _ hp] at this; simp at this
    rcases I.marked hPw y hy with ⟨hw', hl⟩ | hno
    · left; refine ⟨Or.inl hw', ?_⟩; simp only [k2]; rwa [Function.update_of_ne hyx]
    · right; refine fun z => eqvGen_eq_of_noEdge (fun z => ⟨?_, ?_⟩)
      · rintro (h | ⟨h1, -⟩); exacts [(hno z).1 h, hyA h1]
      · rintro (h | ⟨-, h2⟩); exacts [(hno z).2 h, hyx h2]
  have hinl2 : ∀ x, (Watched σ w x ∨ x = x0) → ∀ d, k2 x = .inl d →
      ∃ y, P y ∧ (Watched σ w y ∨ y = x0) ∧ k2 y = .inl d := by
    intro x hx d hd
    obtain ⟨z, hz, hkz⟩ := hold x hx
    obtain ⟨y, hy, hwy, hky⟩ := I.inl_marked hPw z hz d (hkz ▸ hd)
    exact ⟨y, hy, Or.inl hwy, by simp only [k2]; rw [Function.update_of_ne (hne y hwy.1)]; exact hky⟩
  have hm2 := fun x hx hxP => hasMark_iff_key rep2' hmk2 hinl2 (x := x) hx hxP
  have hAP : ¬ P A := by rw [hPw A hA, I.src_un _ hp]; simp
  have hBP : ¬ P B := by rw [hPw B hB, I.src_un _ (by omega)]; simp
  have hU1 : unmarked (addEdge O A x0) P + 1 = unmarked O P := by
    refine (unmarked_addEdge (fun h => hne A hA (hiso A (Relation.EqvGen.symm _ _ h)))).1 ?_
    rintro ⟨-, y, hy, hyx⟩
    exact hx0 (hiso y (Relation.EqvGen.symm _ _ hyx) ▸ hy)
  refine ⟨f ∘ k2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show E'.length = st.len - 2
    simp only [hE', List.length_append, List.length_take, List.length_drop, List.length_map, I.len]; omega
  · intro s hs
    simp only at hs ⊢
    have := I.src_lt (liftPos p s) (by unfold liftPos; split_ifs <;> omega); rw [hlen]; omega
  · intro s hs
    simp only at hs ⊢
    have hl : liftPos p s < st.len := by unfold liftPos; split_ifs <;> omega
    rw [tagAt_cons_lt σ _ w (I.src_lt _ hl)]; exact I.src_un _ hl
  · intro e he
    simp only [List.mem_cons] at he
    rw [hlen]
    rcases he with rfl | rfl | he
    · exact ⟨by simp; omega, by simp⟩
    · exact ⟨by simp, by simp; omega⟩
    · have := I.edge_lt e he; omega
  · have wA' : Watched σ (.cap p :: w) A := (watched_cons_lt _ hA).2 wA
    have wB'' : Watched σ (.cap p :: w) B := (watched_cons_lt _ hB).2 wB
    have w0 : Watched σ (.cap p :: w) x0 := ⟨by rw [hlen]; simp [x0], Or.inl htL⟩
    intro e he h1 h2 hu
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact ⟨wA', w0⟩
    · exact ⟨w0, wB''⟩
    · obtain ⟨w1, w2⟩ := I.edge_w e he h1 h2 hu
      exact ⟨(watched_cons_lt _ w1.1).2 w1, (watched_cons_lt _ w2.1).2 w2⟩
  · rw [hO]; exact rep3.mono (fun u hu => hw u hu) (fun _ _ => rfl)
  · intro s hs h
    simp only at hs h ⊢
    have hl : liftPos p s < st.len := by unfold liftPos; split_ifs <;> omega
    have hl' : liftPos p s < o.ends.length := I.len ▸ hl
    show f (k2 _) = E'.getD s _
    rw [hE', getD_erase2 _ hlenM, List.getD_eq_getElem _ _ (by simpa using hl'), List.getElem_map]
    simp only [k2]
    rw [Function.update_of_ne (hne _ (I.src_lt _ hl)), I.ends _ hl, List.getD_eq_getElem _ _ hl']
  · intro x d hx hd ht
    have hxL : x.1 < L := by
      by_contra h; rw [hlen] at hx; rw [show x.1 = L by omega, htL] at ht; cases ht
    rw [tagAt_cons_lt σ _ w hxL] at ht
    show (o.marks.map fun m => (m.1, f m.2)).lookup d = some (f (k2 x))
    rw [lookup_map_snd, I.marks x d hxL hd ht]
    simp only [k2, Option.map_some]; rw [Function.update_of_ne (hne x hxL)]
  · intro x hx d hk
    obtain ⟨z, hz, hkz⟩ := hold x (hw x hx)
    simp only [Function.comp, hkz] at hk
    have hgood : ∃ z', Watched σ w z' ∧ k z' = .inl d ∧ f (.inl d) = .inl d := by
      by_cases hfz : f (k z) = k z
      · have hkz' : k z = .inl d := hfz ▸ hk
        exact ⟨z, hz, hkz', by rw [← hkz']; exact hfz⟩
      · obtain ⟨-, h⟩ := hkept _ hfz
        rw [h] at hk
        rcases hfa with h1 | h1
        · exact ⟨B, wB, by rw [kB, ← h1, hk], by rw [← hk, hff]⟩
        · exact ⟨A, wA, by rw [kA, ← h1, hk], by rw [← hk, hff]⟩
    obtain ⟨z', hz', hkz', hfd⟩ := hgood
    obtain ⟨y, hy, hpd, ht, hky⟩ := I.inl_mark z' hz' d hkz'
    refine ⟨y, by rw [hlen]; omega, hpd, by rw [tagAt_cons_lt σ _ w hy]; exact ht, ?_⟩
    simp only [Function.comp, k2]; rw [Function.update_of_ne (hne y hy), hky, hfd]
  · intro x d hx hd ht
    have hxL : x.1 < L := by
      by_contra h; rw [hlen] at hx; rw [show x.1 = L by omega, htL] at ht; cases ht
    rw [tagAt_cons_lt σ _ w hxL] at ht
    simp only [Function.comp, k2]; rw [Function.update_of_ne (hne x hxL)]
    exact mergeRen_isLeft (I.port_inl x d hxL hd ht)
  · intro x hx c hk
    obtain ⟨z, hz, hkz⟩ := hold x (hw x hx)
    simp only [Function.comp, hkz] at hk
    simp only [List.length_cons]
    by_cases hfz : f (k z) = k z
    · have := I.inr_lt z hz c (hfz ▸ hk); omega
    · obtain ⟨-, h⟩ := hkept _ hfz
      rw [h] at hk
      rcases hfa with h1 | h1
      · have := I.inr_lt B wB c (by rw [kB, ← h1, hk]); omega
      · have := I.inr_lt A wA c (by rw [kA, ← h1, hk]); omega
  · intro x hx d hk
    obtain ⟨z, hz, hkz⟩ := hold x (hw x hx)
    simp only [Function.comp, hkz] at hk
    show d.1 ∈ boxesW w
    by_cases hfz : f (k z) = k z
    · exact I.inl_box z hz d (hfz ▸ hk)
    · obtain ⟨-, h⟩ := hkept _ hfz
      rw [h] at hk
      rcases hfa with h1 | h1
      · exact I.inl_box B wB d (by rw [kB, ← h1, hk])
      · exact I.inl_box A wA d (by rw [kA, ← h1, hk])
  · intro c
    have := (cap_counts o.ends hel I.two).1 c
    rw [hea1, hea2] at this
    exact this
  · have hc := (cap_counts o.ends hel I.two).2
    rw [hea1, hea2, show mergeRen a1 a2 = f from rfl, ← hE'] at hc
    have hcnt : 2 * unmarked O P = 2 * o.loops + o.ends.countP (fun x => x.isRight) + 2 * upc N P L := I.count
    have hu : upc N P L = upc N P (L + 1) + 1 := upc_succ_un P (L := L) (by omega) hx0
    have hd : upc N P (substW σ (.cap p :: w)).length = upc N P (L + 1) := by rw [hlen]
    show 2 * unmarked (oRel N _ P) P = 2 * (o.loops + if a1 = a2 ∧ a1.isRight then 1 else 0) +
      E'.countP (fun x => x.isRight) + 2 * upc N P (substW σ (.cap p :: w)).length
    rw [hO]; try rw [hd]
    by_cases h12 : a1 = a2
    · have hU2 := unmarked_addEdge_of_eqvGen (P := P)
        ((rep2' x0 B (Or.inr rfl) (Or.inl wB)).2 (by rw [k2x0, k2B, h12]))
      have hfa1 : f a1 = a1 := by simp [f, mergeRen, h12]
      rw [hfa1] at hc
      simp only [h12, ne_eq, not_true_eq_false, false_and, ite_false, mul_zero, add_zero, true_and] at hc ⊢
      by_cases hr : a2.isRight
      · simp only [hr, ite_true] at hc ⊢; omega
      · simp only [hr, ite_false, Bool.false_eq_true] at hc ⊢; omega
    · have hnc : ¬ Relation.EqvGen (addEdge O A x0) x0 B := fun h =>
        h12 (by rw [← k2x0, ← k2B]; exact ((rep2' x0 B (Or.inr rfl) (Or.inl wB)).1 h).symm)
      have hU := unmarked_addEdge (P := P) hnc
      have hmx := hm2 x0 (Or.inr rfl) hx0
      have hmB := hm2 B (Or.inl wB) hBP
      rw [k2x0] at hmx
      rw [k2B] at hmB
      have hfa1 : f a1 = if a1.isLeft then a1 else a2 := by
        simp only [f]; rw [mergeRen_eq h12]; simp only [ren]; split_ifs <;> simp_all
      rw [hfa1] at hc
      simp only [h12, false_and, ite_false, add_zero] at hc ⊢
      simp only [ne_eq, h12, not_false_eq_true, true_and] at hc
      have e1 : ∀ z : OKey, z.isRight = !z.isLeft := fun z => by cases z <;> rfl
      have hY : (if a1.isLeft then a1 else a2).isRight = (!a1.isLeft && !a2.isLeft) := by
        rw [e1]; cases h1 : a1.isLeft <;> simp [h1]
      rw [hY] at hc
      cases hl1 : a1.isLeft <;> cases hl2 : a2.isLeft <;> simp only [hl1, hl2] at hc hmx hmB <;>
        simp only [Bool.not_true, Bool.not_false, Bool.and_self, Bool.and_false, Bool.false_and, ite_true,
          ite_false, Bool.false_eq_true, ne_eq, not_true_eq_false, not_false_eq_true, Bool.true_eq_false,
          iff_true, iff_false, mul_zero, mul_one, add_zero] at hc hmx hmB
      · have := hU.1 (fun h => hmB h.2); omega
      · have := hU.1 (fun h => hmB h.2); omega
      · have := hU.1 (fun h => hmx h.1); omega
      · have := hU.2 hmx hmB; omega

end Lightlike.TemperleyLieb
