import Mathlib
import Lightlike.TemperleyLieb.OuterRun

/-!
# The box step of the wiring run

A box joins each input port to the class of its strand, and starts a new class at each output port, without
merging any two old classes: inside the box every edge joins two marked vertices, and the box meets the outside
only through the unmarked caps of its input zigzags. Projecting each new vertex to the old vertex it is attached
to (`eqvGen_iff_proj`) reads the new connectivity on the old one; the components without a marked vertex are
counted by adding the new edges one pair at a time (`unmarked_addPairs`).

Beyond QU2: the box step of the wiring run, `OInv.box`, the last step of the induction `oRun_inv`.
-/

namespace Lightlike.TemperleyLieb

open Relation

/-- Runs keep a property of vertices: when the makers of the open strands and the run's generators have it, so do
the makers after the run and the ends of the new edges. -/
theorem gRunFrom_pred (Q : ℕ → Prop) {j : ℕ} : ∀ (A : List SGen) (st st' : GState),
    (∀ i < A.length, Q (j + i)) → (∀ u, u < st.len → Q (st.src u)) → gRunFrom j A st = some st' →
      (∀ u, u < st'.len → Q (st'.src u)) ∧ ∃ E, st'.edges = E ++ st.edges ∧ ∀ e ∈ E, Q e.1 ∧ Q e.2
  | [], st, st', _, h, hr => by
    simp only [gRunFrom, Option.some.injEq] at hr
    subst hr
    exact ⟨h, [], by simp, by simp⟩
  | g :: A, st, st', hA, h, hr => by
    simp only [gRunFrom, Option.bind_eq_some_iff] at hr
    obtain ⟨st1, h1, h2⟩ := hr
    obtain ⟨hs1, E1, hE1, hE1n⟩ := gRunFrom_pred Q A st st1 (fun i hi => hA i (by simp; omega)) h h1
    have hj : Q (j + A.length) := hA A.length (by simp)
    cases g with
    | cup i =>
      simp only [gStep] at h2
      split_ifs at h2 with hi
      simp only [Option.some.injEq] at h2
      subst h2
      refine ⟨fun u hu => ?_, E1, hE1, hE1n⟩
      simp only at hu ⊢
      split_ifs <;> first | exact hs1 _ (by omega) | exact hj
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
      · exact ⟨hs1 _ hp, hj⟩
      · exact ⟨hj, hs1 _ (by omega)⟩
      · exact hE1n e he

/-- The two edges of each zigzag of a block. -/
lemma marksEdges_mem (st : GState) (s j : ℕ) : ∀ {k t : ℕ}, t < k →
    (j + 2 * t, j + 2 * t + 1) ∈ marksEdges st s j k ∧ (j + 2 * t + 1, st.src (s + t)) ∈ marksEdges st s j k
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, t, h => by
    simp only [marksEdges, List.mem_cons]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact ⟨Or.inr (Or.inr (marksEdges_mem st s j h).1), Or.inr (Or.inr (marksEdges_mem st s j h).2)⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩

/-- A block of zigzags that runs lies on open strands. -/
lemma marksW_fits {j s : ℕ} : ∀ {k : ℕ} {st st' : GState}, gRunFrom j (marksW s k) st = some st' →
    s + k ≤ st.len ∨ k = 0
  | 0, _, _, _ => Or.inr rfl
  | k + 1, st, st', h => by
    rw [marksW, gRunFrom_append, Option.bind_eq_some_iff] at h
    obtain ⟨st1, h1, h2⟩ := h
    have hl : st1.len = st.len := by
      rcases marksW_fits h1 with hk | rfl
      · rw [gRunFrom_marksW j st s k hk, Option.some.injEq] at h1; rw [← h1]
      · simp only [marksW, gRunFrom, Option.some.injEq] at h1; rw [h1]
    simp only [zigzag, gRunFrom, Option.bind_eq_some_iff, gStep] at h2
    obtain ⟨_, ⟨_, h3, h4⟩, -⟩ := h2
    simp only [Option.some.injEq] at h3
    subst h3
    split_ifs at h4 with h5
    left; omega

/-- **The local run of a marked box**: the output strands are made by the cups of the output zigzags; the input
zigzags and the output zigzags' cup-cap edges are edges; every edge is one of these or joins two marked
generators. -/
theorem boxW_struct (σ : BoxSpec) (b : ℕ) (ls : GState)
    (h : gRunFrom (σ.nIn b) (boxW σ b) (windowState (σ.nIn b)) = some ls) (hm : ls.len = σ.nOut b) :
    (∀ u < ls.len, ls.src u = 3 * σ.nIn b + (σ.word b).length + 2 * u) ∧
    (∀ t < σ.nIn b, (σ.nIn b + 2 * t, σ.nIn b + 2 * t + 1) ∈ ls.edges ∧ (σ.nIn b + 2 * t + 1, t) ∈ ls.edges) ∧
    (∀ u < ls.len, (3 * σ.nIn b + (σ.word b).length + 2 * u, 3 * σ.nIn b + (σ.word b).length + 2 * u + 1) ∈
      ls.edges) ∧
    ∀ e ∈ ls.edges, (∃ t < σ.nIn b, e = (σ.nIn b + 2 * t, σ.nIn b + 2 * t + 1) ∨ e = (σ.nIn b + 2 * t + 1, t)) ∨
      (∃ u < ls.len, e = (3 * σ.nIn b + (σ.word b).length + 2 * u,
        3 * σ.nIn b + (σ.word b).length + 2 * u + 1)) ∨
      (σ.nIn b ≤ e.1 ∧ σ.nIn b ≤ e.2 ∧ markedLoc σ b (e.1 - σ.nIn b) ∧ markedLoc σ b (e.2 - σ.nIn b)) := by
  set n := σ.nIn b with hn
  set W := (σ.word b).length with hW
  unfold boxW at h
  rw [gRunFrom_append, ← hn, gRunFrom_boxW_inputs, Option.bind_some, marksW_length, gRunFrom_append,
    Option.bind_eq_some_iff] at h
  obtain ⟨ls2, h2, h3⟩ := h
  set Q : ℕ → Prop := fun z => n ≤ z ∧ z < 3 * n + W ∧ (z < 3 * n → (z - n) % 2 = 0) with hQ
  have hQm : ∀ z, Q z → markedLoc σ b (z - n) := fun z hz => by
    simp only [hQ] at hz; unfold markedLoc; omega
  obtain ⟨hs2, E, hE, hEQ⟩ := gRunFrom_pred Q (σ.word b) _ ls2 (fun i hi => by simp only [hQ]; omega)
    (fun u hu => by simp only at hu ⊢; rw [ite_pos' hu]; simp only [hQ]; omega) h2
  have hfit : σ.nOut b ≤ ls2.len := by rcases marksW_fits h3 with h | h <;> omega
  rw [gRunFrom_marksW _ ls2 0 _ (by omega), Option.some.injEq] at h3
  subst h3
  simp only at hm hE ⊢
  have hj : n + 2 * n + W = 3 * n + W := by omega
  rw [hj]
  refine ⟨fun u hu => by rw [ite_pos' ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero], fun t ht => ?_, fun u hu => ?_,
    fun e he => ?_⟩
  · have := marksEdges_mem (windowState n) 0 n ht
    simp only [windowState, zero_add] at this
    exact ⟨List.mem_append_right _ (hE ▸ List.mem_append_right _ this.1),
      List.mem_append_right _ (hE ▸ List.mem_append_right _ this.2)⟩
  · exact List.mem_append_left _ (marksEdges_mem ls2 0 _ (by omega)).1
  · rw [List.mem_append, hE, List.mem_append] at he
    rcases he with he | he | he
    · obtain ⟨u, hu, rfl | rfl⟩ := mem_marksEdges he
      · exact Or.inr (Or.inl ⟨u, by omega, rfl⟩)
      · have hq := hs2 u (by omega)
        rw [zero_add]
        refine Or.inr (Or.inr ⟨by simp only; omega, hq.1, ?_, hQm _ hq⟩)
        unfold markedLoc; simp only; omega
    · obtain ⟨h1, h2⟩ := hEQ e he
      exact Or.inr (Or.inr ⟨h1.1, h2.1, hQm _ h1, hQm _ h2⟩)
    · obtain ⟨t, ht, rfl | rfl⟩ := mem_marksEdges he
      · exact Or.inl ⟨t, ht, Or.inl rfl⟩
      · exact Or.inl ⟨t, ht, Or.inr (by simp [windowState])⟩

/-! ### Connectivity through a projection, and counting by pairs -/

/-- **Connectivity read through a projection**: when every edge of the new graph joins vertices whose projections
are connected in the old one, and every vertex is connected to its projection, connectivity in the new graph is
connectivity of the projections in the old one. -/
lemma eqvGen_iff_proj {α : Type*} {r r' : α → α → Prop} (π : α → α) (hle : ∀ u v, r u v → r' u v)
    (h1 : ∀ u v, r' u v → EqvGen r (π u) (π v)) (h2 : ∀ u, EqvGen r' u (π u)) (u v : α) :
    EqvGen r' u v ↔ EqvGen r (π u) (π v) := by
  constructor
  · intro h
    induction h with
    | rel x y hxy => exact h1 x y hxy
    | refl => exact EqvGen.refl _
    | symm _ _ _ ih => exact EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
  · intro h
    exact EqvGen.trans _ _ _ (h2 u) (EqvGen.trans _ _ _ (EqvGen.mono hle _ _ h) (EqvGen.symm _ _ (h2 v)))

/-- The same connectivity gives the same number of components without a marked vertex. -/
lemma unmarked_congr {α : Type*} {r s : α → α → Prop} (P : α → Prop) (H : ∀ u v, EqvGen r u v ↔ EqvGen s u v) :
    unmarked r P = unmarked s P := by
  unfold unmarked
  refine Nat.card_congr (Equiv.subtypeEquiv (quotEquivOfEqvGen H) fun c => ?_)
  induction c using Quot.inductionOn with | h z => ?_
  refine forall_congr' fun x => imp_congr_right fun _ => not_congr ?_
  exact ⟨fun h => congrArg (quotEquivOfEqvGen H) h, fun h => (quotEquivOfEqvGen H).injective h⟩

/-- The graph `r` with the edges `(f i, g i)` for `i < T`. -/
def addPairs {N : ℕ} (r : Fin N → Fin N → Prop) (f g : ℕ → ℕ) (T : ℕ) (u v : Fin N) : Prop :=
  r u v ∨ ∃ i < T, u.1 = f i ∧ v.1 = g i

/-- One more pair is one more edge. -/
lemma addPairs_succ {N : ℕ} (r : Fin N → Fin N → Prop) (f g : ℕ → ℕ) (T : ℕ) (hf : f T < N) (hg : g T < N) :
    addPairs r f g (T + 1) = addEdge (addPairs r f g T) ⟨f T, hf⟩ ⟨g T, hg⟩ := by
  funext u v; apply propext
  simp only [addPairs, addEdge, Fin.ext_iff]
  constructor
  · rintro (h | ⟨i, hi, h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact Or.inl (Or.inr ⟨i, hi, h1, h2⟩)
      · exact Or.inr ⟨h1, h2⟩
  · rintro ((h | ⟨i, hi, h1, h2⟩) | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, by omega, h1, h2⟩
    · exact Or.inr ⟨T, by omega, h1, h2⟩

/-- **Counting by pairs**: adding the edges `(f i, g i)` one at a time, each joining two components, the components
without a marked vertex drop by one exactly when not both have one (`c i`). -/
lemma unmarked_addPairs {N : ℕ} (r : Fin N → Fin N → Prop) (P : Fin N → Prop) (f g : ℕ → ℕ) (c : ℕ → Prop)
    [DecidablePred c] {n : ℕ} (hN : ∀ T < n, f T < N ∧ g T < N)
    (hne : ∀ T (h : T < n), ¬ EqvGen (addPairs r f g T) ⟨f T, (hN T h).1⟩ ⟨g T, (hN T h).2⟩)
    (hm : ∀ T (h : T < n), (HasMark (addPairs r f g T) P ⟨f T, (hN T h).1⟩ ∧
      HasMark (addPairs r f g T) P ⟨g T, (hN T h).2⟩ ↔ ¬ c T)) :
    ∀ T ≤ n, unmarked (addPairs r f g T) P + (List.range T).countP c = unmarked r P
  | 0, _ => by
    have : addPairs r f g 0 = r := by funext u v; simp [addPairs]
    simp [this]
  | T + 1, hT => by
    have ih := unmarked_addPairs r P f g c hN hne hm T (by omega)
    have hU := unmarked_addEdge (P := P) (hne T (by omega))
    rw [addPairs_succ r f g T (hN T (by omega)).1 (hN T (by omega)).2, List.range_succ, List.countP_append]
    by_cases hc : c T
    · have := hU.1 (fun h => (hm T (by omega)).1 h hc)
      have h1 : [T].countP (fun x => decide (c x)) = 1 := by simp [hc]
      omega
    · have := hU.2 ((hm T (by omega)).2 hc).1 ((hm T (by omega)).2 hc).2
      have h0 : [T].countP (fun x => decide (c x)) = 0 := by simp [hc]
      omega

/-! ### The keys after a box -/

variable {σ : BoxSpec}

/-- A key is renamed by the box only when it is the key of an input's strand, and then to that input's port. -/
lemma boxKey_cases (E : List OKey) (b s : ℕ) : ∀ t z, ORun.boxKey E b s t z = z ∨
    ∃ t' < t, z = E.getD (s + t') (.inr 0) ∧ ORun.boxKey E b s t z = .inl (b, t')
  | 0, z => Or.inl rfl
  | t + 1, z => by
    simp only [ORun.boxKey]
    by_cases h : z = E.getD (s + t) (.inr 0)
    · exact Or.inr ⟨t, by omega, h, by rw [ite_pos' h]⟩
    · rw [ite_neg' h]
      rcases boxKey_cases E b s t z with h1 | ⟨t', ht', h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨t', by omega, h1, h2⟩

/-- A key of no input's strand is kept. -/
lemma boxKey_of_ne (E : List OKey) (b s : ℕ) : ∀ t z, (∀ t' < t, z ≠ E.getD (s + t') (.inr 0)) →
    ORun.boxKey E b s t z = z
  | 0, _, _ => rfl
  | t + 1, z, h => by
    simp only [ORun.boxKey]
    rw [ite_neg' (h t (by omega)), boxKey_of_ne E b s t z fun t' ht' => h t' (by omega)]

/-- The key of an input's strand becomes a port of the box. -/
lemma boxKey_input (E : List OKey) (b s : ℕ) : ∀ t t', t' < t →
    ∃ t'' < t, ORun.boxKey E b s t (E.getD (s + t') (.inr 0)) = .inl (b, t'')
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | t + 1, t', h => by
    simp only [ORun.boxKey]
    by_cases h' : E.getD (s + t') (.inr 0) = E.getD (s + t) (.inr 0)
    · exact ⟨t, by omega, by rw [ite_pos' h']⟩
    · rw [ite_neg' h']
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · obtain ⟨t'', h1, h2⟩ := boxKey_input E b s t t' h
        exact ⟨t'', by omega, h2⟩
      · exact absurd rfl h'

/-- The box keeps port keys ports. -/
lemma boxKey_isLeft (E : List OKey) (b s t : ℕ) {z : OKey} (hz : z.isLeft) : (ORun.boxKey E b s t z).isLeft := by
  rcases boxKey_cases E b s t z with h | ⟨_, _, _, h⟩ <;> rw [h]; exacts [hz, rfl]

/-- A key free of the box `b` goes to a port `(b, t)` only when it is the key of the `t`-th input's strand. -/
lemma boxKey_eq_inl (E : List OKey) (b s t : ℕ) {z : OKey} (hz : ∀ p, z ≠ .inl (b, p)) {t' : ℕ}
    (h : ORun.boxKey E b s t z = .inl (b, t')) : t' < t ∧ z = E.getD (s + t') (.inr 0) := by
  rcases boxKey_cases E b s t z with h1 | ⟨t'', h1, h2, h3⟩
  · exact absurd (h1 ▸ h) (hz t')
  · rw [h3] at h; cases h; exact ⟨h1, h2⟩

/-- On keys free of the box `b`, the box's renaming is injective. -/
lemma boxKey_inj (E : List OKey) (b s t : ℕ) {z z' : OKey} (hz : ∀ p, z ≠ .inl (b, p)) (hz' : ∀ p, z' ≠ .inl (b, p))
    (h : ORun.boxKey E b s t z = ORun.boxKey E b s t z') : z = z' := by
  rcases boxKey_cases E b s t z with h1 | ⟨t1, -, h2, h3⟩
  · rcases boxKey_cases E b s t z' with h1' | ⟨t1', -, -, h3'⟩
    · rw [← h1, ← h1', h]
    · exact absurd (h1 ▸ h.trans h3') (hz t1')
  · rw [h3] at h
    exact h2.trans (boxKey_eq_inl E b s t hz' h.symm).2.symm

/-- Counting the strands of bends after renaming one key to a port. -/
lemma countP_map_upd (G : OKey → OKey) (a d : OKey) (hd : d.isLeft) : ∀ E : List OKey,
    (E.map fun z => if z = a then d else G z).countP (fun x => x.isRight) +
      (if (G a).isRight then E.count a else 0) = (E.map G).countP (fun x => x.isRight)
  | [] => by simp
  | e :: E => by
    have ih := countP_map_upd G a d hd E
    simp only [List.map_cons, List.countP_cons, List.count_cons, beq_iff_eq]
    by_cases h : e = a
    · subst h
      have : d.isRight = false := by cases d <;> simp_all
      simp only [ite_true, this, Bool.false_eq_true, ite_false, add_zero] at ih ⊢
      split_ifs at ih ⊢ <;> omega
    · simp only [h, ite_false, add_zero]
      split_ifs at ih ⊢ <;> omega

/-- An entry of a list whose window `s, …, s + n - 1` is replaced by `M`. -/
lemma getD_window {β : Type*} (l M : List β) {s n : ℕ} (h : s + n ≤ l.length) (d : β) (t : ℕ) :
    (l.take s ++ M ++ l.drop (s + n)).getD t d =
      if t < s then l.getD t d else if t < s + M.length then M.getD (t - s) d else l.getD (t - M.length + n) d := by
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  by_cases h1 : t < s
  · rw [ite_pos' h1, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h1]
  rw [ite_neg' h1, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_take, Nat.min_eq_left (show s ≤ l.length by omega)]
  by_cases h2 : t < s + M.length
  · rw [ite_pos' h2, List.getElem?_append_left (by omega)]
  · rw [ite_neg' h2, List.getElem?_append_right (by omega), List.getElem?_drop]
    congr 2; omega

/-- Counting in a list whose window `s, …, s + n - 1` is replaced by `M`. -/
lemma countP_window {β : Type*} (p : β → Bool) (l M : List β) (s n : ℕ) :
    (l.take s ++ M ++ l.drop (s + n)).countP p + ((l.drop s).take n).countP p = l.countP p + M.countP p := by
  conv_rhs => rw [← List.take_append_drop s l, ← List.take_append_drop n (l.drop s)]
  simp only [List.countP_append, List.drop_drop]
  omega

/-- After the box, the keys of its input strands are ports. -/
lemma boxKey_window_isLeft (E : List OKey) (b s n : ℕ) (h : s + n ≤ E.length) :
    ∀ x ∈ ((E.map (ORun.boxKey E b s n)).drop s).take n, x.isLeft := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [List.length_take, List.length_drop, List.length_map] at hi
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
  obtain ⟨t'', -, h2⟩ := boxKey_input E b s n i (by omega)
  rw [List.getD_eq_getElem _ _ (by omega)] at h2
  rw [h2]; rfl

/-- After the box, a key of bends occurs as often as before, or not at all. -/
lemma count_inr_boxKey (E : List OKey) (b s n c : ℕ) :
    (E.map (ORun.boxKey E b s n)).count (.inr c) = 0 ∨
      (E.map (ORun.boxKey E b s n)).count (.inr c) = E.count (.inr c) := by
  have hG : ∀ z, ORun.boxKey E b s n z = .inr c → z = .inr c ∧ ∀ t < n, z ≠ E.getD (s + t) (.inr 0) := by
    intro z hz
    rcases boxKey_cases E b s n z with h | ⟨_, _, _, h⟩
    · refine ⟨h ▸ hz, fun t ht he => ?_⟩
      obtain ⟨_, _, h'⟩ := boxKey_input E b s n t ht
      rw [← he, hz] at h'; cases h'
    · rw [h] at hz; cases hz
  by_cases hc : ∀ t < n, (.inr c : OKey) ≠ E.getD (s + t) (.inr 0)
  · refine Or.inr ?_
    simp only [List.count, List.countP_map]
    refine List.countP_congr fun z _ => ?_
    simp only [Function.comp, beq_iff_eq]
    exact ⟨fun h => (hG z h).1, fun h => by subst h; exact boxKey_of_ne E b s n _ hc⟩
  · refine Or.inl (List.count_eq_zero.2 fun hm => hc ?_)
    obtain ⟨z, -, hz⟩ := List.mem_map.1 hm
    exact (hG z hz).1 ▸ (hG z hz).2

/-- The input strands of the box whose key is a new key of bends: a key of bends not met at an earlier input. -/
def NewInr (E : List OKey) (s T : ℕ) : Prop :=
  (E.getD (s + T) (.inr 0)).isRight ∧ ∀ t < T, E.getD (s + t) (.inr 0) ≠ E.getD (s + T) (.inr 0)

instance (E : List OKey) (s T : ℕ) : Decidable (NewInr E s T) := by unfold NewInr; infer_instance

/-- **The strands of bends after the box**: each new key of bends at an input loses its two strands. -/
lemma countP_boxKey (E : List OKey) (htwo : ∀ c, E.count (.inr c) = 0 ∨ E.count (.inr c) = 2) (b s : ℕ) :
    ∀ T, s + T ≤ E.length → (E.map (ORun.boxKey E b s T)).countP (fun x => x.isRight) +
      2 * (List.range T).countP (fun T => decide (NewInr E s T)) = E.countP (fun x => x.isRight)
  | 0, _ => by simp [ORun.boxKey]
  | T + 1, hT => by
    have ih := countP_boxKey E htwo b s T (by omega)
    set a := E.getD (s + T) (.inr 0)
    have hu := countP_map_upd (ORun.boxKey E b s T) a (.inl (b, T)) rfl E
    have hk : ORun.boxKey E b s (T + 1) = fun z => if z = a then .inl (b, T) else ORun.boxKey E b s T z := rfl
    rw [← hk] at hu
    rw [List.range_succ, List.countP_append]
    by_cases hn : NewInr E s T
    · have h1 : ORun.boxKey E b s T a = a := boxKey_of_ne E b s T a fun t ht => (hn.2 t ht).symm
      obtain ⟨c, hc⟩ : ∃ c, a = .inr c := Sum.isRight_iff.1 hn.1
      have hmem : a ∈ E := by
        show E.getD (s + T) (.inr 0) ∈ E
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have h2 : E.count a = 2 := by
        rcases htwo c with h | h
        · rw [← hc] at h; exact absurd (List.count_pos_iff.2 hmem) (by omega)
        · rw [hc]; exact h
      rw [h1, h2] at hu; simp only [show a.isRight = true from hn.1, ite_true] at hu
      simp only [List.countP_singleton, decide_eq_true hn, ite_true] at ⊢
      omega
    · have h1 : (ORun.boxKey E b s T a).isRight = false := by
        by_cases hr : a.isRight
        · obtain ⟨t, ht, he⟩ : ∃ t < T, E.getD (s + t) (.inr 0) = a := by
            by_contra hx; push Not at hx; exact hn ⟨hr, hx⟩
          obtain ⟨_, _, h⟩ := boxKey_input E b s T t ht
          rw [he] at h; rw [h]; rfl
        · rcases boxKey_cases E b s T a with h | ⟨_, _, _, h⟩
          · rw [h]; simpa using hr
          · rw [h]; rfl
      rw [h1] at hu
      simp only [List.countP_singleton, decide_eq_false hn, Bool.false_eq_true, ite_false] at hu ⊢
      omega

/-- **The unmarked vertices of a box**: the caps of its input zigzags and the cups of its output zigzags. -/
lemma upc_box {N : ℕ} (P : Fin N → Prop) (b L : ℕ) (hN : L + (boxW σ b).length ≤ N)
    (hP : ∀ i (h : L + i < N), i < (boxW σ b).length → (P ⟨L + i, h⟩ ↔ markedLoc σ b i)) :
    ∀ i ≤ (boxW σ b).length, upc N P L =
      upc N P (L + i) + min i (2 * σ.nIn b) / 2 + (i + 1 - (2 * σ.nIn b + (σ.word b).length)) / 2
  | 0, _ => by simp
  | i + 1, hi => by
    have ih := upc_box P b L hN hP i (by omega)
    have hl : (boxW σ b).length = 2 * σ.nOut b + (σ.word b).length + 2 * σ.nIn b := by
      simp [boxW, marksW_length]; ring
    by_cases hm : markedLoc σ b i
    · have := upc_succ_mk P (L := L + i) (by omega) ((hP i (by omega) (by omega)).2 hm)
      unfold markedLoc at hm; rw [← Nat.add_assoc]; omega
    · have := upc_succ_un P (L := L + i) (by omega) (fun h => hm ((hP i (by omega) (by omega)).1 h))
      unfold markedLoc at hm; rw [← Nat.add_assoc]; omega

/-- The tags of the generators of a new box. -/
lemma tagAt_box (w : List BGen) (b s i : ℕ) (hi : i < (boxW σ b).length) :
    tagAt σ (.box b s :: w) ((substW σ w).length + i) = if markedLoc σ b i then some (b, i) else none := by
  rw [tagAt_cons_ge σ _ w (by omega), pieceTags_box_getD, Nat.add_sub_cancel_left]
  simp only [hi, true_and]

/-- **The strand graph after a box**, numbered globally from `L`: the caps of the input zigzags join each input's
mark to its strand, the cups of the output zigzags start the output strands, and every other new edge joins two
marked generators. -/
theorem gRunFrom_box {st : GState} {b s : ℕ} (L : ℕ) (hfit : s + σ.nIn b ≤ st.len) {ls : GState}
    (hls : gRunFrom (σ.nIn b) (boxW σ b) (windowState (σ.nIn b)) = some ls) (hm : ls.len = σ.nOut b) :
    ∃ st', gRunFrom L (piece σ (.box b s)) st = some st' ∧ st'.len = st.len - σ.nIn b + σ.nOut b ∧
      (∀ t, st'.src t = if t < s then st.src t else if t < s + σ.nOut b then
        L + 2 * σ.nIn b + (σ.word b).length + 2 * (t - s) else st.src (t - σ.nOut b + σ.nIn b)) ∧
      (∀ t < σ.nIn b, (L + 2 * t, L + 2 * t + 1) ∈ st'.edges ∧ (L + 2 * t + 1, st.src (s + t)) ∈ st'.edges) ∧
      (∀ u < σ.nOut b, (L + 2 * σ.nIn b + (σ.word b).length + 2 * u,
        L + 2 * σ.nIn b + (σ.word b).length + 2 * u + 1) ∈ st'.edges) ∧
      (∀ e ∈ st.edges, e ∈ st'.edges) ∧
      ∀ e ∈ st'.edges, e ∈ st.edges ∨
        (∃ t < σ.nIn b, e = (L + 2 * t, L + 2 * t + 1) ∨ e = (L + 2 * t + 1, st.src (s + t))) ∨
        (∃ u < σ.nOut b, e = (L + 2 * σ.nIn b + (σ.word b).length + 2 * u,
          L + 2 * σ.nIn b + (σ.word b).length + 2 * u + 1)) ∨
        (L ≤ e.1 ∧ L ≤ e.2 ∧ markedLoc σ b (e.1 - L) ∧ markedLoc σ b (e.2 - L)) := by
  obtain ⟨hsrc, hin, hout, hcl⟩ := boxW_struct σ b ls hls hm
  have hR : ∀ x, σ.nIn b ≤ x → relabel st s (σ.nIn b) L x = L + (x - σ.nIn b) := fun x hx => by
    simp [relabel, show ¬ x < σ.nIn b by omega]
  have hR' : ∀ x, x < σ.nIn b → relabel st s (σ.nIn b) L x = st.src (s + x) := fun x hx => by
    simp [relabel, hx]
  refine ⟨_, gRunFrom_shift st s (σ.nIn b) L hfit (boxW σ b) ls hls, by simp [embedState, hm], fun t => ?_,
    fun t ht => ?_, fun u hu => ?_, fun e he => List.mem_append_right _ he, fun e he => ?_⟩
  · simp only [embedState, hm]
    split_ifs with h1 h2 <;> try rfl
    rw [hsrc _ (by omega), hR _ (by omega)]; omega
  · simp only [embedState, List.mem_append, List.mem_map]
    exact ⟨Or.inl ⟨_, (hin t ht).1, by rw [hR _ (by omega), hR _ (by omega)]; simp; omega⟩,
      Or.inl ⟨_, (hin t ht).2, by rw [hR _ (by omega), hR' _ ht]; simp; omega⟩⟩
  · simp only [embedState, List.mem_append, List.mem_map]
    exact Or.inl ⟨_, hout u (by omega), by rw [hR _ (by omega), hR _ (by omega)]; simp; omega⟩
  · simp only [embedState, List.mem_append, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩ | he
    · rcases hcl e' he' with ⟨t, ht, rfl | rfl⟩ | ⟨u, hu, rfl⟩ | ⟨h1, h2, h3, h4⟩
      · refine Or.inr (Or.inl ⟨t, ht, Or.inl ?_⟩)
        rw [hR _ (by omega), hR _ (by omega)]; simp; omega
      · refine Or.inr (Or.inl ⟨t, ht, Or.inr ?_⟩)
        rw [hR _ (by omega), hR' _ ht]; simp; omega
      · refine Or.inr (Or.inr (Or.inl ⟨u, by omega, ?_⟩))
        rw [hR _ (by omega), hR _ (by omega)]; simp; omega
      · refine Or.inr (Or.inr (Or.inr ?_))
        simp only [hR _ h1, hR _ h2, Nat.add_sub_cancel_left]
        exact ⟨by omega, by omega, h3, h4⟩
    · exact Or.inl he

/-- The tag of a port. -/
lemma tagAt_box_port (w : List BGen) (b s p : ℕ) (hp : p < σ.nIn b + σ.nOut b) :
    tagAt σ (.box b s :: w) ((substW σ w).length + (portTag σ (b, p)).2) = some (portTag σ (b, p)) := by
  have hl : (boxW σ b).length = 2 * σ.nOut b + (σ.word b).length + 2 * σ.nIn b := by
    simp [boxW, marksW_length]; ring
  have hm : (portTag σ (b, p)).2 < (boxW σ b).length ∧ markedLoc σ b (portTag σ (b, p)).2 := by
    rw [hl]; unfold markedLoc portTag; dsimp only; split_ifs <;> dsimp only <;> omega
  rw [tagAt_box w b s _ hm.1]; simp only [hm.2, ite_true]
  unfold portTag; split_ifs <;> rfl

/-! ### The box's new edges, projected on the old graph -/

section Proj

variable {N : ℕ} (O : Fin N → Fin N → Prop) (L n m Y : ℕ) (A : ℕ → ℕ)

/-- The first ends of the zigzag edges of the box: the input marks, then the output cups. -/
def inF (i : ℕ) : ℕ := if i < n then L + 2 * i else Y + 2 * (i - n)

/-- The second ends of the zigzag edges of the box: the input caps, then the output marks. -/
def inG (i : ℕ) : ℕ := if i < n then L + 2 * i + 1 else Y + 2 * (i - n) + 1

/-- The old graph with the zigzag edges of the box. -/
def boxR1 : Fin N → Fin N → Prop := addPairs O (inF L n Y) (inG L n Y) (n + m)

/-- The old graph with the zigzag edges of the box and the first `T` input caps joined to their strands. -/
def boxR3 (T : ℕ) : Fin N → Fin N → Prop := addPairs (boxR1 O L n m Y) (fun t => L + 2 * t + 1) A T

/-- The projection on the old graph: an input's mark and cap go to its strand once joined, to the cap before; an
output's cup and mark go to the cup. -/
def boxPr (T x : ℕ) : ℕ :=
  if L ≤ x ∧ x < L + 2 * n then (if (x - L) / 2 < T then A ((x - L) / 2) else L + 2 * ((x - L) / 2) + 1)
  else if Y ≤ x ∧ x < Y + 2 * m then Y + 2 * ((x - Y) / 2) else x

variable {L n m Y A}

lemma boxPr_low (T : ℕ) {x : ℕ} (hY : L + 2 * n ≤ Y) (hx : x < L) : boxPr L n m Y A T x = x := by
  simp [boxPr, show ¬ L ≤ x by omega, show ¬ Y ≤ x by omega]

lemma boxPr_in (T : ℕ) {t : ℕ} (ht : t < n) (j : ℕ) (hj : j < 2) :
    boxPr L n m Y A T (L + 2 * t + j) = if t < T then A t else L + 2 * t + 1 := by
  have h : (L + 2 * t + j - L) / 2 = t := by omega
  simp only [boxPr, h, show L ≤ L + 2 * t + j ∧ L + 2 * t + j < L + 2 * n by omega, and_self, ite_true]

lemma boxPr_out (T : ℕ) (hY : L + 2 * n ≤ Y) {u : ℕ} (hu : u < m) (j : ℕ) (hj : j < 2) :
    boxPr L n m Y A T (Y + 2 * u + j) = Y + 2 * u := by
  have h : (Y + 2 * u + j - Y) / 2 = u := by omega
  simp only [boxPr, h, show ¬ (L ≤ Y + 2 * u + j ∧ Y + 2 * u + j < L + 2 * n) by omega,
    show Y ≤ Y + 2 * u + j ∧ Y + 2 * u + j < Y + 2 * m by omega, and_self, ite_true, ite_false]

lemma boxPr_cases (T x : ℕ) : x < L ∨ (∃ t < n, ∃ j < 2, x = L + 2 * t + j) ∨
    (∃ u < m, ∃ j < 2, x = Y + 2 * u + j) ∨ (L ≤ x ∧ boxPr L n m Y A T x = x) := by
  by_cases h1 : x < L
  · exact Or.inl h1
  by_cases h2 : x < L + 2 * n
  · exact Or.inr (Or.inl ⟨(x - L) / 2, by omega, (x - L) % 2, by omega, by omega⟩)
  by_cases h3 : Y ≤ x ∧ x < Y + 2 * m
  · exact Or.inr (Or.inr (Or.inl ⟨(x - Y) / 2, by omega, (x - Y) % 2, by omega, by omega⟩))
  refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
  simp [boxPr, show ¬ (L ≤ x ∧ x < L + 2 * n) by omega, h3]

variable (hA : ∀ t < n, A t < L) (hY : L + 2 * n ≤ Y) (hN : Y + 2 * m ≤ N)
include hA hY hN

lemma boxPr_lt (T : ℕ) (x : Fin N) : boxPr L n m Y A T x.1 < N := by
  rcases boxPr_cases (L := L) (n := n) (Y := Y) (A := A) (m := m) T x.1 with h | ⟨t, ht, j, hj, h⟩ | ⟨u, hu, j, hj, h⟩ | ⟨_, h⟩
  · rw [boxPr_low T hY h]; exact x.2
  · rw [h, boxPr_in T ht j hj]; split_ifs <;> [have := hA t ht; skip] <;> omega
  · rw [h, boxPr_out T hY hu j hj]; omega
  · rw [h]; exact x.2

omit hA hY hN in
lemma boxR3_in {T t : ℕ} (ht : t < n) (u v : Fin N) (hu : u.1 = L + 2 * t) (hv : v.1 = L + 2 * t + 1) :
    boxR3 O L n m Y A T u v :=
  Or.inl (Or.inr ⟨t, by omega, by simp [inF, ht, hu], by simp [inG, ht, hv]⟩)

omit hA hY hN in
lemma boxR3_out {T u' : ℕ} (hu' : u' < m) (u v : Fin N) (hu : u.1 = Y + 2 * u') (hv : v.1 = Y + 2 * u' + 1) :
    boxR3 O L n m Y A T u v :=
  Or.inl (Or.inr ⟨n + u', by omega, by simp [inF, hu], by simp [inG, hv]⟩)

/-- **Connectivity after the box's edges**, read on the old graph through the projection. -/
lemma eqvGen_boxR3 (hO : ∀ u v, O u v → u.1 < L ∧ v.1 < L) {T : ℕ} (hT : T ≤ n) (u v : Fin N) :
    EqvGen (boxR3 O L n m Y A T) u v ↔
      EqvGen O ⟨boxPr L n m Y A T u.1, boxPr_lt hA hY hN T u⟩ ⟨boxPr L n m Y A T v.1, boxPr_lt hA hY hN T v⟩ := by
  set π : Fin N → Fin N := fun x => ⟨boxPr L n m Y A T x.1, boxPr_lt hA hY hN T x⟩
  refine eqvGen_iff_proj π (fun u v h => Or.inl (Or.inl h)) (fun u v h => ?_) (fun x => ?_) u v
  · have hpi : ∀ i < n + m, boxPr L n m Y A T (inF L n Y i) = boxPr L n m Y A T (inG L n Y i) := by
      intro i hi
      simp only [inF, inG]
      split_ifs with h
      · rw [show L + 2 * i = L + 2 * i + 0 by rfl, boxPr_in T h 0 (by omega), boxPr_in T h 1 (by omega)]
      · rw [show Y + 2 * (i - n) = Y + 2 * (i - n) + 0 by rfl, boxPr_out T hY (by omega) 0 (by omega),
          boxPr_out T hY (by omega) 1 (by omega)]
    rcases h with (h | ⟨i, hi, h1, h2⟩) | ⟨t, ht, h1, h2⟩
    · obtain ⟨h1, h2⟩ := hO u v h
      have e1 : π u = u := Fin.ext (boxPr_low T hY h1)
      have e2 : π v = v := Fin.ext (boxPr_low T hY h2)
      rw [e1, e2]; exact EqvGen.rel _ _ h
    · have : π u = π v := Fin.ext (by simp only [π, h1, h2]; exact hpi i hi)
      rw [this]; exact EqvGen.refl _
    · have : π u = π v := Fin.ext (by
        simp only [π, h1, h2, boxPr_in T (show t < n by omega) 1 (by omega), ht, ite_true,
          boxPr_low T hY (hA t (by omega))])
      rw [this]; exact EqvGen.refl _
  · rcases boxPr_cases (L := L) (n := n) (Y := Y) (A := A) (m := m) T x.1 with h | ⟨t, ht, j, hj, h⟩ | ⟨u, hu, j, hj, h⟩ | ⟨_, h⟩
    · rw [show π x = x from Fin.ext (boxPr_low T hY h)]; exact EqvGen.refl _
    · have hc : EqvGen (boxR3 O L n m Y A T) ⟨L + 2 * t + 1, by omega⟩ (π x) := by
        by_cases hT : t < T
        · refine EqvGen.rel _ _ (Or.inr ⟨t, hT, rfl, ?_⟩)
          simp only [π, h, boxPr_in T ht j hj, hT, ite_true]
        · rw [show π x = ⟨L + 2 * t + 1, by omega⟩ from Fin.ext (by simp only [π, h, boxPr_in T ht j hj, hT, ite_false])]
          exact EqvGen.refl _
      refine EqvGen.trans _ _ _ ?_ hc
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact EqvGen.rel _ _ (boxR3_in O ht _ _ (by simp only [h]; rfl) rfl)
      · rw [show (⟨L + 2 * t + 1, by omega⟩ : Fin N) = x from Fin.ext h.symm]; exact EqvGen.refl _
    · have e : π x = ⟨Y + 2 * u, by omega⟩ := Fin.ext (by simp only [π, h, boxPr_out T hY hu j hj])
      rw [e]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [show (⟨Y + 2 * u, by omega⟩ : Fin N) = x from Fin.ext h.symm]; exact EqvGen.refl _
      · exact EqvGen.symm _ _ (EqvGen.rel _ _ (boxR3_out O hu _ _ rfl h))
    · rw [show π x = x from Fin.ext h]; exact EqvGen.refl _

end Proj

/-- Looking up a key that is not listed. -/
lemma lookup_range_none {β : Type*} (key : ℕ → ℕ × ℕ) (f : ℕ → β) {d : ℕ × ℕ} :
    ∀ M, (∀ u < M, key u ≠ d) → ((List.range M).map fun u => (key u, f u)).lookup d = none
  | 0, _ => rfl
  | M + 1, h => by
    rw [List.range_succ, List.map_append, List.lookup_append, lookup_range_none key f M fun u hu => h u (by omega)]
    simp [List.lookup, show (d == key M) = false by simpa using (h M (by omega)).symm]

/-- Looking up a listed key. -/
lemma lookup_range_some {β : Type*} (key : ℕ → ℕ × ℕ) (hk : ∀ u u', key u = key u' → u = u') (f : ℕ → β) {u : ℕ} :
    ∀ M, u < M → ((List.range M).map fun u => (key u, f u)).lookup (key u) = some (f u)
  | M + 1, h => by
    rw [List.range_succ, List.map_append, List.lookup_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [lookup_range_some key hk f M h]; rfl
    · rw [lookup_range_none key f u fun u' hu' e => by have := hk _ _ e; omega]; simp

/-- **A box**: each input port joins the class of its strand, each output port starts a class of its own, and the
classes of bends met at the inputs leave the count of strands of bends. -/
theorem OInv.box {w : List BGen} {N : ℕ} {P : Fin N → Prop} {st : GState} {o : ORun} {k : Fin N → OKey}
    (I : OInv σ w N P st o k) (hσ : σ.Valid) {b s : ℕ} (hfit : s + σ.nIn b ≤ st.len) (hb : b ∉ boxesW w)
    (hN : (substW σ (.box b s :: w)).length ≤ N)
    (hP : ∀ x : Fin N, x.1 < (substW σ (.box b s :: w)).length → (P x ↔ (tagAt σ (.box b s :: w) x.1).isSome)) :
    ∃ st' k', gRunFrom (substW σ w).length (piece σ (.box b s)) st = some st' ∧
      OInv σ (.box b s :: w) N P st' (o.box (σ.nIn b) (σ.nOut b) b s) k' := by
  obtain ⟨ls, hls, hm⟩ := hσ b
  obtain ⟨st', hrun, hlen', hsrc, hin, hout, hold, hcl⟩ := gRunFrom_box (substW σ w).length hfit hls hm
  set L := (substW σ w).length with hL
  set n := σ.nIn b with hn
  set m := σ.nOut b with hm'
  set W := (σ.word b).length with hW
  set Y := L + 2 * n + W with hY
  have hK : (boxW σ b).length = 2 * n + W + 2 * m := by simp [boxW, marksW_length, n, m, W]; ring
  have hlen : (substW σ (.box b s :: w)).length = Y + 2 * m := by
    simp only [substW, piece, List.length_append, List.length_map, hK, ← hL, Y]; ring
  rw [hlen] at hN hP
  set E := o.ends with hE
  set G := ORun.boxKey E b s n with hG
  have hEl : E.length = st.len := I.len
  set A : ℕ → ℕ := fun t => st.src (s + t) with hAdef
  have hA : ∀ t < n, A t < L := fun t ht => I.src_lt _ (by omega)
  set O := oRel N st.edges P with hOdef
  have hO : ∀ u v, O u v → u.1 < L ∧ v.1 < L := fun u v h => I.edge_lt _ h.1
  have hisoO : ∀ z : Fin N, L ≤ z.1 → ∀ y, EqvGen O z y → y = z := fun z hz y h =>
    eqvGen_eq_of_noEdge (fun y => ⟨fun h => by have := (hO _ _ h).1; omega,
      fun h => by have := (hO _ _ h).2; omega⟩) h
  have hPw : ∀ x : Fin N, x.1 < L → (P x ↔ (tagAt σ w x.1).isSome) := fun x hx => by
    rw [hP x (by omega), tagAt_cons_lt σ _ w hx]
  have htag : ∀ x : Fin N, L ≤ x.1 → x.1 < Y + 2 * m →
      tagAt σ (.box b s :: w) x.1 = if markedLoc σ b (x.1 - L) then some (b, x.1 - L) else none := fun x h1 h2 => by
    rw [← tagAt_box w b s (x.1 - L) (by omega), Nat.add_sub_cancel' h1]
  have hPn : ∀ x : Fin N, L ≤ x.1 → x.1 < Y + 2 * m → (P x ↔ markedLoc σ b (x.1 - L)) := fun x h1 h2 => by
    rw [hP x h2, htag x h1 h2]; split_ifs <;> simp_all
  have wA : ∀ t (ht : t < n), Watched σ w (⟨A t, by have := hA t ht; omega⟩ : Fin N) := fun t ht =>
    ⟨hA t ht, Or.inl (I.src_un _ (by omega))⟩
  have kA : ∀ t (ht : t < n), k ⟨A t, by have := hA t ht; omega⟩ = E.getD (s + t) (.inr 0) := fun t ht =>
    I.ends _ (by omega) _
  have hkeyO : ∀ a, Watched σ w a → ¬ P a → (HasMark O P a ↔ (k a).isLeft) := fun a ha hp =>
    hasMark_iff_key I.rep (fun y hy => (I.marked hPw y hy).imp id fun h z hz => eqvGen_eq_of_noEdge h hz)
      (I.inl_marked hPw) ha hp
  have hAP : ∀ t (ht : t < n), ¬ P ⟨A t, by have := hA t ht; omega⟩ := fun t ht => by
    rw [hPw _ (hA t ht), I.src_un _ (by omega)]; simp
  -- the new wiring
  have hO' : oRel N st'.edges P = boxR3 O L n m Y A n := by
    funext u v; apply propext
    simp only [boxR3, boxR1, addPairs, inF, inG]
    constructor
    · rintro ⟨he, hu⟩
      rcases hcl _ he with he | ⟨t, ht, h | h⟩ | ⟨u', hu', h⟩ | ⟨h1, h2, h3, h4⟩
      · exact Or.inl (Or.inl ⟨he, hu⟩)
      · simp only [Prod.mk.injEq] at h
        exact Or.inl (Or.inr ⟨t, by omega, by simp [ht, h.1], by simp [ht, h.2]⟩)
      · simp only [Prod.mk.injEq] at h
        exact Or.inr ⟨t, ht, h.1, h.2⟩
      · simp only [Prod.mk.injEq] at h
        exact Or.inl (Or.inr ⟨n + u', by omega, by simp [h.1], by simp [h.2]⟩)
      · have l1 := markedLoc_lt σ h3
        have l2 := markedLoc_lt σ h4
        rcases hu with hu | hu
        · exact absurd ((hPn u h1 (by omega)).2 h3) hu
        · exact absurd ((hPn v h2 (by omega)).2 h4) hu
    · rintro ((h | ⟨i, hi, h1, h2⟩) | ⟨t, ht, h1, h2⟩)
      · exact ⟨hold _ h.1, h.2⟩
      · split_ifs at h1 h2 with hi'
        · refine ⟨by rw [h1, h2]; exact (hin i hi').1, Or.inr fun hp => ?_⟩
          have := (hPn v (by omega) (by omega)).1 hp; unfold markedLoc at this; omega
        · refine ⟨by rw [h1, h2]; exact hout (i - n) (by omega), Or.inl fun hp => ?_⟩
          have := (hPn u (by omega) (by omega)).1 hp; unfold markedLoc at this; omega
      · refine ⟨by rw [h1, h2]; exact (hin t ht).2, Or.inl fun hp => ?_⟩
        have := (hPn u (by omega) (by omega)).1 hp; unfold markedLoc at this; omega
  set π : Fin N → Fin N := fun x => ⟨boxPr L n m Y A n x.1, boxPr_lt hA (by omega) (by omega) n x⟩ with hπ
  have hconn : ∀ u v, EqvGen (oRel N st'.edges P) u v ↔ EqvGen O (π u) (π v) := fun u v => by
    rw [hO']; exact eqvGen_boxR3 O hA (by omega) (by omega) hO le_rfl u v
  have hconnT : ∀ T ≤ n, ∀ u v, EqvGen (boxR3 O L n m Y A T) u v ↔
      EqvGen O ⟨boxPr L n m Y A T u.1, boxPr_lt hA (by omega) (by omega) T u⟩
        ⟨boxPr L n m Y A T v.1, boxPr_lt hA (by omega) (by omega) T v⟩ := fun T hT =>
    eqvGen_boxR3 O hA (by omega) (by omega) hO hT
  have hportT : ∀ t (ht : t < n), P ⟨L + 2 * t, by omega⟩ := fun t ht =>
    (hPn _ (by simp) (by simp; omega)).2 (by simp [markedLoc]; omega)
  have hcon : ∀ z : Fin N, L ≤ z.1 → ∀ y, EqvGen O z y → y.1 < L → False := fun z hz y h hy => by
    have := hisoO z hz y h; subst this; omega
  have hcast : ∀ a c d e : Fin N, a.1 = d.1 → c.1 = e.1 → EqvGen O a c → EqvGen O d e := fun a c d e h1 h2 h => by
    obtain rfl : a = d := Fin.ext h1; obtain rfl : c = e := Fin.ext h2; exact h
  have hNew : ∀ T, ¬ NewInr E s T ↔ (E.getD (s + T) (.inr 0)).isLeft ∨
      ∃ t < T, E.getD (s + t) (.inr 0) = E.getD (s + T) (.inr 0) := fun T => by
    unfold NewInr; cases E.getD (s + T) (.inr 0) <;> simp
  have hmA : ∀ T (hT : T < n), HasMark (boxR3 O L n m Y A T) P ⟨A T, by have := hA T hT; omega⟩ ↔
      (E.getD (s + T) (.inr 0)).isLeft ∨ ∃ t < T, E.getD (s + t) (.inr 0) = E.getD (s + T) (.inr 0) := by
    intro T hT
    have ea : boxPr L n m Y A T (A T) = A T := boxPr_low T (by omega) (hA T hT)
    have e2 : (∃ t < T, E.getD (s + t) (.inr 0) = E.getD (s + T) (.inr 0)) ↔
        ∃ t, ∃ ht : t < T, EqvGen O ⟨A t, by have := hA t (by omega); omega⟩ ⟨A T, by have := hA T hT; omega⟩ :=
      ⟨fun ⟨t, ht, e⟩ => ⟨t, ht, (I.rep _ _ (wA t (by omega)) (wA T hT)).2 (by rw [kA t (by omega), kA T hT, e])⟩,
        fun ⟨t, ht, e⟩ => ⟨t, ht, by rw [← kA t (by omega), ← kA T hT]; exact (I.rep _ _ (wA t (by omega)) (wA T hT)).1 e⟩⟩
    rw [e2, ← kA T hT, ← hkeyO _ (wA T hT) (hAP T hT)]
    constructor
    · rintro ⟨y, hy, hyA⟩
      have h' := (hconnT T hT.le _ _).1 hyA
      have hl : (⟨boxPr L n m Y A T (A T), boxPr_lt hA (by omega) (by omega) T ⟨A T, by have := hA T hT; omega⟩⟩ : Fin N).1 < L := by
        dsimp only; rw [ea]; exact hA T hT
      rcases boxPr_cases (L := L) (n := n) (Y := Y) (A := A) (m := m) T y.1 with
        hy1 | ⟨t, ht, j, hj, hyt⟩ | ⟨u, hu, j, hj, hyu⟩ | ⟨hy1, hy2⟩
      · exact Or.inl ⟨y, hy, hcast _ _ _ _ (boxPr_low T (by omega) hy1) ea h'⟩
      · by_cases htT : t < T
        · exact Or.inr ⟨t, htT, hcast _ _ _ _ (by dsimp only; rw [hyt, boxPr_in T ht j hj]; simp [htT]) ea h'⟩
        · exact (hcon _ (by dsimp only; rw [hyt, boxPr_in T ht j hj]; simp only [htT, ↓reduceIte]; omega) _ h' hl).elim
      · exact (hcon _ (by dsimp only; rw [hyu, boxPr_out T (by omega) hu j hj]; omega) _ h' hl).elim
      · exact (hcon _ (by dsimp only; rw [hy2]; exact hy1) _ h' hl).elim
    · rintro (⟨y, hy, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨y, hy, EqvGen.mono (fun u v h => Or.inl (Or.inl h)) _ _ h⟩
      · refine ⟨_, hportT t (by omega), EqvGen.trans _ (⟨L + 2 * t + 1, by omega⟩ : Fin N) _
          (EqvGen.rel _ _ (boxR3_in O (by omega) _ _ rfl rfl)) (EqvGen.trans _ ⟨A t, by have := hA t (by omega); omega⟩ _
            (EqvGen.rel _ _ (Or.inr ⟨t, ht, rfl, rfl⟩)) (EqvGen.mono (fun u v h => Or.inl (Or.inl h)) _ _ h))⟩
  have hiso1 : ∀ T (hT : T < n + m) (z : Fin N), (z.1 = inF L n Y T ∨ z.1 = inG L n Y T) →
      ∀ y, EqvGen (addPairs O (inF L n Y) (inG L n Y) T) z y → y = z := by
    intro T hT z hz y h
    refine eqvGen_eq_of_noEdge (fun y => ?_) h
    simp only [addPairs, not_or, not_exists, not_and]
    refine ⟨⟨fun h => ?_, fun i hi h1 _ => ?_⟩, ⟨fun h => ?_, fun i hi _ h2 => ?_⟩⟩
    · have := (hO _ _ h).1; rcases hz with hz | hz <;> simp only [inF, inG] at hz <;> split_ifs at hz <;> omega
    · rcases hz with hz | hz <;> simp only [inF, inG] at hz h1 <;> split_ifs at hz h1 <;> omega
    · have := (hO _ _ h).2; rcases hz with hz | hz <;> simp only [inF, inG] at hz <;> split_ifs at hz <;> omega
    · rcases hz with hz | hz <;> simp only [inF, inG] at hz h2 <;> split_ifs at hz h2 <;> omega
  -- counting
  have hcount : 2 * unmarked (oRel N st'.edges P) P + 2 * (n + m) +
      2 * (List.range n).countP (fun T => decide (NewInr E s T)) = 2 * unmarked O P := by
    have h3 := unmarked_addPairs (boxR1 O L n m Y) P (fun t => L + 2 * t + 1) A (NewInr E s) (n := n)
      (fun T hT => ⟨by omega, by have := hA T hT; omega⟩) ?_ ?_ n le_rfl
    have h1 := unmarked_addPairs O P (inF L n Y) (inG L n Y) (fun _ => True) (n := n + m)
      (fun T hT => ⟨by simp only [inF]; split_ifs <;> omega, by simp only [inG]; split_ifs <;> omega⟩) ?_ ?_
      (n + m) le_rfl
    · rw [hO']
      change unmarked (boxR3 O L n m Y A n) P + _ = _ at h3
      change unmarked (boxR1 O L n m Y) P + _ = _ at h1
      simp only [decide_true, List.countP_true, List.length_range] at h1
      omega
    · intro T hT h
      have := congrArg Fin.val (hiso1 T hT _ (Or.inr rfl) _ h.symm)
      simp only [inF, inG] at this; split_ifs at this <;> omega
    · intro T hT
      simp only [not_true_eq_false, iff_false, not_and]
      by_cases hTn : T < n
      · rintro - ⟨x, hx, hxz⟩
        obtain rfl := hiso1 T hT _ (Or.inr rfl) _ hxz.symm
        have := (hPn _ (by simp only [inG, hTn, ↓reduceIte]; omega) (by simp only [inG, hTn, ↓reduceIte]; omega)).1 hx
        simp only [inG, hTn, ↓reduceIte, markedLoc] at this; omega
      · rintro ⟨x, hx, hxz⟩ -
        obtain rfl := hiso1 T hT _ (Or.inl rfl) _ hxz.symm
        have := (hPn _ (by simp only [inF, hTn, ↓reduceIte]; omega) (by simp only [inF, hTn, ↓reduceIte]; omega)).1 hx
        simp only [inF, hTn, ↓reduceIte, markedLoc] at this; omega
    · intro T hT h
      have e1 : boxPr L n m Y A T (L + 2 * T + 1) = L + 2 * T + 1 := by
        simp only [boxPr_in T hT 1 (by omega), lt_self_iff_false, ↓reduceIte]
      have e2 : boxPr L n m Y A T (A T) = A T := boxPr_low T (by omega) (hA T hT)
      have e := congrArg Fin.val (hisoO _ (by dsimp only; rw [e1]; omega) _ ((hconnT T hT.le _ _).1 h))
      simp only [e1, e2] at e; have := hA T hT; omega
    · intro T hT
      have hport : P ⟨L + 2 * T, by omega⟩ := (hPn _ (by simp) (by simp; omega)).2 (by simp [markedLoc]; omega)
      refine ⟨fun h => ?_, fun h => ⟨⟨_, hport, EqvGen.rel _ _ (boxR3_in O hT _ _ rfl rfl)⟩, ?_⟩⟩
      · exact (hNew T).2 ((hmA T hT).1 h.2)
      · exact (hmA T hT).2 ((hNew T).1 h)
  -- the new keys: an old or input vertex keeps the box-renamed key of its old class, an output its port
  obtain ⟨k', hk'⟩ : ∃ k' : Fin N → OKey, ∀ x, k' x = if x.1 < Y then G (k (π x)) else .inl (b, n + (x.1 - Y) / 2) :=
    ⟨_, fun _ => rfl⟩
  have hk'lt : ∀ x : Fin N, x.1 < Y → k' x = G (k (π x)) := fun x hx => by rw [hk' x]; simp only [hx, ↓reduceIte]
  have k'old : ∀ x : Fin N, x.1 < L → k' x = G (k x) := fun x hx => by
    have e : π x = x := Fin.ext (show boxPr L n m Y A n x.1 = x.1 from boxPr_low n (by omega) hx)
    rw [hk'lt x (by omega), e]
  have hπi : ∀ t (ht : t < n), ∀ j < 2, ∀ x : Fin N, x.1 = L + 2 * t + j →
      π x = ⟨A t, by have := hA t ht; omega⟩ := fun t ht j hj x hx => Fin.ext (by
    show boxPr L n m Y A n x.1 = A t
    rw [hx, boxPr_in n ht j hj]; simp only [ht, ↓reduceIte])
  have hπo : ∀ u < m, ∀ j < 2, ∀ x : Fin N, x.1 = Y + 2 * u + j → (π x).1 = Y + 2 * u := fun u hu j hj x hx => by
    show boxPr L n m Y A n x.1 = _; rw [hx]; exact boxPr_out n (by omega) hu j hj
  have k'in : ∀ t < n, ∀ x : Fin N, (x.1 = L + 2 * t ∨ x.1 = L + 2 * t + 1) →
      k' x = G (E.getD (s + t) (.inr 0)) := fun t ht x hx => by
    rw [hk'lt x (by omega)]
    rcases hx with hx | hx
    · rw [hπi t ht 0 (by omega) x (by omega), kA t ht]
    · rw [hπi t ht 1 (by omega) x hx, kA t ht]
  have k'out : ∀ u < m, ∀ x : Fin N, (x.1 = Y + 2 * u ∨ x.1 = Y + 2 * u + 1) → k' x = .inl (b, n + u) :=
    fun u hu x hx => by
      rw [hk' x]; simp only [show ¬ x.1 < Y by omega, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq, true_and]; omega
  -- the box renaming
  have hGc : ∀ z, G z = z ∨ ∃ t' < n, z = E.getD (s + t') (.inr 0) ∧ G z = .inl (b, t') := boxKey_cases E b s n
  have hGinp : ∀ t < n, ∃ t'' < n, G (E.getD (s + t) (.inr 0)) = .inl (b, t'') := fun t ht => boxKey_input E b s n t ht
  have hGinj : ∀ z z', (∀ p, z ≠ .inl (b, p)) → (∀ p, z' ≠ .inl (b, p)) → G z = G z' → z = z' :=
    fun _ _ h h' => boxKey_inj E b s n h h'
  have hGl : ∀ z : OKey, z.isLeft → (G z).isLeft := fun _ => boxKey_isLeft E b s n
  have hkne : ∀ x, Watched σ w x → ∀ p, k x ≠ .inl (b, p) := fun x hx p h => hb (I.inl_box x hx _ h)
  have hGne : ∀ x, Watched σ w x → ∀ p, n ≤ p → G (k x) ≠ .inl (b, p) := fun x hx p hp h => by
    rcases hGc (k x) with h1 | ⟨t', ht', -, h1⟩
    · exact hkne x hx p (h1 ▸ h)
    · rw [h1] at h; simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h; omega
  have hmapGetD : ∀ i < E.length, (E.map G).getD i (.inr 0) = G (E.getD i (.inr 0)) := fun i h => by
    simp [List.getD_eq_getElem?_getD, h]
  -- the watched vertices of the new word
  have hWf : ∀ x : Fin N, Watched σ (.box b s :: w) x → (x.1 < L ∧ Watched σ w x) ∨
      (∃ t < n, x.1 = L + 2 * t ∨ x.1 = L + 2 * t + 1) ∨ (∃ u < m, x.1 = Y + 2 * u ∨ x.1 = Y + 2 * u + 1) := by
    intro x hx
    have hx' : x.1 < Y + 2 * m := hlen ▸ hx.1
    by_cases hxL : x.1 < L
    · exact Or.inl ⟨hxL, (watched_cons_lt _ hxL).1 hx⟩
    right
    have h2 := hx.2
    rw [htag x (by omega) hx'] at h2
    by_cases hmk : markedLoc σ b (x.1 - L)
    · simp only [hmk, ↓reduceIte, reduceCtorEq, false_or, Option.some.injEq] at h2
      obtain ⟨⟨d1, d2⟩, hd, h2⟩ := h2
      simp only [portTag] at h2
      split_ifs at h2 with hlt <;> simp only [Prod.mk.injEq] at h2 <;> obtain ⟨rfl, h2⟩ := h2
      · exact Or.inl ⟨d2, by omega, Or.inl (by omega)⟩
      · simp only [IsPort] at hd
        exact Or.inr ⟨d2 - n, by omega, Or.inr (by omega)⟩
    · unfold markedLoc at hmk
      by_cases hxi : x.1 < L + 2 * n
      · exact Or.inl ⟨(x.1 - L) / 2, by omega, by omega⟩
      · exact Or.inr ⟨(x.1 - Y) / 2, by omega, by omega⟩
  have hWb : ∀ x : Fin N, ((∃ t < n, x.1 = L + 2 * t ∨ x.1 = L + 2 * t + 1) ∨
      (∃ u < m, x.1 = Y + 2 * u ∨ x.1 = Y + 2 * u + 1)) → Watched σ (.box b s :: w) x := by
    intro x hx
    have h1 : L ≤ x.1 := by rcases hx with ⟨t, ht, h | h⟩ | ⟨u, hu, h | h⟩ <;> omega
    have h2 : x.1 < Y + 2 * m := by rcases hx with ⟨t, ht, h | h⟩ | ⟨u, hu, h | h⟩ <;> omega
    refine ⟨by rw [hlen]; exact h2, ?_⟩
    rw [htag x h1 h2]
    rcases hx with ⟨t, ht, h | h⟩ | ⟨u, hu, h | h⟩
    · simp only [show markedLoc σ b (x.1 - L) from by unfold markedLoc; omega, ↓reduceIte]
      refine Or.inr ⟨(b, t), show t < σ.nIn b + σ.nOut b by omega, ?_⟩
      unfold portTag; split_ifs with h' <;> simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h' ⊢ <;> omega
    · simp only [show ¬ markedLoc σ b (x.1 - L) from by unfold markedLoc; omega, ↓reduceIte, true_or]
    · simp only [show ¬ markedLoc σ b (x.1 - L) from by unfold markedLoc; omega, ↓reduceIte, true_or]
    · simp only [show markedLoc σ b (x.1 - L) from by unfold markedLoc; omega, ↓reduceIte]
      refine Or.inr ⟨(b, n + u), show n + u < σ.nIn b + σ.nOut b by omega, ?_⟩
      unfold portTag; split_ifs with h' <;> simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h' ⊢ <;> omega
  -- the type of a watched vertex: old or input (its old class), or output (isolated)
  have hty : ∀ x : Fin N, Watched σ (.box b s :: w) x →
      (Watched σ w (π x) ∧ (π x).1 < L ∧ k' x = G (k (π x))) ∨
      (∃ u < m, (π x).1 = Y + 2 * u ∧ k' x = .inl (b, n + u)) := by
    intro x hx
    rcases hWf x hx with ⟨hxL, hw⟩ | ⟨t, ht, hxt⟩ | ⟨u, hu, hxu⟩
    · have e : π x = x := Fin.ext (show boxPr L n m Y A n x.1 = x.1 from boxPr_low n (by omega) hxL)
      exact Or.inl ⟨by rw [e]; exact hw, by rw [e]; exact hxL, hk'lt x (by omega)⟩
    · have e : π x = ⟨A t, by have := hA t ht; omega⟩ := by
        rcases hxt with h | h
        · exact hπi t ht 0 (by omega) x (by omega)
        · exact hπi t ht 1 (by omega) x h
      exact Or.inl ⟨by rw [e]; exact wA t ht, by rw [e]; exact hA t ht, hk'lt x (by omega)⟩
    · refine Or.inr ⟨u, hu, ?_, k'out u hu x hxu⟩
      rcases hxu with h | h
      · exact hπo u hu 0 (by omega) x (by omega)
      · exact hπo u hu 1 (by omega) x h
  -- the ports of the new word
  have hptin : ∀ t < n, tagAt σ (.box b s :: w) (L + 2 * t) = some (portTag σ (b, t)) := fun t ht => by
    have h := tagAt_box_port (σ := σ) w b s t (by omega)
    have e : (portTag σ (b, t)).2 = 2 * t := by
      unfold portTag; split_ifs with h' <;> simp only at h' ⊢
    rw [e] at h; exact h
  have hptout : ∀ u < m, tagAt σ (.box b s :: w) (Y + 2 * u + 1) = some (portTag σ (b, n + u)) := fun u hu => by
    have h := tagAt_box_port (σ := σ) w b s (n + u) (by omega)
    have e : (portTag σ (b, n + u)).2 = 2 * n + W + 2 * u + 1 := by
      unfold portTag; split_ifs with h' <;> simp only at h' ⊢ <;> omega
    rw [e] at h
    convert h using 2; omega
  have hpc : ∀ (x : Fin N) d, x.1 < Y + 2 * m → IsPort σ d → tagAt σ (.box b s :: w) x.1 = some (portTag σ d) →
      (x.1 < L ∧ tagAt σ w x.1 = some (portTag σ d) ∧ d.1 ≠ b) ∨
      (∃ t < n, d = (b, t) ∧ x.1 = L + 2 * t) ∨ (∃ u < m, d = (b, n + u) ∧ x.1 = Y + 2 * u + 1) := by
    intro x ⟨d1, d2⟩ hx hd ht
    by_cases hxL : x.1 < L
    · rw [tagAt_cons_lt σ _ w hxL] at ht
      refine Or.inl ⟨hxL, ht, fun h => hb ?_⟩
      have h1 := (tagAt_some σ w ht).1
      have e : (portTag σ (d1, d2)).1 = d1 := by unfold portTag; split_ifs <;> rfl
      rw [e] at h1
      exact (show d1 = b from h) ▸ h1
    right
    rw [htag x (by omega) hx] at ht
    by_cases hmk : markedLoc σ b (x.1 - L)
    · simp only [hmk, ↓reduceIte, Option.some.injEq, portTag] at ht
      split_ifs at ht with hlt <;> simp only [Prod.mk.injEq] at ht <;> obtain ⟨rfl, ht⟩ := ht
      · exact Or.inl ⟨d2, by omega, rfl, by omega⟩
      · simp only [IsPort] at hd
        exact Or.inr ⟨d2 - n, by omega, by simp only [Prod.mk.injEq, true_and]; omega, by omega⟩
    · simp [hmk] at ht
  -- the new ends
  have hwfit : s + n ≤ (E.map G).length := by rw [List.length_map, hEl]; exact hfit
  have hends : (o.box n m b s).ends =
      (E.map G).take s ++ (List.range m).map (fun u => (.inl (b, n + u) : OKey)) ++ (E.map G).drop (s + n) := rfl
  have hmarks : (o.box n m b s).marks = (List.range m).map (fun u => ((b, n + u), (.inl (b, n + u) : OKey))) ++
      (List.range n).map (fun t => ((b, t), G (E.getD (s + t) (.inr 0)))) ++ o.marks.map (fun d => (d.1, G d.2)) :=
    rfl
  have hloops : (o.box n m b s).loops = o.loops := rfl
  have hwin : ∀ p : OKey → Bool, (∀ d, p (.inl d) = false) →
      ((E.map G).take s ++ (List.range m).map (fun u => (.inl (b, n + u) : OKey)) ++ (E.map G).drop (s + n)).countP p =
        (E.map G).countP p := by
    intro p hp
    have h := countP_window p (E.map G) ((List.range m).map (fun u => (.inl (b, n + u) : OKey))) s n
    have h1 : (((E.map G).drop s).take n).countP p = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
      simp only [List.length_take, List.length_drop, List.length_map] at hi
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
      obtain ⟨t'', -, h2⟩ := hGinp i (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h2
      rw [h2, hp]; simp
    have h2 : ((List.range m).map (fun u => (.inl (b, n + u) : OKey))).countP p = 0 := by
      rw [List.countP_eq_zero]; simp [hp]
    omega
  refine ⟨st', k', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- len
    rw [hends, hlen']
    simp only [List.length_append, List.length_take, List.length_map, List.length_range, List.length_drop]
    omega
  · -- src_lt
    intro t ht
    rw [hlen' ] at ht
    rw [hlen, hsrc t]
    split_ifs with h1 h2
    · have := I.src_lt t (by omega); omega
    · omega
    · have := I.src_lt (t - m + n) (by omega); omega
  · -- src_un
    intro t ht
    rw [hlen'] at ht
    rw [hsrc t]
    split_ifs with h1 h2
    · rw [tagAt_cons_lt σ _ w (I.src_lt t (by omega))]; exact I.src_un t (by omega)
    · have e := tagAt_box (σ := σ) w b s (2 * n + W + 2 * (t - s)) (by rw [hK]; omega)
      simp only [show ¬ markedLoc σ b (2 * n + W + 2 * (t - s)) from by unfold markedLoc; omega, ↓reduceIte] at e
      convert e using 2; omega
    · rw [tagAt_cons_lt σ _ w (I.src_lt _ (by omega))]; exact I.src_un _ (by omega)
  · -- edge_lt
    intro e he
    rw [hlen]
    rcases hcl e he with he' | ⟨t, ht, h | h⟩ | ⟨u, hu, h⟩ | ⟨h1, h2, h3, h4⟩
    · have := I.edge_lt e he'; omega
    · subst h; constructor <;> dsimp only <;> omega
    · subst h; have := I.src_lt (s + t) (by omega); constructor <;> dsimp only <;> omega
    · subst h; constructor <;> dsimp only <;> omega
    · have l1 := markedLoc_lt σ h3; have l2 := markedLoc_lt σ h4; rw [hK] at l1 l2; omega
  · -- edge_w
    intro e he h1 h2 hu
    rcases hcl e he with he' | ⟨t, ht, h | h⟩ | ⟨u, hu', h⟩ | ⟨l1, l2, m1, m2⟩
    · have hl := I.edge_lt e he'
      obtain ⟨w1, w2⟩ := I.edge_w e he' h1 h2 hu
      exact ⟨(watched_cons_lt _ hl.1).2 w1, (watched_cons_lt _ hl.2).2 w2⟩
    · subst h; exact ⟨hWb _ (Or.inl ⟨t, ht, Or.inl rfl⟩), hWb _ (Or.inl ⟨t, ht, Or.inr rfl⟩)⟩
    · subst h
      have hl := I.src_lt (s + t) (by omega)
      exact ⟨hWb _ (Or.inl ⟨t, ht, Or.inr rfl⟩), (watched_cons_lt _ hl).2 ⟨hl, Or.inl (I.src_un _ (by omega))⟩⟩
    · subst h; exact ⟨hWb _ (Or.inr ⟨u, hu', Or.inl rfl⟩), hWb _ (Or.inr ⟨u, hu', Or.inr rfl⟩)⟩
    · exfalso
      have b1 := markedLoc_lt σ m1; have b2 := markedLoc_lt σ m2; rw [hK] at b1 b2
      rcases hu with hu | hu
      · exact hu ((hPn _ l1 (show e.1 < Y + 2 * m by omega)).2 m1)
      · exact hu ((hPn _ l2 (show e.2 < Y + 2 * m by omega)).2 m2)
  · -- rep
    intro u v hu hv
    rw [hconn u v]
    rcases hty u hu with ⟨wu, lu, ku⟩ | ⟨u', hu', pu, ku⟩
    · rcases hty v hv with ⟨wv, lv, kv⟩ | ⟨v', hv', pv, kv⟩
      · rw [I.rep _ _ wu wv, ku, kv]
        exact ⟨fun h => by rw [h], fun h => hGinj _ _ (hkne _ wu) (hkne _ wv) h⟩
      · rw [ku, kv]
        exact ⟨fun h => (hcon (π v) (by rw [pv]; omega) (π u) h.symm lu).elim,
          fun h => absurd h (hGne _ wu (n + v') (by omega))⟩
    · rcases hty v hv with ⟨wv, lv, kv⟩ | ⟨v', hv', pv, kv⟩
      · rw [ku, kv]
        exact ⟨fun h => (hcon (π u) (by rw [pu]; omega) (π v) h lv).elim,
          fun h => absurd h.symm (hGne _ wv (n + u') (by omega))⟩
      · rw [ku, kv]
        constructor
        · intro h
          have := congrArg Fin.val (hisoO (π u) (by rw [pu]; omega) (π v) h)
          rw [pu, pv] at this
          simp only [Sum.inl.injEq, Prod.mk.injEq, true_and]; omega
        · intro h
          simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h
          have : π u = π v := Fin.ext (by rw [pu, pv, show u' = v' by omega])
          rw [this]; exact EqvGen.refl _
  · -- ends
    intro t ht hN'
    rw [hlen'] at ht
    rw [hends, getD_window _ _ hwfit]
    simp only [List.length_map, List.length_range]
    by_cases h1 : t < s
    · have hs : st'.src t = st.src t := by rw [hsrc t]; simp only [h1, ↓reduceIte]
      have hl := I.src_lt t (by omega)
      rw [show (⟨st'.src t, hN'⟩ : Fin N) = ⟨st.src t, by omega⟩ from Fin.ext hs, k'old _ hl, I.ends t (by omega)]
      simp only [h1, ↓reduceIte]
      rw [hmapGetD t (by omega)]
    by_cases h2 : t < s + m
    · have hs : st'.src t = Y + 2 * (t - s) := by
        rw [hsrc t]; simp only [h1, h2, ↓reduceIte]
      rw [show (⟨st'.src t, hN'⟩ : Fin N) = ⟨Y + 2 * (t - s), by omega⟩ from Fin.ext hs,
        k'out (t - s) (by omega) _ (Or.inl rfl)]
      simp only [h1, h2, ↓reduceIte]
      simp [List.getD_eq_getElem?_getD, show t - s < m by omega]
    · have hs : st'.src t = st.src (t - m + n) := by rw [hsrc t]; simp only [h1, h2, ↓reduceIte]
      have hl := I.src_lt (t - m + n) (by omega)
      rw [show (⟨st'.src t, hN'⟩ : Fin N) = ⟨st.src (t - m + n), by omega⟩ from Fin.ext hs, k'old _ hl,
        I.ends (t - m + n) (by omega)]
      simp only [h1, h2, ↓reduceIte]
      rw [hmapGetD _ (by omega)]
  · -- marks
    intro x d hx hd ht
    rw [hlen] at hx
    rcases hpc x d hx hd ht with ⟨hxL, ht', hdb⟩ | ⟨t, htn, rfl, hxe⟩ | ⟨u, hu, rfl, hxe⟩
    · have h1 : ((List.range m).map fun u => ((b, n + u), (.inl (b, n + u) : OKey))).lookup d = none :=
        lookup_range_none _ _ m fun u _ h => hdb (by rw [← h])
      have h2 : ((List.range n).map fun t => ((b, t), G (E.getD (s + t) (.inr 0)))).lookup d = none :=
        lookup_range_none _ _ n fun u _ h => hdb (by rw [← h])
      rw [hmarks, List.lookup_append, List.lookup_append, h1, h2, lookup_map_snd, I.marks x d hxL hd ht', k'old x hxL]
      all_goals rfl
    · have h1 : ((List.range m).map fun u => ((b, n + u), (.inl (b, n + u) : OKey))).lookup (b, t) = none :=
        lookup_range_none _ _ m fun u _ h => by simp only [Prod.mk.injEq, true_and] at h; omega
      have h2 : ((List.range n).map fun t => ((b, t), G (E.getD (s + t) (.inr 0)))).lookup (b, t) =
          some (G (E.getD (s + t) (.inr 0))) :=
        lookup_range_some (fun t => (b, t)) (fun u u' h => by simpa using h) _ n htn
      rw [hmarks, List.lookup_append, List.lookup_append, h1, h2, k'in t htn x (Or.inl hxe)]
      all_goals rfl
    · have h1 : ((List.range m).map fun u => ((b, n + u), (.inl (b, n + u) : OKey))).lookup (b, n + u) =
          some (.inl (b, n + u)) :=
        lookup_range_some (fun u => (b, n + u)) (fun u u' h => by simp only [Prod.mk.injEq, true_and] at h; omega)
          _ m hu
      rw [hmarks, List.lookup_append, List.lookup_append, h1, k'out u hu x (Or.inr hxe)]
      all_goals rfl
  · -- inl_mark
    intro x hx d hk
    rcases hty x hx with ⟨wx, lx, kx⟩ | ⟨u, hu, px, kx⟩
    · rw [kx] at hk
      rcases hGc (k (π x)) with h1 | ⟨t, ht, hz, h1⟩
      · rw [h1] at hk
        obtain ⟨y, hy, hpd, hty', hky⟩ := I.inl_mark _ wx d hk
        refine ⟨y, by rw [hlen]; omega, hpd, by rw [tagAt_cons_lt σ _ w hy]; exact hty', ?_⟩
        rw [k'old y hy, hky, ← hk]; exact h1
      · rw [h1] at hk; cases hk
        refine ⟨⟨L + 2 * t, by omega⟩, by rw [hlen]; show L + 2 * t < Y + 2 * m; omega,
          show t < σ.nIn b + σ.nOut b by omega, hptin t ht, ?_⟩
        rw [k'in t ht _ (Or.inl rfl), ← hz, h1]
    · rw [kx] at hk; cases hk
      exact ⟨⟨Y + 2 * u + 1, by omega⟩, by rw [hlen]; show Y + 2 * u + 1 < Y + 2 * m; omega,
        show n + u < σ.nIn b + σ.nOut b by omega, hptout u hu, k'out u hu _ (Or.inr rfl)⟩
  · -- port_inl
    intro x d hx hd ht
    rw [hlen] at hx
    rcases hpc x d hx hd ht with ⟨hxL, ht', -⟩ | ⟨t, htn, rfl, hxe⟩ | ⟨u, hu, rfl, hxe⟩
    · rw [k'old x hxL]; exact hGl _ (I.port_inl x d hxL hd ht')
    · rw [k'in t htn x (Or.inl hxe)]; obtain ⟨t'', -, h⟩ := hGinp t htn; rw [h]; rfl
    · rw [k'out u hu x (Or.inr hxe)]; rfl
  · -- inr_lt
    intro x hx c hk
    rcases hty x hx with ⟨wx, -, kx⟩ | ⟨u, -, -, kx⟩
    · rw [kx] at hk
      rcases hGc (k (π x)) with h1 | ⟨t, -, -, h1⟩
      · rw [h1] at hk; have := I.inr_lt _ wx c hk; simp only [List.length_cons]; omega
      · rw [h1] at hk; cases hk
    · rw [kx] at hk; cases hk
  · -- inl_box
    intro x hx d hk
    simp only [boxesW, List.mem_cons]
    rcases hty x hx with ⟨wx, -, kx⟩ | ⟨u, -, -, kx⟩
    · rw [kx] at hk
      rcases hGc (k (π x)) with h1 | ⟨t, -, -, h1⟩
      · rw [h1] at hk; exact Or.inr (I.inl_box _ wx d hk)
      · rw [h1] at hk; cases hk; exact Or.inl rfl
    · rw [kx] at hk; cases hk; exact Or.inl rfl
  · -- two
    intro c
    rw [hends]
    have h := hwin (· == .inr c) (fun d => by simp)
    have h1 : (E.map G).count (.inr c) = 0 ∨ (E.map G).count (.inr c) = E.count (.inr c) := count_inr_boxKey E b s n c
    have h2 : E.count (.inr c) = 0 ∨ E.count (.inr c) = 2 := I.two c
    simp only [List.count] at h1 h2 ⊢
    omega
  · -- count
    rw [hends, hloops, hlen, hwin (fun x => x.isRight) (fun d => rfl)]
    have h1 : 2 * unmarked O P = 2 * o.loops + E.countP (fun x => x.isRight) + 2 * upc N P L := I.count
    have h2 : (E.map G).countP (fun x => x.isRight) + 2 * (List.range n).countP (fun T => decide (NewInr E s T)) =
        E.countP (fun x => x.isRight) := countP_boxKey E I.two b s n (by omega)
    have h3 := upc_box P b L (by rw [hK]; omega) (fun i h hi => by
      have := hPn ⟨L + i, h⟩ (show L ≤ L + i by omega) (show L + i < Y + 2 * m by rw [hK] at hi; omega)
      simpa only [Nat.add_sub_cancel_left] using this) _ le_rfl
    rw [show L + (boxW σ b).length = Y + 2 * m by rw [hK]; omega] at h3
    omega

/-- With no edges, the components without a marked vertex are the unmarked vertices. -/
lemma unmarked_noEdge {N : ℕ} (P : Fin N → Prop) : unmarked (oRel N [] P) P = upc N P 0 := by
  have hiso : ∀ a b : Fin N, Relation.EqvGen (oRel N [] P) a b → b = a := fun a b h =>
    eqvGen_eq_of_noEdge (fun z => ⟨fun h => by simp [oRel] at h, fun h => by simp [oRel] at h⟩) h
  unfold unmarked upc
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨Quot.mk _ x.1,
    fun y hy h => x.2.2 (hiso y x.1 (Quot.eqvGen_exact h) ▸ hy)⟩) ⟨?_, ?_⟩).symm
  · intro a c h
    exact Subtype.ext (hiso _ _ (Quot.eqvGen_exact (congrArg Subtype.val h))).symm
  · rintro ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    exact ⟨⟨x, Nat.zero_le _, fun hp => hc x hp rfl⟩, rfl⟩

/-- **The wiring run computes the invariant**: for a word with boxes whose strand graph is `st` and whose wiring run
is `o`, there are keys of the watched vertices for which `OInv` holds, for any marking `P` agreeing with the tags. -/
theorem oRun_inv (hσ : σ.Valid) {N : ℕ} (P : Fin N → Prop) : ∀ (w : List BGen) (st : GState) (o : ORun),
    (boxesW w).Nodup → (substW σ w).length ≤ N →
    (∀ x : Fin N, x.1 < (substW σ w).length → (P x ↔ (tagAt σ w x.1).isSome)) →
    gRun (substW σ w) = some st → oRun σ w = some o → ∃ k, OInv σ w N P st o k
  | [], st, o, _, _, _, hst, ho => by
    simp only [substW, gRun, Option.some.injEq] at hst
    simp only [oRun, Option.some.injEq] at ho
    subst hst ho
    have h0 : ∀ x : ℕ, ¬ x < (substW σ []).length := fun x h => by simp [substW] at h
    refine ⟨fun _ => .inr 0, rfl, fun s h => absurd h (Nat.not_lt_zero _), fun s h => absurd h (Nat.not_lt_zero _),
      fun e he => by simp at he, fun e he => by simp at he, fun u v hu _ => absurd hu.1 (h0 _),
      fun s h => absurd h (Nat.not_lt_zero _), fun x _ hx => absurd hx (h0 _), fun x hx => absurd hx.1 (h0 _),
      fun x _ hx => absurd hx (h0 _), fun x hx => absurd hx.1 (h0 _), fun x hx => absurd hx.1 (h0 _),
      fun c => Or.inl (by simp), ?_⟩
    simp only [substW, List.length_nil, List.countP_nil, mul_zero, add_zero, zero_add]
    rw [unmarked_noEdge]
  | g :: w, st, o, hnd, hN, hP, hst, ho => by
    rw [substW, gRun_append] at hst
    obtain ⟨st0, hst0, hst⟩ := Option.bind_eq_some_iff.1 hst
    simp only [oRun] at ho
    obtain ⟨o0, ho0, ho⟩ := Option.bind_eq_some_iff.1 ho
    have hlen : (substW σ (g :: w)).length = (substW σ w).length + (piece σ g).length := by
      simp only [substW, List.length_append]; omega
    have hnd0 : (boxesW w).Nodup := by
      cases g with
      | box b s => exact (List.nodup_cons.1 hnd).2
      | _ => exact hnd
    have hP0 : ∀ x : Fin N, x.1 < (substW σ w).length → (P x ↔ (tagAt σ w x.1).isSome) := fun x hx => by
      rw [hP x (by omega), tagAt_cons_lt σ g w hx]
    obtain ⟨k0, I⟩ := oRun_inv hσ P w st0 o0 hnd0 (by omega) hP0 hst0 ho0
    cases g with
    | cup i =>
      simp only [oStep] at ho
      split_ifs at ho with hi
      · cases ho
        simp only [piece, gRunFrom, List.length_nil, Nat.add_zero, Option.bind_some, gStep] at hst
        split_ifs at hst with hi'
        · cases hst
          simp only [piece, List.length_singleton] at hlen
          exact ⟨_, I.cup hi' (by omega) fun x hx => hP x (by omega)⟩
    | cap p =>
      simp only [oStep] at ho
      split_ifs at ho with hp
      · cases ho
        simp only [piece, gRunFrom, List.length_nil, Nat.add_zero, Option.bind_some, gStep] at hst
        split_ifs at hst with hp'
        · cases hst
          simp only [piece, List.length_singleton] at hlen
          exact I.cap hp' (by omega) fun x hx => hP x (by omega)
    | box b s =>
      simp only [oStep] at ho
      split_ifs at ho with hfit
      · cases ho
        obtain ⟨st', k', hrun, I'⟩ := I.box hσ (I.len ▸ hfit) (List.nodup_cons.1 hnd).1 hN hP
        rw [hrun, Option.some.injEq] at hst
        subst hst
        exact ⟨k', I'⟩

/-- Non-vacuity: a cup closed by a box that caps two strands satisfies the hypotheses of `oRun_inv`, which gives its
invariant. -/
example : ∃ st o k, OInv capBox [.box 0 0, .cup 0] (substW capBox [.box 0 0, .cup 0]).length
    (fun x => (tagAt capBox [.box 0 0, .cup 0] x.1).isSome) st o k := by
  have hv : capBox.Valid := fun _ => ⟨_, rfl, rfl⟩
  obtain ⟨st, hst⟩ : ∃ st, gRun (substW capBox [.box 0 0, .cup 0]) = some st := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, oRun capBox [.box 0 0, .cup 0] = some o := ⟨_, rfl⟩
  exact ⟨st, o, oRun_inv hv _ _ st o (by decide) le_rfl (fun _ _ => Iff.rfl) hst ho⟩

end Lightlike.TemperleyLieb
