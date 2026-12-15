import Lightlike.Engine.Eval
import Lightlike.TemperleyLieb.ReflectionQ
import Lightlike.TemperleyLieb.BandWord
import Lightlike.TemperleyLieb.CrossingRotate
import Lightlike.Diagram.BlockPass

/-!
# Bridges from engine words to the library's words

Statement card `docs/cards/string-diagram-engine.md`, (a)5 and (f).

**Why the bridge has two parts.** The engine's evaluation carries the projectors of the strands (`Word.eval`: a cup
is `jwAt · nestCup`, a word is evaluated after `projOn` of its source; this is what makes the loop and coupon rules
sound). The library's words carry no projectors on cups and caps: `evalWordQ` (numeric generators `Gen`, which have no
projector generator) and `BWord.eval` (band words). The card's literal bridge `eval a ν w = evalWordQ a a (w.toGen ν)`
is therefore false as soon as a colour is at least 2: `bridge_literal_false` evaluates a free loop of colour 2 to
`chebD 2` in the engine and to `δ²` in `evalWordQ`. The bridge is split:
* (i) `evalRaw_eq_evalWordQ`, `evalRaw_eq_bandEval`: the projector-free evaluation `Word.evalRawFrom` of an engine
  word is the evaluation of its translation (`Word.toGen`, `Word.toBand`), with no hypothesis;
* (ii) `eval_eq_evalRaw`: the engine's evaluation is the projector-free one between the projectors of the source and
  the target, for a word with no free loop (`Word.freeLoops`: a closed strand component meeting no vertex, projector or
  coupon) whose vertices are admissible and whose coupons absorb the projectors of their legs.

**Crossing senses.** `evalWordQ a c` gives every crossing the same coefficient `c` (its `X s m n` carries a position
`s`, not a sense), so `Word.toGen ν σ` translates the words whose crossings all have the sense `σ`, with `c = a` for
`pos` and `c = a⁻¹` for `neg`, and is `none` on a word with both senses. Band words carry a sense per crossing
(`BGenB.X i direct`), so `Word.toBand` translates both. Projectors (`jw`), twists and coupons have no `Gen` generator,
so `toGen` is `none` on them; `toBand` is `none` on twists and coupons.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.Engine

universe u

variable {k : Type u} [Field k] {L : Type} [DecidableEq L] {S : Sig L}

/-- The crossing coefficient of a sense: `a` for `pos`, `a⁻¹` for `neg`. -/
def Sense.coef (a : kˣ) : Sense → k
  | .pos => (a : k)
  | .neg => ((a⁻¹ : kˣ) : k)

/-- **The projector-free operator of a generator**: as `Gen.op`, with the cup `nestCup`, the coupon `D c`, and the
vertices with no admissibility guard (the channel `(x + y - e) / 2` as in the library's `Gen.eval` and `BGenB.op`;
under `Word.VertexAdm` they agree with `Gen.op`). -/
noncomputable def Gen.opRaw (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (g : Gen L S) :
    Module.End k (ModelSpace k) :=
  match g with
  | .cup ℓ => nestCup (a ^ 2) 0 (ν ℓ)
  | .coupon c => D c
  | .V x y e => Vop (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν e) / 2)
  | .W x y e => Wop (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν e) / 2)
  | g => g.op a ν D

/-- **The projector-free evaluation** of a word starting on the strands `X`. -/
noncomputable def Word.evalRawFrom (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) :
    List L → Word L S → Module.End k (ModelSpace k)
  | _, [] => 1
  | X, s :: w => Word.evalRawFrom a ν D (s.apply X) w * sh (colSum ν (X.take s.k)) (s.g.opRaw a ν D)

/-- **The translation into numeric generators** of a word on the strands `X` whose crossings all have the sense `σ`
(in the operator order of `evalWordQ`, the last slice first); `none` on a projector, a twist, a coupon or a crossing
of the other sense. -/
def Word.toGen (ν : L → ℕ) (σ : Sense) : List L → Word L S → Option (List TemperleyLieb.Gen)
  | _, [] => some []
  | X, s :: w => do
    let p := colSum ν (X.take s.k)
    let g ← match s.g with
      | .cup ℓ => some (TemperleyLieb.Gen.cup p (ν ℓ))
      | .cap ℓ => some (TemperleyLieb.Gen.cap p (ν ℓ))
      | .V x y e => some (TemperleyLieb.Gen.V p (ν x) (ν y) ((ν x + ν y - ν e) / 2))
      | .W x y e => some (TemperleyLieb.Gen.W p (ν x) (ν y) ((ν x + ν y - ν e) / 2))
      | .X ℓ m s' => if s' = σ then some (TemperleyLieb.Gen.X p (ν ℓ) (ν m)) else none
      | _ => none
    let rest ← Word.toGen ν σ (s.apply X) w
    pure (rest ++ [g])

/-- **The translation into a band word** (in the order of `BWord`, the last slice first); `none` on a twist or a
coupon. -/
def Word.toBand : Word L S → Option (BWord L)
  | [] => some []
  | s :: w => do
    let g ← match s.g with
      | .cup ℓ => some (BGenB.cup s.k ℓ)
      | .cap _ => some (BGenB.cap s.k)
      | .jw _ => some (BGenB.jw s.k)
      | .V x y _ => some (BGenB.V s.k x y)
      | .W _ _ e => some (BGenB.W s.k e)
      | .X _ _ .pos => some (BGenB.X s.k true)
      | .X _ _ .neg => some (BGenB.X s.k false)
      | _ => none
    let rest ← Word.toBand w
    pure (rest ++ [g])

/-- Mark the strand components `ids` as meeting a vertex. -/
def markComp (st : List (ℕ × Bool)) (ids : List ℕ) : List (ℕ × Bool) :=
  st.map fun p => if p.1 ∈ ids then (p.1, true) else p

/-- The run counting free loops: each strand carries its component and whether the component meets a vertex, a
projector or a coupon; a cap closing a component on itself that meets none is a free loop. `none` if a slice does
not fit. -/
def Word.loopRun : List (ℕ × Bool) → ℕ → Word L S → Option ℕ
  | _, _, [] => some 0
  | st, n, s :: w =>
    let pre := st.take s.k
    let mid := (st.drop s.k).take s.g.src.length
    let post := st.drop (s.k + s.g.src.length)
    if mid.length ≠ s.g.src.length then none else
    match s.g, mid with
    | .cup _, _ => Word.loopRun (pre ++ [(n, false), (n, false)] ++ post) (n + 1) w
    | .cap _, [(p, t₁), (q, t₂)] =>
      if p = q then (Word.loopRun (pre ++ post) n w).map (· + if t₁ then 0 else 1)
      else Word.loopRun ((pre ++ post).map fun r => if r.1 = p ∨ r.1 = q then (p, t₁ || t₂) else r) n w
    | .cap _, _ => none
    | .X _ _ _, _ => Word.loopRun (pre ++ mid.reverse ++ post) n w
    | .tw _ _, _ => Word.loopRun st n w
    | g, _ =>
      let st' := markComp (pre ++ post) (mid.map Prod.fst)
      Word.loopRun (st'.take s.k ++ g.tgt.map (fun _ => (n, true)) ++ st'.drop s.k) (n + 1) w

/-- **The number of free loops** of a word on the strands `X` (whose strands meet the projectors of the source). -/
def Word.freeLoops (X : List L) (w : Word L S) : Option ℕ := Word.loopRun (X.map fun _ => (0, true)) 1 w

/-- The labels a word reads from its source strands `X`: those of `X` and of every leg of every slice. -/
def Word.labels (X : List L) (w : Word L S) : List L := X ++ w.flatMap fun s => s.g.src ++ s.g.tgt

/-- The vertices of a word are admissible for the colours `ν`. -/
def Word.VertexAdm (ν : L → ℕ) (w : Word L S) : Prop :=
  ∀ s ∈ w, match s.g with
    | .V x y e | .W x y e => Adm (ν x) (ν y) (ν e)
    | _ => True

/-- The coupons absorb the projectors of their legs. -/
def CouponProj (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) : Prop :=
  ∀ c, projOn a ν (S.tgt c) * D c * projOn a ν (S.src c) = D c

/-- **Bridge (i), numeric generators**: the projector-free evaluation of a word is `evalWordQ` of its translation,
with the crossing coefficient of the sense `σ`. -/
theorem evalRaw_eq_evalWordQ (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (σ : Sense)
    {X : List L} {w : Word L S} {G : List TemperleyLieb.Gen} (h : Word.toGen ν σ X w = some G) :
    Word.evalRawFrom a ν D X w = evalWordQ a (σ.coef a) G := by
  induction w generalizing X G with
  | nil =>
    simp only [Word.toGen, Option.some.injEq] at h
    subst h
    simp [Word.evalRawFrom, evalWordQ]
  | cons s w ih =>
    obtain ⟨j, g⟩ := s
    -- one slice: its translated operator is the last factor of `evalWordQ`
    have step : ∀ g' : TemperleyLieb.Gen,
        sh (colSum ν (X.take j)) (g.opRaw a ν D) = g'.evalQ a (σ.coef a) →
        (∃ rest, Word.toGen ν σ ((⟨j, g⟩ : Slice L S).apply X) w = some rest ∧ rest ++ [g'] = G) →
        Word.evalRawFrom a ν D X (⟨j, g⟩ :: w) = evalWordQ a (σ.coef a) G := by
      rintro g' hg ⟨rest, hr, rfl⟩
      rw [Word.evalRawFrom, ih hr, evalWordQ, evalWordQ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, hg]
    cases g with
    | cup ℓ =>
      simp [Word.toGen, Option.bind_eq_some_iff] at h
      refine step _ ?_ h
      simp only [Gen.opRaw, TemperleyLieb.Gen.evalQ]
      rw [sh_nestCup, zero_add]
    | cap ℓ =>
      simp [Word.toGen, Option.bind_eq_some_iff] at h
      refine step _ ?_ h
      simp only [Gen.opRaw, Gen.op, TemperleyLieb.Gen.evalQ]
      rw [sh_nestCap, zero_add]
    | V x y e =>
      simp [Word.toGen, Option.bind_eq_some_iff] at h
      exact step _ rfl h
    | W x y e =>
      simp [Word.toGen, Option.bind_eq_some_iff] at h
      exact step _ rfl h
    | X ℓ m s' =>
      by_cases hs : s' = σ
      · subst hs
        simp [Word.toGen, Option.bind_eq_some_iff] at h
        refine step _ ?_ h
        simp only [Gen.opRaw, TemperleyLieb.Gen.evalQ]
        cases s' <;> exact sh_bundleX_gen a _ _ _ _
      · simp [Word.toGen, hs] at h
    | jw ℓ => simp [Word.toGen] at h
    | tw ℓ s' => simp [Word.toGen] at h
    | coupon c => simp [Word.toGen] at h

/-- A strand inside the source of a fitting slice is the corresponding source label. -/
lemma getD_of_fit {X l : List L} {j n i : ℕ} (h : (X.drop j).take n = l) (hi : i < n) (d : L) :
    X.getD (j + i) d = l.getD i d := by
  subst h
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi, List.getElem?_drop]

/-- A fitting one-strand source can be cut out and put back. -/
lemma take_one_drop_of_fit {X : List L} {j : ℕ} {ℓ : L} (h : (X.drop j).take 1 = [ℓ]) :
    X.take j ++ [ℓ] ++ X.drop (j + 1) = X := by
  rw [← h, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- **One slice as a band generator**: if a slice fits the strands `X` and translates to the band generator `g'`,
then `g'` runs from `X` to the strands after the slice, with the raw operator of the slice placed at the colour
sum of the strands to its left. -/
lemma slice_toBand [Inhabited L] (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) {X : List L}
    {s : Slice L S} (hfit : s.k + s.g.src.length ≤ X.length ∧ (X.drop s.k).take s.g.src.length = s.g.src)
    {g' : BGenB L}
    (hg : (match s.g with
      | .cup ℓ => some (BGenB.cup s.k ℓ)
      | .cap _ => some (BGenB.cap s.k)
      | .jw _ => some (BGenB.jw s.k)
      | .V x y _ => some (BGenB.V s.k x y)
      | .W _ _ e => some (BGenB.W s.k e)
      | .X _ _ .pos => some (BGenB.X s.k true)
      | .X _ _ .neg => some (BGenB.X s.k false)
      | _ => none) = some g') :
    g'.bands X = some (s.apply X) ∧
      g'.op a ν X = sh (colSum ν (X.take s.k)) (s.g.opRaw a ν D) := by
  obtain ⟨j, g⟩ := s
  obtain ⟨hk, hsrc⟩ := hfit
  have hp : strandsBelow ν X j = colSum ν (X.take j) := rfl
  cases g with
  | cup ℓ =>
    simp only [Option.some.injEq] at hg; subst hg
    simp only [Gen.src, List.length_nil, add_zero] at hk
    refine ⟨by simp [BGenB.bands, hk, Slice.apply, Gen.tgt, Gen.src], ?_⟩
    simp only [BGenB.op, Gen.opRaw, hp]; rw [sh_nestCup, zero_add]
  | cap ℓ =>
    simp only [Option.some.injEq] at hg; subst hg
    simp only [Gen.src, List.length_cons, List.length_nil] at hk hsrc
    have h0 := getD_of_fit (i := 0) hsrc (by omega) default
    simp only [add_zero, List.getD_cons_zero] at h0
    refine ⟨by simp [BGenB.bands, show j + 1 < X.length by omega, Slice.apply, Gen.tgt, Gen.src], ?_⟩
    simp only [BGenB.op, Gen.opRaw, Gen.op, hp, h0]; rw [sh_nestCap, zero_add]
  | jw ℓ =>
    simp only [Option.some.injEq] at hg; subst hg
    simp only [Gen.src, List.length_cons, List.length_nil] at hk hsrc
    have h0 := getD_of_fit (i := 0) hsrc (by omega) default
    simp only [add_zero, List.getD_cons_zero] at h0
    refine ⟨?_, ?_⟩
    · simp only [BGenB.bands, show j < X.length by omega, if_true, Slice.apply, Gen.tgt, Gen.src,
        List.length_cons, List.length_nil]
      exact congrArg some (take_one_drop_of_fit hsrc).symm
    · simp only [BGenB.op, Gen.opRaw, Gen.op, hp, h0]; rw [sh_jwAt, zero_add]
  | V x y e =>
    simp only [Option.some.injEq] at hg; subst hg
    simp only [Gen.src, List.length_cons, List.length_nil] at hk hsrc
    have h0 := getD_of_fit (i := 0) hsrc (by omega) default
    simp only [add_zero, List.getD_cons_zero] at h0
    refine ⟨by simp [BGenB.bands, show j < X.length by omega, Slice.apply, Gen.tgt, Gen.src], ?_⟩
    simp only [BGenB.op, Gen.opRaw, hp, h0]
  | W x y e =>
    simp only [Option.some.injEq] at hg; subst hg
    simp only [Gen.src, List.length_cons, List.length_nil] at hk hsrc
    have h0 := getD_of_fit (i := 0) hsrc (by omega) default
    have h1 := getD_of_fit (i := 1) hsrc (by omega) default
    simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
    refine ⟨by simp [BGenB.bands, show j + 1 < X.length by omega, Slice.apply, Gen.tgt, Gen.src], ?_⟩
    simp only [BGenB.op, Gen.opRaw, hp, h0, h1]
  | X ℓ m σ =>
    simp only [Gen.src, List.length_cons, List.length_nil] at hk hsrc
    have h0 := getD_of_fit (i := 0) hsrc (by omega) default
    have h1 := getD_of_fit (i := 1) hsrc (by omega) (X.getD j default)
    have h1' := getD_of_fit (i := 1) hsrc (by omega) default
    simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h1'
    cases σ <;> simp only [Option.some.injEq] at hg <;> subst hg <;>
      refine ⟨by simp [BGenB.bands, show j + 1 < X.length by omega, Slice.apply, Gen.tgt, Gen.src, h0, h1], ?_⟩ <;>
      simp only [BGenB.op, Gen.opRaw, Gen.op, hp, h0, h1', if_true, Bool.false_eq_true, if_false]
    · exact (sh_bundleX_gen a _ _ _ _).symm
    · rw [sh_bundleX_gen a _ _ _ _, Units.val_inv_eq_inv_val]
  | tw ℓ σ => cases σ <;> simp at hg
  | coupon c => simp at hg

/-- Bridge (i) for band words from any strands: a word typed `X → Y` translates to a band word running from `X` to
`Y`, with the same operator. -/
theorem evalRaw_eq_bandEvalFrom [Inhabited L] (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) :
    ∀ (w : Word L S) {X Y : List L} {b : BWord L}, Word.Typed w X Y → Word.toBand w = some b →
      BWord.bandsFrom X b = some Y ∧ Word.evalRawFrom a ν D X w = BWord.evalFrom a ν X b
  | [], X, Y, b, hw, h => by
    simp only [Word.toBand, Option.some.injEq] at h
    simp only [Word.Typed, Word.cod, Option.some.injEq] at hw
    subst h hw
    exact ⟨rfl, rfl⟩
  | s :: w, X, Y, b, hw, h => by
    simp only [Word.Typed, Word.cod] at hw
    split_ifs at hw with hfit
    simp only [Word.toBand, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨g', hg', rest, hrest, hb⟩ := h
    simp only [Option.pure_def, Option.some.injEq] at hb
    subst hb
    obtain ⟨hbands, hop⟩ := slice_toBand a ν D hfit hg'
    obtain ⟨ih1, ih2⟩ := evalRaw_eq_bandEvalFrom a ν D w hw hrest
    have h1 : BWord.bandsFrom X [g'] = some (s.apply X) := by simpa [BWord.bandsFrom] using hbands
    refine ⟨?_, ?_⟩
    · rw [BWord.bandsFrom_append, h1, Option.bind_some, ih1]
    · rw [BWord.evalFrom_append a ν rest h1, Word.evalRawFrom, ih2]
      congr 1
      simp [BWord.evalFrom, BWord.bandsFrom, hop]

/-- **Bridge (i), band words**: the projector-free evaluation of a closed word is `BWord.eval` of its translation. -/
theorem evalRaw_eq_bandEval [Inhabited L] (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k))
    {w : Word L S} {b : BWord L} (hw : Word.Typed w [] []) (h : Word.toBand w = some b) :
    Word.evalRawFrom a ν D [] w = BWord.eval a ν b := by
  rw [BWord.eval_eq_evalFrom]
  exact (evalRaw_eq_bandEvalFrom a ν D w hw h).2

/-! ### Bridge (ii): the projector walk

Below a projector-free word over the projectors of its source, the projector on a strand at the top is absorbed when
the strand's component meets the source, a vertex, a projector or a coupon, and otherwise equals the projector on the
other end of the strand's arc. `Walk` states this for the run state of `Word.loopRun` (each strand's component and
whether it meets one of these); each slice steps it. The engine's evaluation then equals the projector-free one with
the projectors of the strands at every level: the only projector a slice cannot pass is the one a cap leaves on its
left leg, and the walk sends it to the other end of the leg's arc, where the projectors of the next level absorb it. -/

section walk

/-- The projector on the band of the strand at position `j` of a list of colours. -/
noncomputable def jAt (a : kˣ) (c : List ℕ) (j : ℕ) : Module.End k (ModelSpace k) :=
  jwAt (a ^ 2) (c.take j).sum (c.getD j 0)

/-- The reindexing of the strands outside a slice with `m` source and `t` target strands after `p` strands. -/
def phi (p m t j : ℕ) : ℕ := if j < p then j else j - t + m

lemma getD_map_lt {α β : Type*} (f : α → β) (l : List α) {i : ℕ} (h : i < l.length) (d : β) (d' : α) :
    (l.map f).getD i d = f (l.getD i d') := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

lemma exists_getD_of_mem {α : Type*} {l : List α} {x : α} (h : x ∈ l) (d : α) :
    ∃ u < l.length, l.getD u d = x := by
  obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨u, hu, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]⟩

lemma getD_mem {α : Type*} {l : List α} {u : ℕ} (hu : u < l.length) (d : α) : l.getD u d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
  exact List.getElem_mem hu

lemma getD_mid {α : Type*} (sA sM sC : List α) (d : α) {u : ℕ} (hu : u < sM.length) :
    (sA ++ (sM ++ sC)).getD (sA.length + u) d = sM.getD u d := by
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, List.getD_append _ _ _ _ hu]

lemma getD_out {α : Type*} (f : α → α) (sA sM sT sC : List α) (d : α) {j : ℕ}
    (hj : j < sA.length ∨ sA.length + sT.length ≤ j) (hj' : j < sA.length + sT.length + sC.length) :
    (sA.map f ++ (sT ++ sC.map f)).getD j d =
      f ((sA ++ (sM ++ sC)).getD (phi sA.length sM.length sT.length j) d) := by
  unfold phi
  by_cases h : j < sA.length
  · rw [if_pos h, List.getD_append _ _ _ _ (by simpa using h), List.getD_append _ _ _ _ h,
      getD_map_lt f _ h d d]
  · rw [if_neg h, List.getD_append_right _ _ _ _ (by simp; omega), List.length_map,
      List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by omega), getD_map_lt f _ (by omega) d d,
      show j - sT.length + sM.length - sA.length - sM.length = j - sA.length - sT.length by omega]

lemma sum_split_at (A : List ℕ) {j : ℕ} (h : j < A.length) :
    A.sum = (A.take j).sum + A.getD j 0 + (A.drop (j + 1)).sum := by
  conv_lhs => rw [← List.take_append_drop j A, List.drop_eq_getElem_cons h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, add_assoc]

lemma jAt_append_left (a : kˣ) (A B : List ℕ) {j : ℕ} (h : j < A.length) :
    jAt (k := k) a (A ++ B) j = jAt a A j := by
  unfold jAt
  rw [List.take_append, Nat.sub_eq_zero_of_le h.le, List.take_zero, List.append_nil, List.getD_append _ _ _ _ h]

lemma jAt_append_right (a : kˣ) (A B : List ℕ) {j : ℕ} (h : A.length ≤ j) :
    jAt (k := k) a (A ++ B) j = sh A.sum (jAt a B (j - A.length)) := by
  unfold jAt
  rw [List.take_append, List.take_of_length_le h, List.getD_append_right _ _ _ _ h, sh_jwAt, List.sum_append,
    Nat.add_comm A.sum]

/-- A leg of a slice: the projector at the position `A.length + u`. -/
lemma jAt_mid (a : kˣ) (A M C : List ℕ) {u : ℕ} (hu : u < M.length) :
    jAt (k := k) a (A ++ (M ++ C)) (A.length + u) = sh A.sum (jAt a M u) := by
  rw [jAt_append_right a _ _ (by omega), Nat.add_sub_cancel_left, jAt_append_left a _ _ hu]

/-- **A projector outside a slice passes it** (the slice's operator `O` acting only on its strands). -/
lemma jAt_out (a : kˣ) (A M T C : List ℕ) {O : Module.End k (ModelSpace k)} (hO : IsLocal M.sum T.sum O) {j : ℕ}
    (hj : j < A.length ∨ A.length + T.length ≤ j) (B : Module.End k (ModelSpace k)) :
    jAt a (A ++ (T ++ C)) j * (sh A.sum O * B) =
      sh A.sum O * (jAt a (A ++ (M ++ C)) (phi A.length M.length T.length j) * B) := by
  unfold phi
  by_cases h : j < A.length
  · rw [if_pos h, jAt_append_left a _ _ h, jAt_append_left a _ _ h, ← mul_assoc, ← mul_assoc]
    congr 1
    unfold jAt
    have := sum_split_at A h
    exact jwAt_comm_sh (a ^ 2) (by omega) O
  · have h1 : A.length ≤ j := by omega
    have h2 : T.length ≤ j - A.length := by omega
    rw [if_neg h, jAt_append_right a A (T ++ C) h1, jAt_append_right a T C h2,
      jAt_append_right a A (M ++ C) (j := j - T.length + M.length) (by omega),
      jAt_append_right a M C (j := j - T.length + M.length - A.length) (by omega), ← mul_assoc, ← mul_assoc,
      ← sh_mul, ← sh_mul, hO,
      show j - T.length + M.length - A.length - M.length = j - A.length - T.length by omega]

omit [DecidableEq L] in
/-- The projectors of `A ++ (T ++ B)` absorb those of `T` placed after `A`, on the right. -/
lemma projOn_mul_sh_projOn (a : kˣ) (ν : L → ℕ) (hlev : ∀ ℓ, Level a (ν ℓ)) (A T B : List L) :
    projOn (k := k) a ν (A ++ (T ++ B)) * sh (colSum ν A) (projOn a ν T) = projOn a ν (A ++ (T ++ B)) := by
  rw [projOn_append a ν A, projOn_append a ν T, mul_assoc, projOn_local a ν A, ← mul_assoc, ← sh_mul, mul_assoc,
    projOn_idem a ν hlev T]

omit [DecidableEq L] in
/-- The same on the left. -/
lemma sh_projOn_mul_projOn (a : kˣ) (ν : L → ℕ) (hlev : ∀ ℓ, Level a (ν ℓ)) (A T B : List L) :
    sh (colSum ν A) (projOn (k := k) a ν T) * projOn a ν (A ++ (T ++ B)) = projOn a ν (A ++ (T ++ B)) := by
  rw [projOn_append a ν A, projOn_append a ν T, ← mul_assoc, ← sh_mul, ← mul_assoc, projOn_local a ν T, mul_assoc,
    projOn_idem a ν hlev T]

omit [DecidableEq L] in
lemma split_at (X : List L) {j : ℕ} (h : j < X.length) : X = X.take j ++ ([X[j]] ++ X.drop (j + 1)) := by
  conv_lhs => rw [← List.take_append_drop j X, List.drop_eq_getElem_cons h]
  rfl

omit [DecidableEq L] in
lemma jAt_eq_sh (a : kˣ) (ν : L → ℕ) (X : List L) {j : ℕ} (h : j < X.length) :
    jAt (k := k) a (X.map ν) j = sh (colSum ν (X.take j)) (projOn a ν [X[j]]) := by
  rw [projOn_single, sh_jwAt, Nat.zero_add]
  unfold jAt colSum
  simp [List.getD_eq_getElem?_getD, h]

omit [DecidableEq L] in
/-- **The projectors of the strands absorb the projector of one of them**, on the right. -/
lemma projOn_mul_jAt (a : kˣ) (ν : L → ℕ) (hlev : ∀ ℓ, Level a (ν ℓ)) (X : List L) {j : ℕ} (h : j < X.length) :
    projOn (k := k) a ν X * jAt a (X.map ν) j = projOn a ν X := by
  have e := projOn_mul_sh_projOn (k := k) a ν hlev (X.take j) [X[j]] (X.drop (j + 1))
  rw [← split_at X h] at e
  rw [jAt_eq_sh a ν X h, e]

omit [DecidableEq L] in
/-- The same on the left. -/
lemma jAt_mul_projOn (a : kˣ) (ν : L → ℕ) (hlev : ∀ ℓ, Level a (ν ℓ)) (X : List L) {j : ℕ} (h : j < X.length) :
    jAt (k := k) a (X.map ν) j * projOn a ν X = projOn a ν X := by
  have e := sh_projOn_mul_projOn (k := k) a ν hlev (X.take j) [X[j]] (X.drop (j + 1))
  rw [← split_at X h] at e
  rw [jAt_eq_sh a ν X h, e]

omit [DecidableEq L] in
/-- **Outside projectors pass a slice into the projectors of the next level**: between the projectors of the strands
before and after, a local operator `O` sees only the projectors of its own source. -/
lemma out_split (a : kˣ) (ν : L → ℕ) (hlev : ∀ ℓ, Level a (ν ℓ)) (A B M T : List L)
    {O : Module.End k (ModelSpace k)} (hO : IsLocal (colSum ν M) (colSum ν T) O) :
    projOn a ν (A ++ (T ++ B)) * (sh (colSum ν A) O * projOn a ν (A ++ (M ++ B))) =
      projOn a ν (A ++ (T ++ B)) * sh (colSum ν A) (O * projOn a ν M) := by
  have h1 : ∀ Y R, projOn a ν A * (sh (colSum ν A) Y * R) = sh (colSum ν A) Y * (projOn a ν A * R) := by
    intro Y R; rw [← mul_assoc, projOn_local a ν A Y, mul_assoc]
  have h2 : ∀ R, sh (colSum ν A) (projOn a ν T) * (sh (colSum ν A) (sh (colSum ν T) (projOn a ν B)) * R) =
      sh (colSum ν A) (sh (colSum ν T) (projOn a ν B)) * (sh (colSum ν A) (projOn a ν T) * R) := by
    intro R
    have e : sh (colSum ν A) (projOn a ν T) * sh (colSum ν A) (sh (colSum ν T) (projOn (k := k) a ν B)) =
        sh (colSum ν A) (sh (colSum ν T) (projOn a ν B)) * sh (colSum ν A) (projOn a ν T) := by
      rw [← sh_mul, ← sh_mul, projOn_local a ν T]
    rw [← mul_assoc (sh (colSum ν A) (projOn a ν T)), e, mul_assoc]
  have h3 : ∀ R, sh (colSum ν A) (sh (colSum ν T) (projOn (k := k) a ν B)) *
      (sh (colSum ν A) (sh (colSum ν T) (projOn a ν B)) * R) = sh (colSum ν A) (sh (colSum ν T) (projOn a ν B)) * R := by
    intro R; rw [← mul_assoc, ← sh_mul, ← sh_mul, projOn_idem a ν hlev B]
  have h4 : sh (colSum ν A) O * (sh (colSum ν A) (sh (colSum ν M) (projOn a ν B) * projOn a ν M) * projOn a ν A) =
      sh (colSum ν A) (sh (colSum ν T) (projOn a ν B)) * (sh (colSum ν A) O * (sh (colSum ν A) (projOn a ν M) *
        projOn a ν A)) := by
    rw [← mul_assoc, ← sh_mul, ← mul_assoc O, hO]
    simp only [sh_mul, mul_assoc]
  rw [projOn_append a ν A (M ++ B), projOn_append a ν M, h4, projOn_append a ν A (T ++ B), projOn_append a ν T]
  have h0 : ∀ Y, projOn a ν A * sh (colSum ν A) Y = sh (colSum ν A) Y * projOn a ν A := projOn_local a ν A
  simp only [sh_mul, mul_assoc, h1, h0, projOn_idem a ν hlev A]
  simp only [h2, h3]

omit [DecidableEq L] in
/-- The projectors of the next level absorb those of a slice's target. -/
lemma absorbT (a : kˣ) (ν : L → ℕ) (hlev : ∀ ℓ, Level a (ν ℓ)) (A B T : List L) (Z : Module.End k (ModelSpace k)) :
    projOn a ν (A ++ (T ++ B)) * sh (colSum ν A) (projOn a ν T * Z) = projOn a ν (A ++ (T ++ B)) * sh (colSum ν A) Z := by
  rw [sh_mul, ← mul_assoc, projOn_mul_sh_projOn a ν hlev]

omit [DecidableEq L] in
/-- The raw operator of a generator acts only on its strands (at an admissible vertex). -/
lemma Gen.opRaw_local (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (hloc : CouponLocal ν D)
    (g : Gen L S) (hV : ∀ x y e, (g = .V x y e ∨ g = .W x y e) → Adm (ν x) (ν y) (ν e)) :
    IsLocal (colSum ν g.src) (colSum ν g.tgt) (g.opRaw a ν D) := by
  cases g with
  | cup ℓ =>
    intro Y
    simp only [Gen.src, Gen.tgt, Gen.opRaw, colSum, List.map, List.sum_cons, List.sum_nil, add_zero]
    rw [nestCup_comm_sh (a ^ 2) (s := 0) (l := 0) le_rfl Y, show 0 + 2 * ν ℓ = ν ℓ + ν ℓ by ring]
  | coupon c => exact hloc c
  | V x y e =>
    have h := Gen.op_local a ν D hloc (.V x y e)
    simp only [Gen.op, if_pos (hV x y e (Or.inl rfl))] at h
    exact h
  | W x y e =>
    have h := Gen.op_local a ν D hloc (.W x y e)
    simp only [Gen.op, if_pos (hV x y e (Or.inr rfl))] at h
    exact h
  | cap ℓ => exact Gen.op_local a ν D hloc _
  | jw ℓ => exact Gen.op_local a ν D hloc _
  | X ℓ m s => exact Gen.op_local a ν D hloc _
  | tw ℓ s => exact Gen.op_local a ν D hloc _

omit [DecidableEq L] in
/-- **Between projectors, the engine's operator of a generator is the raw one.** -/
lemma Gen.op_mul_projOn (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (hlev : ∀ ℓ, Level a (ν ℓ))
    (g : Gen L S) (hV : ∀ x y e, (g = .V x y e ∨ g = .W x y e) → Adm (ν x) (ν y) (ν e)) :
    g.op a ν D * projOn a ν g.src = projOn a ν g.tgt * (g.opRaw a ν D * projOn a ν g.src) := by
  cases g with
  | cup ℓ =>
    rw [← Gen.op_absorb a ν D hlev (.cup ℓ)]
    simp only [Gen.op, Gen.opRaw, Gen.src, Gen.tgt, projOn_pair, projOn, mul_one]
    rw [mul_assoc, mul_assoc, ← mul_assoc (jwAt _ 0 _) (jwAt _ 0 _), jwAt_idem_of_level (hlev ℓ)]
  | coupon c =>
    rw [← Gen.op_absorb a ν D hlev (.coupon c)]
    simp only [Gen.op, Gen.opRaw, Gen.src, Gen.tgt]
    rw [mul_assoc (projOn a ν (S.tgt c) * D c), projOn_idem a ν hlev, ← mul_assoc (projOn a ν (S.tgt c)),
      ← mul_assoc (projOn a ν (S.tgt c)), projOn_idem a ν hlev, mul_assoc]
  | V x y e =>
    rw [← Gen.op_absorb a ν D hlev (.V x y e)]
    simp only [Gen.op, Gen.opRaw, if_pos (hV x y e (Or.inl rfl))]
  | W x y e =>
    rw [← Gen.op_absorb a ν D hlev (.W x y e)]
    simp only [Gen.op, Gen.opRaw, if_pos (hV x y e (Or.inr rfl))]
  | cap ℓ => exact (Gen.op_absorb a ν D hlev _).symm
  | jw ℓ => exact (Gen.op_absorb a ν D hlev _).symm
  | X ℓ m s => exact (Gen.op_absorb a ν D hlev _).symm
  | tw ℓ s => exact (Gen.op_absorb a ν D hlev _).symm

omit [DecidableEq L] in
/-- **One slice of bridge (ii)**: below the projectors of its source, the engine's slice is the projectors of the next
level after the raw slice over the projectors of its own source. -/
lemma step_eval (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (hlev : ∀ ℓ, Level a (ν ℓ))
    (hloc : CouponLocal ν D) (A C : List L) (g : Gen L S)
    (hV : ∀ x y e, (g = .V x y e ∨ g = .W x y e) → Adm (ν x) (ν y) (ν e)) (B : Module.End k (ModelSpace k)) :
    sh (colSum ν A) (g.op a ν D) * (projOn a ν (A ++ (g.src ++ C)) * B) =
      projOn a ν (A ++ (g.tgt ++ C)) * (sh (colSum ν A) (g.opRaw a ν D * projOn a ν g.src) * B) := by
  rw [← mul_assoc, ← absorb_split D hloc hlev A C g, out_split a ν hlev A C g.src g.tgt (Gen.op_local a ν D hloc g),
    Gen.op_mul_projOn a ν D hlev g hV, absorbT a ν hlev, mul_assoc]

/-- **The walk invariant** of an operator `B` below strands of colours `c` in the run state `st` (component, and
whether it meets the source, a vertex, a projector or a coupon) with fresh components from `n`: the projector on a
marked strand is absorbed, the projector on an unmarked strand equals the projector on any strand of its component
and the component has another strand. -/
structure Walk (a : kˣ) (c : List ℕ) (st : List (ℕ × Bool)) (n : ℕ) (B : Module.End k (ModelSpace k)) : Prop where
  len : st.length = c.length
  tru : ∀ j < c.length, (st.getD j (0, true)).2 = true → jAt a c j * B = B
  fal : ∀ j < c.length, ∀ i < c.length, (st.getD j (0, true)).2 = false →
    (st.getD i (0, true)).1 = (st.getD j (0, true)).1 → jAt a c j * B = jAt a c i * B
  pair : ∀ j < c.length, (st.getD j (0, true)).2 = false →
    ∃ i < c.length, i ≠ j ∧ (st.getD i (0, true)).1 = (st.getD j (0, true)).1
  cons : ∀ x ∈ st, ∀ y ∈ st, x.1 = y.1 → x.2 = y.2
  fresh : ∀ x ∈ st, x.1 < n

lemma phi_out {p m t len j : ℕ} (hj : j < p ∨ p + t ≤ j) (hl : j < p + t + len) :
    phi p m t j < p + m + len ∧ (phi p m t j < p ∨ p + m ≤ phi p m t j) := by
  unfold phi; split_ifs <;> omega

lemma phi_inv {p m t len i : ℕ} (hi : i < p ∨ p + m ≤ i) (hl : i < p + m + len) :
    ∃ j < p + t + len, (j < p ∨ p + t ≤ j) ∧ phi p m t j = i :=
  ⟨if i < p then i else i - m + t, by split_ifs <;> omega, by split_ifs <;> omega, by unfold phi; split_ifs <;> omega⟩

lemma phi_inj {p m t j₁ j₂ : ℕ} (h₁ : j₁ < p ∨ p + t ≤ j₁) (h₂ : j₂ < p ∨ p + t ≤ j₂)
    (h : phi p m t j₁ = phi p m t j₂) : j₁ = j₂ := by
  unfold phi at h; split_ifs at h <;> omega

/-- The marking of the components `ids` (the map of `markComp`). -/
def markOne (ids : List ℕ) (x : ℕ × Bool) : ℕ × Bool := if x.1 ∈ ids then (x.1, true) else x

lemma markOne_fst (ids : List ℕ) (x : ℕ × Bool) : (markOne ids x).1 = x.1 := by
  unfold markOne; split_ifs <;> rfl

lemma markOne_snd (ids : List ℕ) (x : ℕ × Bool) : (markOne ids x).2 = (x.2 || decide (x.1 ∈ ids)) := by
  unfold markOne; split_ifs with h <;> simp [h]

lemma mem_out {α : Type*} {f : α → α} {sA sT sC : List α} {x : α} (h : x ∈ sA.map f ++ (sT ++ sC.map f)) :
    x ∈ sT ∨ ∃ y ∈ sA ++ sC, x = f y := by
  simp only [List.mem_append, List.mem_map] at h
  rcases h with ⟨y, hy, rfl⟩ | h | ⟨y, hy, rfl⟩
  · exact Or.inr ⟨y, List.mem_append_left _ hy, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨y, List.mem_append_right _ hy, rfl⟩

lemma mem_of_sub {α : Type*} {sA sM sC : List α} {x : α} (h : x ∈ sA ++ sC) : x ∈ sA ++ (sM ++ sC) := by
  simp only [List.mem_append] at h ⊢; tauto

/-- Reading a run state outside a slice and on its legs. -/
lemma read_out {α : Type*} (f : α → α) {A M T C : List ℕ} {sA sM sT sC : List α} (d : α)
    (hA : sA.length = A.length) (hM : sM.length = M.length) (hT : sT.length = T.length) {j : ℕ}
    (hj : j < (A ++ (T ++ C)).length) (hC : sC.length = C.length) (hout : j < A.length ∨ A.length + T.length ≤ j) :
    (sA.map f ++ (sT ++ sC.map f)).getD j d = f ((sA ++ (sM ++ sC)).getD (phi A.length M.length T.length j) d) := by
  rw [← hA, ← hM, ← hT]
  exact getD_out f sA sM sT sC d (by rwa [hA, hT]) (by simp at hj; omega)

lemma read_leg {α : Type*} (f : α → α) (sA sT sC : List α) (d : α) {u : ℕ} (hu : u < sT.length) :
    (sA.map f ++ (sT ++ sC.map f)).getD (sA.length + u) d = sT.getD u d := by
  have := getD_mid (sA.map f) sT (sC.map f) d hu
  rwa [List.length_map] at this

/-- **A slice that absorbs projectors** (a projector, a vertex or a coupon): its source components get marked, its
target strands form a fresh marked component. -/
theorem Walk.absorb (a : kˣ) {A M T C : List ℕ} {sA sM sT sC : List (ℕ × Bool)} {n : ℕ}
    {O B : Module.End k (ModelSpace k)} (hW : Walk a (A ++ (M ++ C)) (sA ++ (sM ++ sC)) n B)
    (hA : sA.length = A.length) (hM : sM.length = M.length) (hT : sT.length = T.length)
    (hsT : ∀ x ∈ sT, x = (n, true)) (hO : IsLocal M.sum T.sum O)
    (hR : ∀ u < M.length, O * jAt a M u = O) (hL : ∀ u < T.length, jAt a T u * O = O) :
    Walk a (A ++ (T ++ C)) (sA.map (markOne (sM.map Prod.fst)) ++ (sT ++ sC.map (markOne (sM.map Prod.fst))))
      (n + 1) (sh A.sum O * B) := by
  obtain ⟨hlen, htru, hfal, hpair, hcons, hfresh⟩ := hW
  have hC : sC.length = C.length := by simp at hlen; omega
  set ids := sM.map Prod.fst
  -- a marked old strand: its projector is absorbed by the slice
  have hmark : ∀ i < (A ++ (M ++ C)).length, ((sA ++ (sM ++ sC)).getD i (0, true)).1 ∈ ids →
      sh A.sum O * (jAt a (A ++ (M ++ C)) i * B) = sh A.sum O * B := by
    intro i hi hid
    obtain ⟨y, hy, hy1⟩ := List.mem_map.mp hid
    obtain ⟨u, hu, rfl⟩ := exists_getD_of_mem hy (0, true)
    have hu' : (sA ++ (sM ++ sC)).getD (A.length + u) (0, true) = sM.getD u (0, true) := by
      rw [← hA]; exact getD_mid sA sM sC _ hu
    by_cases hx : ((sA ++ (sM ++ sC)).getD i (0, true)).2 = true
    · rw [htru i hi hx]
    · rw [hfal i hi (A.length + u) (by simp; omega) (by simpa using hx) (by rw [hu', hy1]),
        jAt_mid a A M C (by omega), ← mul_assoc, ← sh_mul, hR u (by omega)]
  refine ⟨by simp [hA, hT, hC], ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj hfj
    by_cases hleg : A.length ≤ j ∧ j < A.length + T.length
    · obtain ⟨u, rfl⟩ : ∃ u, j = A.length + u := ⟨j - A.length, by omega⟩
      rw [jAt_mid a A T C (by omega), ← mul_assoc, ← sh_mul, hL u (by omega)]
    · have hout : j < A.length ∨ A.length + T.length ≤ j := by omega
      have hi := phi_out (m := M.length) (len := C.length) hout (by simp at hj; omega)
      rw [read_out _ (0, true) hA hM hT hj hC hout, markOne_snd] at hfj
      rw [jAt_out a A M T C hO hout B]
      by_cases hx : ((sA ++ (sM ++ sC)).getD (phi A.length M.length T.length j) (0, true)).2 = true
      · rw [htru _ (by simp; omega) hx]
      · simp only [hx, Bool.false_or, decide_eq_true_eq] at hfj
        exact hmark _ (by simp; omega) hfj
  · intro j hj i hi hfj hid
    have hout : ∀ j < (A ++ (T ++ C)).length, ((sA.map (markOne ids) ++ (sT ++ sC.map (markOne ids))).getD j
        (0, true)).1 < n → j < A.length ∨ A.length + T.length ≤ j := by
      intro j hj hlt
      by_contra hleg
      obtain ⟨u, rfl⟩ : ∃ u, j = A.length + u := ⟨j - A.length, by omega⟩
      rw [← hA, read_leg _ sA sT sC _ (by omega), hsT _ (getD_mem (by omega) _)] at hlt
      exact lt_irrefl _ hlt
    have hfresh' : ∀ j < (A ++ (T ++ C)).length, (j < A.length ∨ A.length + T.length ≤ j) →
        ((sA.map (markOne ids) ++ (sT ++ sC.map (markOne ids))).getD j (0, true)).1 < n := by
      intro j hj ho
      have hp := phi_out (m := M.length) (len := C.length) ho (by simp at hj; omega)
      rw [read_out _ (0, true) hA hM hT hj hC ho, markOne_fst]
      exact hfresh _ (getD_mem (by simp; omega) _)
    have hlegf : ∀ j < (A ++ (T ++ C)).length, ¬ (j < A.length ∨ A.length + T.length ≤ j) →
        ((sA.map (markOne ids) ++ (sT ++ sC.map (markOne ids))).getD j (0, true)) = (n, true) := by
      intro j hj ho
      obtain ⟨u, rfl⟩ : ∃ u, j = A.length + u := ⟨j - A.length, by omega⟩
      rw [← hA, read_leg _ sA sT sC _ (by omega)]
      exact hsT _ (getD_mem (by omega) _)
    have hoj : j < A.length ∨ A.length + T.length ≤ j := by
      by_contra ho; rw [hlegf j hj ho] at hfj; exact Bool.noConfusion hfj
    have hoi : i < A.length ∨ A.length + T.length ≤ i := by
      by_contra ho
      have := hfresh' j hj hoj
      rw [← hid, hlegf i hi ho] at this; exact lt_irrefl _ this
    rw [read_out _ (0, true) hA hM hT hj hC hoj, markOne_snd] at hfj
    rw [read_out _ (0, true) hA hM hT hi hC hoi, read_out _ (0, true) hA hM hT hj hC hoj, markOne_fst,
      markOne_fst] at hid
    have hpj := phi_out (m := M.length) (len := C.length) hoj (by simp at hj; omega)
    have hpi := phi_out (m := M.length) (len := C.length) hoi (by simp at hi; omega)
    simp only [Bool.or_eq_false_iff] at hfj
    rw [jAt_out a A M T C hO hoj B, jAt_out a A M T C hO hoi B,
      hfal _ (by simp; omega) _ (by simp; omega) hfj.1 hid]
  · intro j hj hfj
    have hoj : j < A.length ∨ A.length + T.length ≤ j := by
      by_contra ho
      obtain ⟨u, rfl⟩ : ∃ u, j = A.length + u := ⟨j - A.length, by omega⟩
      rw [← hA, read_leg _ sA sT sC _ (by omega), hsT _ (getD_mem (by omega) _)] at hfj
      exact Bool.noConfusion hfj
    have hpj := phi_out (m := M.length) (len := C.length) hoj (by simp at hj; omega)
    rw [read_out _ (0, true) hA hM hT hj hC hoj, markOne_snd, Bool.or_eq_false_iff] at hfj
    obtain ⟨i₀, hi₀, hne, hid⟩ := hpair _ (by simp; omega) hfj.1
    have hoi₀ : i₀ < A.length ∨ A.length + M.length ≤ i₀ := by
      by_contra ho
      obtain ⟨u, rfl⟩ : ∃ u, i₀ = A.length + u := ⟨i₀ - A.length, by omega⟩
      rw [← hA, getD_mid sA sM sC _ (by omega)] at hid
      have : ((sA ++ (sM ++ sC)).getD (phi A.length M.length T.length j) (0, true)).1 ∈ ids :=
        hid ▸ List.mem_map_of_mem (getD_mem (by omega) _)
      simp [this] at hfj
    obtain ⟨j₀, hj₀, hoj₀, hφ⟩ := phi_inv (t := T.length) hoi₀ (by simp at hi₀; omega)
    refine ⟨j₀, by simp; omega, fun h => hne (by rw [← hφ, h]), ?_⟩
    rw [read_out _ (0, true) hA hM hT (by simp; omega) hC hoj₀, read_out _ (0, true) hA hM hT hj hC hoj, markOne_fst,
      markOne_fst, hφ, hid]
  · intro x hx y hy hxy
    rcases mem_out hx with hx | ⟨x₀, hx₀, rfl⟩ <;> rcases mem_out hy with hy | ⟨y₀, hy₀, rfl⟩
    · rw [hsT x hx, hsT y hy]
    · rw [hsT x hx, markOne_fst] at hxy
      exact absurd (hxy ▸ hfresh y₀ (mem_of_sub hy₀)) (lt_irrefl _)
    · rw [hsT y hy, markOne_fst] at hxy
      exact absurd (hxy ▸ hfresh x₀ (mem_of_sub hx₀)) (lt_irrefl _)
    · rw [markOne_fst, markOne_fst] at hxy
      rw [markOne_snd, markOne_snd, hxy, hcons x₀ (mem_of_sub hx₀) y₀ (mem_of_sub hy₀) hxy]
  · intro x hx
    rcases mem_out hx with hx | ⟨x₀, hx₀, rfl⟩
    · rw [hsT x hx]; exact Nat.lt_succ_self n
    · rw [markOne_fst]; exact Nat.lt_succ_of_lt (hfresh x₀ (mem_of_sub hx₀))

/-- **A cup**: its two legs form a fresh unmarked component, and their projectors agree below it. -/
theorem Walk.cup (a : kˣ) {A T C : List ℕ} {sA sT sC : List (ℕ × Bool)} {n : ℕ}
    {O B : Module.End k (ModelSpace k)} (hW : Walk a (A ++ ([] ++ C)) (sA ++ ([] ++ sC)) n B)
    (hA : sA.length = A.length) (hT : sT.length = T.length) (h2 : 2 ≤ T.length)
    (hsT : ∀ x ∈ sT, x = (n, false)) (hO : IsLocal ([] : List ℕ).sum T.sum O)
    (hS : ∀ u < T.length, ∀ u' < T.length, jAt a T u * O = jAt a T u' * O) :
    Walk a (A ++ (T ++ C)) (sA.map id ++ (sT ++ sC.map id)) (n + 1) (sh A.sum O * B) := by
  obtain ⟨hlen, htru, hfal, hpair, hcons, hfresh⟩ := hW
  have hC : sC.length = C.length := by simp at hlen; omega
  have hM : ([] : List (ℕ × Bool)).length = ([] : List ℕ).length := rfl
  have hleg : ∀ j < (A ++ (T ++ C)).length, ¬ (j < A.length ∨ A.length + T.length ≤ j) →
      (sA.map id ++ (sT ++ sC.map id)).getD j (0, true) = (n, false) := by
    intro j hj ho
    obtain ⟨u, rfl⟩ : ∃ u, j = A.length + u := ⟨j - A.length, by omega⟩
    rw [← hA, read_leg _ sA sT sC _ (by omega)]
    exact hsT _ (getD_mem (by omega) _)
  have hold : ∀ j < (A ++ (T ++ C)).length, (j < A.length ∨ A.length + T.length ≤ j) →
      phi A.length 0 T.length j < (A ++ ([] ++ C)).length ∧
      ((sA.map id ++ (sT ++ sC.map id)).getD j (0, true)) =
        (sA ++ ([] ++ sC)).getD (phi A.length 0 T.length j) (0, true) ∧
      ((sA ++ ([] ++ sC)).getD (phi A.length 0 T.length j) (0, true)).1 < n := by
    intro j hj ho
    have hp := phi_out (m := 0) (len := C.length) ho (by simp at hj; omega)
    have hp' : phi A.length 0 T.length j < (A ++ ([] ++ C)).length := by simp; omega
    exact ⟨hp', read_out id (M := []) (0, true) hA hM hT hj hC ho, hfresh _ (getD_mem (by rw [hlen]; exact hp') _)⟩
  refine ⟨by simp [hA, hT, hC], ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj hfj
    by_cases ho : j < A.length ∨ A.length + T.length ≤ j
    · obtain ⟨hp, hr, -⟩ := hold j hj ho
      rw [hr] at hfj
      rw [jAt_out a A [] T C hO ho B, htru _ hp hfj]
    · rw [hleg j hj ho] at hfj; exact Bool.noConfusion hfj
  · intro j hj i hi hfj hid
    by_cases ho : j < A.length ∨ A.length + T.length ≤ j
    · obtain ⟨hp, hr, hlt⟩ := hold j hj ho
      have hoi : i < A.length ∨ A.length + T.length ≤ i := by
        by_contra hoi; rw [hleg i hi hoi, hr] at hid; rw [← hid] at hlt; exact lt_irrefl _ hlt
      obtain ⟨hpi, hri, -⟩ := hold i hi hoi
      rw [hr] at hfj; rw [hr, hri] at hid
      rw [jAt_out a A [] T C hO ho B, jAt_out a A [] T C hO hoi B, hfal _ hp _ hpi hfj hid]
    · have hoi : ¬ (i < A.length ∨ A.length + T.length ≤ i) := by
        intro hoi
        obtain ⟨-, hri, hlt⟩ := hold i hi hoi
        rw [hleg j hj ho, hri] at hid; rw [hid] at hlt; exact lt_irrefl _ hlt
      obtain ⟨u, rfl⟩ : ∃ u, j = A.length + u := ⟨j - A.length, by omega⟩
      obtain ⟨u', rfl⟩ : ∃ u', i = A.length + u' := ⟨i - A.length, by omega⟩
      rw [jAt_mid a A T C (by omega), jAt_mid a A T C (by omega), ← mul_assoc, ← mul_assoc, ← sh_mul, ← sh_mul,
        hS u (by omega) u' (by omega)]
  · intro j hj hfj
    by_cases ho : j < A.length ∨ A.length + T.length ≤ j
    · obtain ⟨hp, hr, -⟩ := hold j hj ho
      rw [hr] at hfj ⊢
      obtain ⟨i₀, hi₀, hne, hid⟩ := hpair _ hp hfj
      obtain ⟨j₀, hj₀, hoj₀, hφ⟩ := phi_inv (m := 0) (t := T.length) (len := C.length)
        (show i₀ < A.length ∨ A.length + 0 ≤ i₀ by omega) (by simp at hi₀; omega)
      refine ⟨j₀, by simp; omega, fun h => hne (by rw [← hφ, h]), ?_⟩
      rw [(hold j₀ (by simp; omega) hoj₀).2.1, hφ, hid]
    · obtain ⟨u, rfl⟩ : ∃ u, j = A.length + u := ⟨j - A.length, by omega⟩
      refine ⟨A.length + (if u = 0 then 1 else 0), by simp; split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
      rw [hleg _ (by simp; split_ifs <;> omega) (by split_ifs <;> omega), hleg _ hj ho]
  · intro x hx y hy hxy
    rcases mem_out hx with hx | ⟨x₀, hx₀, rfl⟩ <;> rcases mem_out hy with hy | ⟨y₀, hy₀, rfl⟩
    · rw [hsT x hx, hsT y hy]
    · rw [hsT x hx] at hxy
      exact absurd (hxy ▸ hfresh y₀ (mem_of_sub hy₀)) (lt_irrefl _)
    · rw [hsT y hy] at hxy
      exact absurd (hxy ▸ hfresh x₀ (mem_of_sub hx₀)) (lt_irrefl _)
    · exact hcons x₀ (mem_of_sub hx₀) y₀ (mem_of_sub hy₀) hxy
  · intro x hx
    rcases mem_out hx with hx | ⟨x₀, hx₀, rfl⟩
    · rw [hsT x hx]; exact Nat.lt_succ_self n
    · exact Nat.lt_succ_of_lt (hfresh x₀ (mem_of_sub hx₀))

/-- **A crossing or a twist**: a slice permuting its strands by an involution `π`, each projector passing it. -/
theorem Walk.perm (a : kˣ) {A M T C : List ℕ} {sA sM sT sC : List (ℕ × Bool)} {n : ℕ}
    {O B : Module.End k (ModelSpace k)} (hW : Walk a (A ++ (M ++ C)) (sA ++ (sM ++ sC)) n B)
    (hA : sA.length = A.length) (hM : sM.length = M.length) (hT : T.length = M.length) (hsT : sT.length = sM.length)
    (π : ℕ → ℕ) (hπ : ∀ u < M.length, π u < M.length ∧ π (π u) = u)
    (hsπ : ∀ u < M.length, sT.getD u (0, true) = sM.getD (π u) (0, true)) (hmem : ∀ x ∈ sT, x ∈ sM)
    (hO : IsLocal M.sum T.sum O) (hP : ∀ u < M.length, jAt a T u * O = O * jAt a M (π u)) :
    Walk a (A ++ (T ++ C)) (sA ++ (sT ++ sC)) n (sh A.sum O * B) := by
  obtain ⟨hlen, htru, hfal, hpair, hcons, hfresh⟩ := hW
  have hC : sC.length = C.length := by simp at hlen; omega
  -- the position map
  let Φ : ℕ → ℕ := fun j => if A.length ≤ j ∧ j < A.length + M.length then A.length + π (j - A.length) else j
  have hΦ : ∀ j < (A ++ (T ++ C)).length, Φ j < (A ++ (M ++ C)).length ∧ Φ (Φ j) = j ∧
      (sA ++ (sT ++ sC)).getD j (0, true) = (sA ++ (sM ++ sC)).getD (Φ j) (0, true) ∧
      jAt a (A ++ (T ++ C)) j * (sh A.sum O * B) = sh A.sum O * (jAt a (A ++ (M ++ C)) (Φ j) * B) := by
    intro j hj
    simp only [List.length_append] at hj
    by_cases hl : A.length ≤ j ∧ j < A.length + M.length
    · obtain ⟨u, rfl⟩ : ∃ u, j = A.length + u := ⟨j - A.length, by omega⟩
      have hu : u < M.length := by omega
      obtain ⟨h1, h2⟩ := hπ u hu
      simp only [Φ, if_pos hl, Nat.add_sub_cancel_left, if_pos (show A.length ≤ A.length + π u ∧
        A.length + π u < A.length + M.length by omega), h2]
      refine ⟨by simp; omega, rfl, ?_, ?_⟩
      · rw [← hA, getD_mid sA sT sC _ (by omega), getD_mid sA sM sC _ (by omega), hsπ u hu]
      · rw [jAt_mid a A T C (by omega), jAt_mid a A M C h1, ← mul_assoc, ← sh_mul, hP u hu, sh_mul, mul_assoc]
    · simp only [Φ, if_neg hl]
      have ho : j < A.length ∨ A.length + T.length ≤ j := by omega
      have hr := read_out id (0, true) hA hM (hsT.trans (hM.trans hT.symm)) (by simp; omega) hC ho
      simp only [List.map_id, id] at hr
      have hφ : phi A.length M.length T.length j = j := by unfold phi; split_ifs <;> omega
      refine ⟨by simp; omega, rfl, by rw [hr, hφ], ?_⟩
      rw [jAt_out a A M T C hO ho B, hφ]
  refine ⟨by simp [hA, hsT, hM, hT, hC], ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj hfj
    obtain ⟨h1, -, h3, h4⟩ := hΦ j hj
    rw [h3] at hfj; rw [h4, htru _ h1 hfj]
  · intro j hj i hi hfj hid
    obtain ⟨h1, -, h3, h4⟩ := hΦ j hj
    obtain ⟨h1', -, h3', h4'⟩ := hΦ i hi
    rw [h3] at hfj; rw [h3, h3'] at hid
    rw [h4, h4', hfal _ h1 _ h1' hfj hid]
  · intro j hj hfj
    obtain ⟨h1, -, h3, -⟩ := hΦ j hj
    rw [h3] at hfj ⊢
    obtain ⟨i₀, hi₀, hne, hid⟩ := hpair _ h1 hfj
    have hi₀' : i₀ < (A ++ (T ++ C)).length := by simp at hi₀ ⊢; omega
    obtain ⟨g1, g2, g3, -⟩ := hΦ i₀ hi₀'
    have hΦi : Φ (Φ i₀) = i₀ := g2
    refine ⟨Φ i₀, by simp at g1 ⊢; omega, fun h => hne (by rw [← (hΦ j hj).2.1, ← h, hΦi]), ?_⟩
    obtain ⟨-, -, g3', -⟩ := hΦ (Φ i₀) (by simp at g1 ⊢; omega)
    rw [g3', hΦi, hid]
  · intro x hx y hy hxy
    have h : ∀ z ∈ sA ++ (sT ++ sC), z ∈ sA ++ (sM ++ sC) := by
      intro z hz; simp only [List.mem_append] at hz ⊢; rcases hz with hz | hz | hz
      · exact Or.inl hz
      · exact Or.inr (Or.inl (hmem z hz))
      · exact Or.inr (Or.inr hz)
    exact hcons x (h x hx) y (h y hy) hxy
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact hfresh x (List.mem_append_left _ hx)
    · exact hfresh x (List.mem_append_right _ (List.mem_append_left _ (hmem x hx)))
    · exact hfresh x (List.mem_append_right _ (List.mem_append_right _ hx))

/-- The relabelling of a cap joining the components `p` and `q` (the map of `Word.loopRun` at a cap). -/
def capRel (p q : ℕ) (t : Bool) (x : ℕ × Bool) : ℕ × Bool := if x.1 = p ∨ x.1 = q then (p, t) else x

/-- **A cap** on the components `p` (left leg) and `q`, closing no free loop (`p = q` only for a marked component):
the merged component is marked when either was. -/
theorem Walk.cap (a : kˣ) {A M C : List ℕ} {sA sC : List (ℕ × Bool)} {n p q : ℕ} {t₁ t₂ : Bool}
    {O B : Module.End k (ModelSpace k)} (hW : Walk a (A ++ (M ++ C)) (sA ++ ([(p, t₁), (q, t₂)] ++ sC)) n B)
    (hA : sA.length = A.length) (hM : M.length = 2) (hpq : p = q → t₁ = true)
    (hO : IsLocal M.sum ([] : List ℕ).sum O) (hS : O * jAt a M 1 = O * jAt a M 0) :
    Walk a (A ++ ([] ++ C)) (sA.map (capRel p q (t₁ || t₂)) ++ ([] ++ sC.map (capRel p q (t₁ || t₂)))) n
      (sh A.sum O * B) := by
  obtain ⟨hlen, htru, hfal, hpair, hcons, hfresh⟩ := hW
  set sM : List (ℕ × Bool) := [(p, t₁), (q, t₂)]
  set f := capRel p q (t₁ || t₂)
  have hC : sC.length = C.length := by simp [sM] at hlen; omega
  have hlc : (A ++ (M ++ C)).length = A.length + 2 + C.length := by simp [hM]; omega
  have stL : (sA ++ (sM ++ sC)).getD A.length (0, true) = (p, t₁) := by
    have := getD_mid sA sM sC (0, true) (u := 0) (by simp [sM]); rw [hA] at this; simpa [sM] using this
  have stR : (sA ++ (sM ++ sC)).getD (A.length + 1) (0, true) = (q, t₂) := by
    have := getD_mid sA sM sC (0, true) (u := 1) (by simp [sM]); rw [hA] at this; simpa [sM] using this
  have memL : (p, t₁) ∈ sA ++ (sM ++ sC) := by simp [sM]
  have memR : (q, t₂) ∈ sA ++ (sM ++ sC) := by simp [sM]
  have slide : sh A.sum O * (jAt a (A ++ (M ++ C)) (A.length + 1) * B) =
      sh A.sum O * (jAt a (A ++ (M ++ C)) (A.length + 0) * B) := by
    rw [jAt_mid a A M C (by omega), jAt_mid a A M C (by omega), ← mul_assoc, ← mul_assoc, ← sh_mul, ← sh_mul, hS]
  -- every strand of the two components sends its projector to the left leg
  have KF : ∀ i < (A ++ (M ++ C)).length, ((sA ++ (sM ++ sC)).getD i (0, true)).1 = p ∨
      ((sA ++ (sM ++ sC)).getD i (0, true)).1 = q →
      sh A.sum O * (jAt a (A ++ (M ++ C)) i * B) = sh A.sum O * (jAt a (A ++ (M ++ C)) (A.length + 0) * B) := by
    intro i hi hid
    have hx := getD_mem (show i < (sA ++ (sM ++ sC)).length by rw [hlen]; exact hi) (0, true)
    rcases hid with hid | hid
    · cases ht : t₁
      · rw [Nat.add_zero, hfal A.length (by omega) i hi (by rw [stL, ht]) (by rw [stL, hid])]
      · rw [Nat.add_zero, htru A.length (by omega) (by rw [stL, ht]),
          htru i hi (by rw [hcons _ hx _ memL hid, ht])]
    · rw [← slide]
      cases ht : t₂
      · rw [hfal (A.length + 1) (by omega) i hi (by rw [stR, ht]) (by rw [stR, hid])]
      · rw [htru (A.length + 1) (by omega) (by rw [stR, ht]), htru i hi (by rw [hcons _ hx _ memR hid, ht])]
  have anch : (t₁ || t₂) = true → sh A.sum O * (jAt a (A ++ (M ++ C)) (A.length + 0) * B) = sh A.sum O * B := by
    intro h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [Nat.add_zero, htru A.length (by omega) (by rw [stL, h])]
    · rw [← slide, htru (A.length + 1) (by omega) (by rw [stR, h])]
  have rd : ∀ j < (A ++ ([] ++ C)).length, phi A.length 2 0 j < (A ++ (M ++ C)).length ∧
      (phi A.length 2 0 j < A.length ∨ A.length + 2 ≤ phi A.length 2 0 j) ∧
      (sA.map f ++ ([] ++ sC.map f)).getD j (0, true) = f ((sA ++ (sM ++ sC)).getD (phi A.length 2 0 j) (0, true)) ∧
      jAt a (A ++ ([] ++ C)) j * (sh A.sum O * B) = sh A.sum O * (jAt a (A ++ (M ++ C)) (phi A.length 2 0 j) * B) := by
    intro j hj
    have ho : j < A.length ∨ A.length + ([] : List ℕ).length ≤ j := by simp
    have hp := phi_out (m := 2) (len := C.length) ho (by simp at hj; omega)
    refine ⟨by omega, hp.2, ?_, ?_⟩
    · have := read_out f (M := M) (T := []) (sM := sM) (0, true) hA (by simp [sM, hM]) rfl hj hC ho
      rwa [hM] at this
    · have := jAt_out a A M [] C hO ho B; rwa [hM] at this
  have fst_f : ∀ x : ℕ × Bool, (f x).1 = if x.1 = p ∨ x.1 = q then p else x.1 := by
    intro x; simp only [f, capRel]; split_ifs <;> rfl
  have snd_f : ∀ x : ℕ × Bool, (f x).2 = if x.1 = p ∨ x.1 = q then (t₁ || t₂) else x.2 := by
    intro x; simp only [f, capRel]; split_ifs <;> rfl
  -- an old strand outside the cap is not on a leg
  have legid : ∀ i < (A ++ (M ++ C)).length, ¬ (i < A.length ∨ A.length + 2 ≤ i) →
      ((sA ++ (sM ++ sC)).getD i (0, true)).1 = p ∨ ((sA ++ (sM ++ sC)).getD i (0, true)).1 = q := by
    intro i hi ho
    rcases (show i = A.length ∨ i = A.length + 1 by omega) with rfl | rfl
    · left; rw [stL]
    · right; rw [stR]
  have inv : ∀ i < (A ++ (M ++ C)).length, (i < A.length ∨ A.length + 2 ≤ i) →
      ∃ j < (A ++ ([] ++ C)).length, phi A.length 2 0 j = i := by
    intro i hi ho
    obtain ⟨j, hj, -, hφ⟩ := phi_inv (t := 0) (len := C.length) ho (by omega)
    exact ⟨j, by simp; omega, hφ⟩
  refine ⟨by simp [hA, hC], ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj hfj
    obtain ⟨h1, -, h3, h4⟩ := rd j hj
    rw [h3, snd_f] at hfj
    rw [h4]
    split_ifs at hfj with hid
    · rw [KF _ h1 hid, anch hfj]
    · rw [htru _ h1 hfj]
  · intro j hj i hi hfj hid
    obtain ⟨h1, -, h3, h4⟩ := rd j hj
    obtain ⟨h1', -, h3', h4'⟩ := rd i hi
    rw [h3, snd_f] at hfj
    rw [h3, h3', fst_f, fst_f] at hid
    rw [h4, h4']
    by_cases hj' : ((sA ++ (sM ++ sC)).getD (phi A.length 2 0 j) (0, true)).1 = p ∨
        ((sA ++ (sM ++ sC)).getD (phi A.length 2 0 j) (0, true)).1 = q
    · rw [if_pos hj'] at hid
      have hi' : ((sA ++ (sM ++ sC)).getD (phi A.length 2 0 i) (0, true)).1 = p ∨
          ((sA ++ (sM ++ sC)).getD (phi A.length 2 0 i) (0, true)).1 = q := by
        by_contra hn; rw [if_neg hn] at hid; exact hn (Or.inl hid)
      rw [KF _ h1 hj', KF _ h1' hi']
    · rw [if_neg hj'] at hfj hid
      have hi' : ¬ (((sA ++ (sM ++ sC)).getD (phi A.length 2 0 i) (0, true)).1 = p ∨
          ((sA ++ (sM ++ sC)).getD (phi A.length 2 0 i) (0, true)).1 = q) := by
        intro hn; rw [if_pos hn] at hid; exact hj' (Or.inl hid.symm)
      rw [if_neg hi'] at hid
      rw [hfal _ h1 _ h1' hfj hid]
  · intro j hj hfj
    obtain ⟨h1, ho1, h3, -⟩ := rd j hj
    rw [h3, snd_f] at hfj
    rw [h3, fst_f]
    by_cases hj' : ((sA ++ (sM ++ sC)).getD (phi A.length 2 0 j) (0, true)).1 = p ∨
        ((sA ++ (sM ++ sC)).getD (phi A.length 2 0 j) (0, true)).1 = q
    · rw [if_pos hj'] at hfj ⊢
      simp only [Bool.or_eq_false_iff] at hfj
      have hne : p ≠ q := fun h => by rw [hpq h] at hfj; exact Bool.noConfusion hfj.1
      obtain ⟨i₁, hi₁, hn₁, hd₁⟩ := hpair A.length (by omega) (by rw [stL]; exact hfj.1)
      obtain ⟨i₂, hi₂, hn₂, hd₂⟩ := hpair (A.length + 1) (by omega) (by rw [stR]; exact hfj.2)
      rw [stL] at hd₁; rw [stR] at hd₂
      have ho₁ : i₁ < A.length ∨ A.length + 2 ≤ i₁ := by
        by_contra hn
        rcases (show i₁ = A.length ∨ i₁ = A.length + 1 by omega) with rfl | rfl
        · exact hn₁ rfl
        · rw [stR] at hd₁; exact hne hd₁.symm
      have ho₂ : i₂ < A.length ∨ A.length + 2 ≤ i₂ := by
        by_contra hn
        rcases (show i₂ = A.length ∨ i₂ = A.length + 1 by omega) with rfl | rfl
        · rw [stL] at hd₂; exact hne hd₂
        · exact hn₂ rfl
      rcases hj' with hjp | hjq
      · obtain ⟨j₀, hj₀, hφ⟩ := inv i₂ hi₂ ho₂
        refine ⟨j₀, hj₀, fun h => ?_, ?_⟩
        · rw [h] at hφ; rw [hφ, hd₂] at hjp; exact hne hjp.symm
        · rw [(rd j₀ hj₀).2.2.1, hφ, fst_f, if_pos (Or.inr hd₂)]
      · obtain ⟨j₀, hj₀, hφ⟩ := inv i₁ hi₁ ho₁
        refine ⟨j₀, hj₀, fun h => ?_, ?_⟩
        · rw [h] at hφ; rw [hφ, hd₁] at hjq; exact hne hjq
        · rw [(rd j₀ hj₀).2.2.1, hφ, fst_f, if_pos (Or.inl hd₁)]
    · rw [if_neg hj'] at hfj ⊢
      obtain ⟨i₀, hi₀, hne, hid⟩ := hpair _ h1 hfj
      have ho : i₀ < A.length ∨ A.length + 2 ≤ i₀ := by
        by_contra hn; rw [← hid] at hj'; exact hj' (legid i₀ hi₀ hn)
      obtain ⟨j₀, hj₀, hφ⟩ := inv i₀ hi₀ ho
      refine ⟨j₀, hj₀, fun h => hne (by rw [← hφ, h]), ?_⟩
      rw [(rd j₀ hj₀).2.2.1, hφ, fst_f, hid, if_neg hj']
  · intro x hx y hy hxy
    rcases mem_out hx with hx | ⟨x₀, hx₀, rfl⟩
    · simp at hx
    rcases mem_out hy with hy | ⟨y₀, hy₀, rfl⟩
    · simp at hy
    rw [fst_f, fst_f] at hxy
    rw [snd_f, snd_f]
    by_cases h₀ : x₀.1 = p ∨ x₀.1 = q
    · have h₁ : y₀.1 = p ∨ y₀.1 = q := by
        by_contra hn; rw [if_pos h₀, if_neg hn] at hxy; exact hn (Or.inl hxy.symm)
      rw [if_pos h₀, if_pos h₁]
    · have h₁ : ¬ (y₀.1 = p ∨ y₀.1 = q) := by
        intro hn; rw [if_neg h₀, if_pos hn] at hxy; exact h₀ (Or.inl hxy)
      rw [if_neg h₀, if_neg h₁] at hxy ⊢
      exact hcons x₀ (mem_of_sub hx₀) y₀ (mem_of_sub hy₀) hxy
  · intro x hx
    rcases mem_out hx with hx | ⟨x₀, hx₀, rfl⟩
    · simp at hx
    rw [fst_f]; split_ifs
    · exact hfresh _ memL
    · exact hfresh x₀ (mem_of_sub hx₀)

end walk

/-- **Bridge (ii)**: for a word typed `X → Y` with no free loop, admissible vertices and coupons that absorb the
projectors of their legs and act only on their legs, the engine's evaluation is the projector-free one between the
projectors of `Y` and `X`. Locality is needed: a coupon with no legs whose operator is `e₁` on the strands of a cup
of colour 2 closed after a projector separates the two sides (`δ Δ₂` raw against `(δ - δ⁻¹) Δ₂`). -/
theorem eval_eq_evalRaw (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (hD : CouponProj a ν D)
    (hloc : CouponLocal ν D)
    {X Y : List L} {w : Word L S} (hlev : ∀ ℓ ∈ Word.labels X w, Level a (ν ℓ)) (hw : Word.Typed w X Y)
    (hfree : Word.freeLoops X w = some 0) (hadm : Word.VertexAdm ν w) :
    Word.eval a ν D X w = projOn a ν Y * Word.evalRawFrom a ν D X w * projOn a ν X := by
  sorry

/-- **The card's bridge** `eval_eq_evalWordQ`: the engine's evaluation of a closed word is `evalWordQ` of its
translation. Against the card's statement it carries the hypotheses of bridge (ii): no free loop, admissible
vertices, coupons absorbing the projectors of their legs and local to them, and the level at the colours the word reads. Without the
first it is false (`bridge_literal_false`: a free loop of colour 2). -/
theorem eval_eq_evalWordQ (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (hD : CouponProj a ν D)
    (hloc : CouponLocal ν D)
    (σ : Sense) {w : Word L S} {G : List TemperleyLieb.Gen} (hlev : ∀ ℓ ∈ Word.labels [] w, Level a (ν ℓ))
    (hw : Word.Typed w [] []) (hfree : Word.freeLoops [] w = some 0) (hadm : Word.VertexAdm ν w)
    (h : Word.toGen ν σ [] w = some G) :
    Word.eval a ν D [] w = evalWordQ a (σ.coef a) G := by
  rw [eval_eq_evalRaw a ν D hD hloc hlev hw hfree hadm, evalRaw_eq_evalWordQ a ν D σ h]
  simp [projOn]

section literal

/-- The signature with no coupons. -/
def Sig.empty (L : Type) : Sig L := ⟨Empty, Empty.elim, Empty.elim⟩

/-- A free loop: a cup closed by a cap. -/
def loopWord : Word Unit (Sig.empty Unit) := sl 0 (.cup ()) ++ sl 0 (.cap ())

/-- The parameter `a = 2` over `ℚ`. -/
def aTwo : ℚˣ := Units.mk0 2 two_ne_zero

/-- **The card's literal bridge is false**: the free loop of colour 2 translates to the numeric word
`[cap 0 2, cup 0 2]`, whose `evalWordQ` (the loop value `δ²`) differs from the engine's evaluation (`chebD 2`) at
`a = 2`; the loop is a free loop, which the hypothesis of `eval_eq_evalRaw` excludes. -/
theorem bridge_literal_false :
    Word.toGen (fun _ => 2) .pos [] loopWord = some [TemperleyLieb.Gen.cap 0 2, TemperleyLieb.Gen.cup 0 2] ∧
    Word.freeLoops [] loopWord = some 1 ∧
    Word.eval aTwo (fun _ => 2) Empty.elim [] loopWord ≠
      evalWordQ aTwo (aTwo : ℚ) [TemperleyLieb.Gen.cap 0 2, TemperleyLieb.Gen.cup 0 2] := by
  refine ⟨rfl, by decide, fun h => ?_⟩
  have h1 : (1 : Module.End ℚ (ModelSpace ℚ)) ≠ 0 := by
    have := jwAt_ne_zero (k := ℚ) (aTwo ^ 2) 0
    rwa [jwAt_zero_len] at this
  have hd : ∀ j, j < 2 → chebD (loopVal (aTwo ^ 2)) j ≠ 0 := by
    intro j hj
    interval_cases j <;> norm_num [chebD, loopVal, aTwo, Units.val_pow_eq_pow_val]
  -- the engine: the loop carries the projector `p₂`, so it is `Δ₂`
  have hE : Word.eval aTwo (fun _ => 2) Empty.elim [] loopWord =
      chebD (loopVal (aTwo ^ 2)) 2 • (1 : Module.End ℚ (ModelSpace ℚ)) := by
    rw [← closed_loop (aTwo ^ 2) 2 hd]
    simp only [Word.eval, loopWord, sl, List.singleton_append, Word.evalFrom, projOn, Gen.op, List.take_zero,
      List.take_nil, colSum, List.map_nil, List.sum_nil, sh_zero_left, mul_one, one_mul, mul_assoc]
  -- the library: the bare loop of two strands is `δ²`
  have hQ : evalWordQ aTwo (aTwo : ℚ) [TemperleyLieb.Gen.cap 0 2, TemperleyLieb.Gen.cup 0 2] =
      loopVal (aTwo ^ 2) ^ 2 • (1 : Module.End ℚ (ModelSpace ℚ)) := by
    have hc := fun i => cap_cup (k := ℚ) (aTwo ^ 2) i
    simp only [evalWordQ, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      TemperleyLieb.Gen.evalQ, nestCap, nestCup, one_mul, zero_add]
    rw [show capOp (aTwo ^ 2) 0 * capOp (aTwo ^ 2) 1 * (cupOp (aTwo ^ 2) 1 * cupOp (aTwo ^ 2) 0) =
      capOp (aTwo ^ 2) 0 * (capOp (aTwo ^ 2) 1 * cupOp (aTwo ^ 2) 1) * cupOp (aTwo ^ 2) 0 by
        simp only [mul_assoc], hc 1, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, hc 0,
      Algebra.algebraMap_eq_smul_one, smul_smul, loopVal, pow_two]
  rw [hE, hQ, show chebD (loopVal (aTwo ^ 2)) 2 = loopVal (aTwo ^ 2) ^ 2 - 1 by simp [chebD]; ring] at h
  apply h1
  have h' := sub_eq_zero.mpr h
  rwa [← sub_smul, sub_sub_cancel_left, neg_smul, neg_eq_zero, one_smul] at h'

end literal

end Lightlike.Engine
