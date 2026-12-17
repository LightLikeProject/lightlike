import Mathlib
import Lightlike.Diagram.BandBlockPass

/-!
# Cabling one band of a band word

A handle slide (Crane–Kauffman–Yetter, hep-th/9409167, Prop. 4.1; Lickorish) slides a band `B` along a parallel copy
of a component `K`. On band words, the parallel copy is the **cable** of `K`: every band of `K` is replaced by the run
`[B, K]` or `[K, B]`, the side recorded at the cup that opens it (left end `[B, K]`, right end `[K, B]`), so that the
copy is the blackboard parallel. Generators touching `K` are cabled on runs: a cup of `K` becomes two nested cups, a cap
two nested caps, a projector one projector per band, a crossing the crossing of the two runs (`BWord.crossRunUp`).
Vertices must not touch `K`.

* `BWord.cableFrom K B st w`: the cabled word, from the sided bands `st`.
* `BWord.bandsFrom_cableFrom`: whenever `w` fits `st`, the cabled word fits the runs of `st` and ends on the runs of
  the end of `w`, under the side conditions `BWord.KCableOK` (caps join mirrored runs; no vertex on `K`).

This is the band bookkeeping of the handle slide; the value identity is separate.
-/

namespace Lightlike.TemperleyLieb

variable {L : Type*} [Inhabited L] [DecidableEq L]



/-- The run of bands replacing a band with a side: a band of `K` becomes `[B, K]` on side `true`, `[K, B]` on side
`false`; any other band stays. -/
def cableRun (K B : L) (x : L × Bool) : List L :=
  if x.1 = K then (if x.2 then [B, K] else [K, B]) else [x.1]

/-- The bands of the cabled word: each sided band replaced by its run. -/
def cableFlat (K B : L) (st : List (L × Bool)) : List L := st.flatMap (cableRun K B)

/-- The sided bands after a generator: a cup gives its left end side `true` and its right end side `false`. -/
def BGenB.sbands : BGenB L → List (L × Bool) → Option (List (L × Bool))
  | .cup i ℓ, st => if i ≤ st.length then some (st.take i ++ [(ℓ, true), (ℓ, false)] ++ st.drop i) else none
  | .cap i, st => if i + 1 < st.length then some (st.take i ++ st.drop (i + 2)) else none
  | .jw i, st => if i < st.length then some st else none
  | .V i x y, st => if i < st.length then some (st.take i ++ [(x, true), (y, true)] ++ st.drop (i + 1)) else none
  | .W i e, st => if i + 1 < st.length then some (st.take i ++ [(e, true)] ++ st.drop (i + 2)) else none
  | .X i _, st => if i + 1 < st.length then
      some (st.take i ++ [st.getD (i + 1) default, st.getD i default] ++ st.drop (i + 2)) else none

/-- The sided bands at the top of a word read from the sided bands `st` at its bottom (the head acting last). -/
def BWord.sbandsFrom (st : List (L × Bool)) : BWord L → Option (List (L × Bool))
  | [] => some st
  | g :: w => (BWord.sbandsFrom st w).bind g.sbands

/-- The cabled generator on the sided bands `st` below it (the head acting last). -/
def cableGen (K B : L) (st : List (L × Bool)) : BGenB L → BWord L
  | .cup i ℓ => if ℓ = K then [.cup ((cableFlat K B (st.take i)).length + 1) K,
      .cup (cableFlat K B (st.take i)).length B] else [.cup (cableFlat K B (st.take i)).length ℓ]
  | .cap i => (List.range (cableRun K B (st.getD i default)).length).map
      fun j => .cap ((cableFlat K B (st.take i)).length + j)
  | .jw i => (List.range (cableRun K B (st.getD i default)).length).map
      fun j => .jw ((cableFlat K B (st.take i)).length + j)
  | .V i x y => [.V (cableFlat K B (st.take i)).length x y]
  | .W i e => [.W (cableFlat K B (st.take i)).length e]
  | .X i d => BWord.crossRunUp (cableFlat K B (st.take i)).length (cableRun K B (st.getD i default)).length
      (cableRun K B (st.getD (i + 1) default)).length d

/-- The side conditions of one generator: caps join mirrored runs; vertices do not touch `K`. -/
def GenOK (K B : L) (st : List (L × Bool)) : BGenB L → Prop
  | .cap i => cableRun K B (st.getD (i + 1) default) = (cableRun K B (st.getD i default)).reverse
  | .V i x y => (st.getD i default).1 ≠ K ∧ x ≠ K ∧ y ≠ K
  | .W i e => (st.getD i default).1 ≠ K ∧ (st.getD (i + 1) default).1 ≠ K ∧ e ≠ K
  | _ => True

/-- The cable of a concatenation is the concatenation of the cables. -/
lemma cableFlat_append (K B : L) (s t : List (L × Bool)) :
    cableFlat K B (s ++ t) = cableFlat K B s ++ cableFlat K B t := by
  simp [cableFlat]

/-- The cable of the sided bands split at position `i`. -/
lemma cableFlat_split (K B : L) (st : List (L × Bool)) (i : ℕ) :
    cableFlat K B st = cableFlat K B (st.take i) ++ cableFlat K B (st.drop i) := by
  rw [← cableFlat_append, List.take_append_drop]

/-- A band other than `K` is its own run. -/
lemma cableRun_ne (K B : L) {x : L × Bool} (h : x.1 ≠ K) : cableRun K B x = [x.1] := by
  simp [cableRun, h]

/-- A sided list split at a pair `i`, `i + 1`. -/
lemma cable_split_pair {α : Type*} [Inhabited α] {st : List α} {i : ℕ} (hi : i + 1 < st.length) :
    st = st.take i ++ [st.getD i default, st.getD (i + 1) default] ++ st.drop (i + 2) := by
  have h1 : i < st.length := by omega
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ hi]
  conv_lhs => rw [← List.take_append_drop i st, List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons hi]
  simp

/-- A list split at one position `i`. -/
lemma cable_split_one {α : Type*} [Inhabited α] {st : List α} {i : ℕ} (hi : i < st.length) :
    st = st.take i ++ st.getD i default :: st.drop (i + 1) := by
  rw [List.getD_eq_getElem _ _ hi]
  conv_lhs => rw [← List.take_append_drop i st, List.drop_eq_getElem_cons hi]

/-- The three shapes of a run: the band itself, `[B, K]` or `[K, B]`. -/
lemma cableRun_cases (K B : L) (x : L × Bool) :
    cableRun K B x = [x.1] ∨ cableRun K B x = [B, K] ∨ cableRun K B x = [K, B] := by
  unfold cableRun; split_ifs <;> simp

/-- A cup at position `F0.length` inserts its two ends there. -/
lemma BGenB.bands_cup_at (F0 F1 : List L) (ℓ : L) :
    (BGenB.cup F0.length ℓ).bands (F0 ++ F1) = some (F0 ++ [ℓ, ℓ] ++ F1) := by
  simp [BGenB.bands]

/-- A cap at position `F0.length` closes the two bands there. -/
lemma BGenB.bands_cap_at (F0 F1 : List L) (u v : L) :
    (BGenB.cap F0.length).bands (F0 ++ u :: v :: F1) = some (F0 ++ F1) := by
  simp [BGenB.bands]

/-- A projector at position `F0.length` keeps the bands. -/
lemma BGenB.bands_jw_at (F0 F1 : List L) (u : L) :
    (BGenB.jw F0.length).bands (F0 ++ u :: F1) = some (F0 ++ u :: F1) := by
  simp [BGenB.bands]

/-- A vertex `V` at position `F0.length` replaces the band there by its two legs. -/
lemma BGenB.bands_V_at (F0 F1 : List L) (u x y : L) :
    (BGenB.V F0.length x y).bands (F0 ++ u :: F1) = some (F0 ++ [x, y] ++ F1) := by
  simp [BGenB.bands]

/-- A vertex `W` at position `F0.length` replaces the two bands there by its leg. -/
lemma BGenB.bands_W_at (F0 F1 : List L) (u v e : L) :
    (BGenB.W F0.length e).bands (F0 ++ u :: v :: F1) = some (F0 ++ [e] ++ F1) := by
  simp [BGenB.bands]

/-- Two nested cups at `F0.length` insert the runs `u v` and `v u`. -/
lemma BWord.bandsFrom_cups_nested (F0 F1 : List L) (u v : L) :
    BWord.bandsFrom (F0 ++ F1) [.cup (F0.length + 1) v, .cup F0.length u] = some (F0 ++ u :: v :: v :: u :: F1) := by
  simp only [BWord.bandsFrom, Option.bind_some, BGenB.bands_cup_at]
  rw [show F0 ++ [u, u] ++ F1 = (F0 ++ [u]) ++ (u :: F1) by simp,
    show F0.length + 1 = (F0 ++ [u]).length by simp, BGenB.bands_cup_at]
  simp

/-- Two nested caps at `F0.length` close the mirrored runs `u v` and `v u`. -/
lemma BWord.bandsFrom_caps_nested (F0 F2 : List L) (u v : L) :
    BWord.bandsFrom (F0 ++ u :: v :: v :: u :: F2) [.cap F0.length, .cap (F0.length + 1)] = some (F0 ++ F2) := by
  simp only [BWord.bandsFrom, Option.bind_some]
  rw [show F0 ++ u :: v :: v :: u :: F2 = (F0 ++ [u]) ++ v :: v :: (u :: F2) by simp,
    show F0.length + 1 = (F0 ++ [u]).length by simp, BGenB.bands_cap_at, Option.bind_some,
    show F0 ++ [u] ++ u :: F2 = F0 ++ u :: u :: F2 by simp, BGenB.bands_cap_at]

/-- A projector on each of two adjacent bands keeps the bands. -/
lemma BWord.bandsFrom_jw_pair (F0 F2 : List L) (u v : L) :
    BWord.bandsFrom (F0 ++ u :: v :: F2) [.jw F0.length, .jw (F0.length + 1)] = some (F0 ++ u :: v :: F2) := by
  simp only [BWord.bandsFrom, Option.bind_some]
  rw [show F0 ++ u :: v :: F2 = (F0 ++ [u]) ++ v :: F2 by simp,
    show F0.length + 1 = (F0 ++ [u]).length by simp, BGenB.bands_jw_at, Option.bind_some,
    show F0 ++ [u] ++ v :: F2 = F0 ++ u :: v :: F2 by simp, BGenB.bands_jw_at]

/-- Mapping over `List.range 2`. -/
lemma cable_range_map_two {β : Type*} (f : ℕ → β) : (List.range 2).map f = [f 0, f 1] := by
  simp [List.range_succ]

/-- **The cabled generator has the cabled bands.** -/
theorem BWord.bandsFrom_cableGen (K B : L) {st st' : List (L × Bool)} (g : BGenB L) (hok : GenOK K B st g)
    (h : g.sbands st = some st') :
    BWord.bandsFrom (cableFlat K B st) (cableGen K B st g) = some (cableFlat K B st') := by
  cases g with
  | cup i ℓ =>
    simp only [BGenB.sbands] at h
    split_ifs at h with hi
    cases h
    rw [cableFlat_split K B st i]
    by_cases hℓ : ℓ = K
    · simp only [cableGen, hℓ, if_true]
      rw [BWord.bandsFrom_cups_nested]
      simp [cableFlat_append, cableFlat, cableRun]
    · simp only [cableGen, hℓ, if_false, BWord.bandsFrom, Option.bind_some, BGenB.bands_cup_at]
      simp [cableFlat_append, cableFlat, cableRun, hℓ]
  | cap i =>
    simp only [BGenB.sbands] at h
    split_ifs at h with hi
    cases h
    simp only [GenOK] at hok
    have hf : cableFlat K B st = cableFlat K B (st.take i) ++ (cableRun K B (st.getD i default) ++
        (cableRun K B (st.getD (i + 1) default) ++ cableFlat K B (st.drop (i + 2)))) := by
      conv_lhs => rw [cable_split_pair hi]
      simp [cableFlat_append, cableFlat]
    rw [hf, cableFlat_append, hok]
    simp only [cableGen]
    rcases cableRun_cases K B (st.getD i default) with hx | hx | hx <;> rw [hx]
    · simp [BWord.bandsFrom, BGenB.bands_cap_at]
    · simpa [cable_range_map_two] using BWord.bandsFrom_caps_nested (cableFlat K B (st.take i)) (cableFlat K B (st.drop (i + 2))) B K
    · simpa [cable_range_map_two] using BWord.bandsFrom_caps_nested (cableFlat K B (st.take i)) (cableFlat K B (st.drop (i + 2))) K B
  | jw i =>
    simp only [BGenB.sbands] at h
    split_ifs at h with hi
    cases h
    have hf : cableFlat K B st = cableFlat K B (st.take i) ++ (cableRun K B (st.getD i default) ++
        cableFlat K B (st.drop (i + 1))) := by
      conv_lhs => rw [cable_split_one hi]
      simp [cableFlat_append, cableFlat]
    rw [hf]
    simp only [cableGen]
    rcases cableRun_cases K B (st.getD i default) with hx | hx | hx <;> rw [hx]
    · simp [BWord.bandsFrom, BGenB.bands_jw_at]
    · simpa [cable_range_map_two] using BWord.bandsFrom_jw_pair (cableFlat K B (st.take i)) (cableFlat K B (st.drop (i + 1))) B K
    · simpa [cable_range_map_two] using BWord.bandsFrom_jw_pair (cableFlat K B (st.take i)) (cableFlat K B (st.drop (i + 1))) K B
  | V i x y =>
    simp only [BGenB.sbands] at h
    split_ifs at h with hi
    cases h
    obtain ⟨hz, hx, hy⟩ := hok
    have hf : cableFlat K B st = cableFlat K B (st.take i) ++ ((st.getD i default).1 ::
        cableFlat K B (st.drop (i + 1))) := by
      conv_lhs => rw [cable_split_one hi]
      rw [cableFlat_append]; unfold cableFlat; rw [List.flatMap_cons, cableRun_ne K B hz]; rfl
    rw [hf]
    simp only [cableGen, BWord.bandsFrom, Option.bind_some, BGenB.bands_V_at]
    simp [cableFlat_append, cableFlat, cableRun, hx, hy]
  | W i e =>
    simp only [BGenB.sbands] at h
    split_ifs at h with hi
    cases h
    obtain ⟨hz, hz', he⟩ := hok
    have hf : cableFlat K B st = cableFlat K B (st.take i) ++ ((st.getD i default).1 ::
        (st.getD (i + 1) default).1 :: cableFlat K B (st.drop (i + 2))) := by
      conv_lhs => rw [cable_split_pair hi]
      rw [cableFlat_append, cableFlat_append]; unfold cableFlat
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, cableRun_ne K B hz, cableRun_ne K B hz']; simp
    rw [hf]
    simp only [cableGen, BWord.bandsFrom, Option.bind_some, BGenB.bands_W_at]
    simp [cableFlat_append, cableFlat, cableRun, he]
  | X i d =>
    simp only [BGenB.sbands] at h
    split_ifs at h with hi
    cases h
    have hf : cableFlat K B st = cableFlat K B (st.take i) ++ cableRun K B (st.getD i default) ++
        cableRun K B (st.getD (i + 1) default) ++ cableFlat K B (st.drop (i + 2)) := by
      conv_lhs => rw [cable_split_pair hi]
      simp [cableFlat_append, cableFlat]
    rw [hf]
    simp only [cableGen]
    rw [BWord.bandsFrom_crossRunUp]
    simp [cableFlat_append, cableFlat]

/-- The cabled word on the sided bands `st`: each generator cabled on the sided bands below it. -/
def BWord.cableFrom (K B : L) (st : List (L × Bool)) : BWord L → BWord L
  | [] => []
  | g :: w => ((BWord.sbandsFrom st w).map fun st' => cableGen K B st' g).getD [] ++ BWord.cableFrom K B st w

/-- The side conditions along a word. -/
def BWord.KCableOK (K B : L) (st : List (L × Bool)) : BWord L → Prop
  | [] => True
  | g :: w => BWord.KCableOK K B st w ∧ ∀ st', BWord.sbandsFrom st w = some st' → GenOK K B st' g

/-- **The cabled word has the cabled bands**: whenever the word fits the sided bands `st`, the cabled word fits their
runs, and ends on the runs of its end. -/
theorem BWord.bandsFrom_cableFrom (K B : L) (st : List (L × Bool)) :
    ∀ (w : BWord L) {st'' : List (L × Bool)}, BWord.KCableOK K B st w → BWord.sbandsFrom st w = some st'' →
      BWord.bandsFrom (cableFlat K B st) (BWord.cableFrom K B st w) = some (cableFlat K B st'')
  | [], _, _, h => by simp [BWord.sbandsFrom] at h; subst h; rfl
  | g :: w, st'', hok, h => by
    obtain ⟨hw, hg⟩ := hok
    simp only [BWord.sbandsFrom] at h
    obtain ⟨st', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    simp only [BWord.cableFrom, h1, Option.map_some, Option.getD_some]
    rw [BWord.bandsFrom_append, BWord.bandsFrom_cableFrom K B st w hw h1, Option.bind_some]
    exact BWord.bandsFrom_cableGen K B g (hg st' h1) h2

end Lightlike.TemperleyLieb
