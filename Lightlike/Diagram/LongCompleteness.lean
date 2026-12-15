import Mathlib
import Lightlike.Diagram.BandBoxRewrite
import Lightlike.Diagram.BandFarComm
import Lightlike.Diagram.BandVertexTurn
import Lightlike.Diagram.BandZigzag
import Lightlike.TuraevViro.MidBandRoot
import Lightlike.TuraevViro.WordContinuity

/-!
# Long completeness: joining two vertices along a band of a closed band word

Two trivalent vertices joined by a band `e`, summed over the colour of `e` with the inverse bubble coefficient, are
replaced by a 2-cable along the path of `e`. The proof walks one vertex along the band to the other, by local
rewrites of band words that keep the value (`Walk`), and closes with mid-band completeness at the stop
(`BWord.closedVal_stop_completeness`).

The walk is made of window rewrites (`WalkRule`) of a word whose generators carry a tag: an interchange of generators
on disjoint bands, a turn of the walking vertex at a cup or a cap (the vertex changes type), a box move, and the
passage of the vertex through a crossing of its stem. A passage needs a tagged crossing and tags the two crossings it
leaves, so the tags mark the crossings descended from the leg crossings of one glued slot, the use made of the walk for
the edge stars of the 2-4 moves. Every rule keeps the bands, the value at a root angle, the label check
(`BWord.bandsStrictFrom`) and the tags; a walk keeps the closed value (`Walk.closedVal_eq`).

The passage of a vertex past the glued slot (MM) is the named hypothesis `hMM` of
`BWord.closedVal_longCompleteness_core`. On the computed walks the legs meet in reversed order at the stop. On the
edge-star words of two cores, the join of the tetrahedron 0235 along the triangle 235 (core 0145) and that of 0345
along 345 (core 0123), walked from either end, the walker brings its legs as `x`, `y` to a vertex that reads them as
`y`, `x`. This is a computation on a transcription of the words, not a Lean proof, so `hMM` as stated fails on those
words.
-/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

variable {L : Type*} [Inhabited L] [DecidableEq L]

/-- The labels a generator mentions. -/
def BGenB.labels : BGenB L → List L
  | .cup _ ℓ => [ℓ]
  | .cap _ => []
  | .jw _ => []
  | .V _ x y => [x, y]
  | .W _ e => [e]
  | .X _ _ => []

/-- **The label `e₀` lives only on the band between a dual vertex and the vertex above it** in the word
`T ++ [V p x y, W p e₀] ++ B`: no generator of `T` or `B` names it and no band below `W` carries it. -/
def BWord.FreshRun (e₀ : L) (T B : BWord L) : Prop :=
  (∀ g ∈ T, e₀ ∉ g.labels) ∧ (∀ g ∈ B, e₀ ∉ g.labels) ∧ ∀ bs, BWord.bands B = some bs → e₀ ∉ bs

/-! ### Continuity in the angle of a band word -/

/-- **Every band a band word passes through has colour at most `N`**: the bands it starts on and the bands after each
generator. -/
def BWord.BoundFrom (ν : L → ℕ) (N : ℕ) (bs : List L) : BWord L → Prop
  | [] => ∀ ℓ ∈ bs, ν ℓ ≤ N
  | g :: w => BWord.BoundFrom ν N bs w ∧ ∀ bs' bs'', BWord.bandsFrom bs w = some bs' → g.bands bs' = some bs'' →
      ∀ ℓ ∈ bs'', ν ℓ ≤ N

omit [DecidableEq L] in
/-- A colour bound holds for every larger bound. -/
theorem BWord.BoundFrom.mono {ν : L → ℕ} {N M : ℕ} (hNM : N ≤ M) {bs : List L} :
    ∀ {w : BWord L}, BWord.BoundFrom ν N bs w → BWord.BoundFrom ν M bs w
  | [], h => fun ℓ hℓ => (h ℓ hℓ).trans hNM
  | _ :: _, h => ⟨BWord.BoundFrom.mono hNM h.1, fun b b' h1 h2 ℓ hℓ => (h.2 b b' h1 h2 ℓ hℓ).trans hNM⟩

omit [DecidableEq L] in
/-- **One generator at `a = e^{iθ/2}` has continuous entries in `θ`** and keeps the windows of its bands, when its
conditions hold and the quantum integers below the colour bound do not vanish at `θ₀`. -/
theorem BGenB.entryCont_op {N : ℕ} (θ₀ : ℝ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (ν : L → ℕ)
    {bs bs' : List L} (g : BGenB L) (h : g.bands bs = some bs') (hadm : g.Adm ν bs) (hb : ∀ ℓ ∈ bs, ν ℓ ≤ N)
    (hb' : ∀ ℓ ∈ bs', ν ℓ ≤ N) (w : ℕ) :
    EntryCont (bandStrands ν bs + w) (bandStrands ν bs' + w) (fun θ => g.op (aHalf θ) ν bs) θ₀ := by
  -- case by case as `BGenB.isTLWord_op` (BlockPass.lean)
  have mem : ∀ i, i < bs.length → bs.getD i default ∈ bs := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  cases g with
  | cup i ℓ =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    cases h
    have hT := bandStrands_eq ν bs i
    refine ((entryCont_nestCup (l := strandsBelow ν bs i) (c := bandStrands ν bs + w) (by omega) θ₀ (ν ℓ)).congr
      (fun θ => by simp only [BGenB.op, aHalf_sq])).cast_counts rfl ?_
    rw [strands_take_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | cap i =>
    have h0 := h
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    cases h
    simp only [BGenB.Adm] at hadm
    have hT := bandStrands_eq ν bs i
    have h1 := sum_drop_eq ν bs (i := i) (by omega)
    have h2 := sum_drop_eq ν bs (i := i + 1) (by omega)
    rw [show i + 1 + 1 = i + 2 by omega] at h2
    refine ((entryCont_nestCap' (l := strandsBelow ν bs i)
      (m := strandsBelow ν bs i + ((bs.drop (i + 2)).map ν).sum + w) (by omega) θ₀ (ν (bs.getD i default))).congr
      (fun θ => by simp only [BGenB.op, aHalf_sq])).cast_counts (by omega) ?_
    rw [← List.append_nil (bs.take i), strands_take_append]
    simp only [List.map_nil, List.sum_nil, add_zero]
  | jw i =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    cases h
    have hT := bandStrands_eq ν bs i
    have h1 := sum_drop_eq ν bs hi
    have hc := hb _ (mem i hi)
    exact (entryCont_jwAt (n := bandStrands ν bs + w) (s := strandsBelow ν bs i) θ₀ (ν (bs.getD i default)) (by omega)
      (fun j hj => hd j (by omega))).congr (fun θ => by simp only [BGenB.op, aHalf_sq])
  | V i x y =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    cases h
    obtain ⟨f, hfx, hfy, hf⟩ := hadm
    have hT := bandStrands_eq ν bs i
    have h1 := sum_drop_eq ν bs hi
    have hc := hb _ (mem i hi)
    have hxN := hb' x (by simp)
    have hyN := hb' y (by simp)
    have hf' : (ν x + ν y - ν (bs.getD i default)) / 2 = f := by omega
    refine ((entryCont_sh_Vop (p := strandsBelow ν bs i) (m := bandStrands ν bs + w) (N := N) θ₀ hfx hfy (by omega)
      hxN hyN (by omega) hd).congr (fun θ => by simp only [BGenB.op, aHalf_sq, hf'])).cast_counts rfl ?_
    rw [strands_take_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | W i e =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    cases h
    obtain ⟨f, hfx, hfy, hf⟩ := hadm
    have hT := bandStrands_eq ν bs i
    have h1 := sum_drop_eq ν bs (i := i) (by omega)
    have h2 := sum_drop_eq ν bs (i := i + 1) (by omega)
    rw [show i + 1 + 1 = i + 2 by omega] at h2
    have hxN := hb _ (mem i (by omega))
    have hyN := hb _ (mem (i + 1) (by omega))
    have heN := hb' e (by simp)
    have hf' : (ν (bs.getD i default) + ν (bs.getD (i + 1) default) - ν e) / 2 = f := by omega
    refine ((entryCont_sh_Wop (p := strandsBelow ν bs i)
      (m := strandsBelow ν bs i + ν e + ((bs.drop (i + 2)).map ν).sum + w) (N := N) θ₀ hfx hfy (by omega) hxN hyN
      (by omega) hd).congr (fun θ => by simp only [BGenB.op, aHalf_sq, hf'])).cast_counts (by omega) ?_
    rw [strands_take_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | X i d =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    cases h
    have hT := bandStrands_eq ν bs i
    have h1 := sum_drop_eq ν bs (i := i) (by omega)
    have h2 := sum_drop_eq ν bs (i := i + 1) (by omega)
    rw [show i + 1 + 1 = i + 2 by omega] at h2
    have e : bandStrands ν (bs.take i ++ [bs.getD (i + 1) (bs.getD i default), bs.getD i default] ++
        bs.drop (i + 2)) = bandStrands ν bs := by
      have g1 : bs.getD (i + 1) (bs.getD i default) = bs.getD (i + 1) default := by
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi]
      rw [strands_take_append, g1]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    rw [e]
    cases d with
    | true =>
      exact (entryCont_bundleX (N := bandStrands ν bs + w) θ₀ (strandsBelow ν bs i) (ν (bs.getD i default))
        (ν (bs.getD (i + 1) default)) (by omega)).congr (fun θ => by simp only [BGenB.op, ite_true])
    | false =>
      exact (entryCont_bundleX_eA_inv (N := bandStrands ν bs + w) θ₀ (strandsBelow ν bs i) (ν (bs.getD i default))
        (ν (bs.getD (i + 1) default)) (by omega)).congr
        (fun θ => by simp only [BGenB.op, Bool.false_eq_true, ite_false])

/-- **A band word at `a = e^{iθ/2}` has continuous entries in `θ`**, from the strands of the bands it starts on to
the strands of the bands it ends on. -/
theorem BWord.entryCont_evalFrom {N : ℕ} (θ₀ : ℝ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (ν : L → ℕ)
    (bs : List L) (n : ℕ) : ∀ (w : BWord L) {bs' : List L}, BWord.bandsFrom bs w = some bs' → BWord.AdmFrom ν bs w →
      BWord.BoundFrom ν N bs w →
      EntryCont (bandStrands ν bs + n) (bandStrands ν bs' + n) (fun θ => BWord.evalFrom (aHalf θ) ν bs w) θ₀
  | [], bs', h, _, _ => by
    simp only [BWord.bandsFrom, Option.some.injEq] at h
    subst h
    exact EntryCont.one _ θ₀
  | g :: w, bs'', h, hadm, hbnd => by
    simp only [BWord.bandsFrom] at h
    obtain ⟨bs', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have hb' : ∀ ℓ ∈ bs', ν ℓ ≤ N := by
      cases w with
      | nil =>
        simp only [BWord.bandsFrom, Option.some.injEq] at h1
        subst h1; exact hbnd.1
      | cons g' w' =>
        simp only [BWord.bandsFrom] at h1
        obtain ⟨c, hc1, hc2⟩ := Option.bind_eq_some_iff.mp h1
        exact hbnd.1.2 c bs' hc1 hc2
    have hg := g.entryCont_op θ₀ hd ν h2 (hadm.2 bs' h1) hb' (hbnd.2 bs' bs'' h1 h2) n
    simp only [BWord.evalFrom, h1, Option.map_some, Option.getD_some]
    exact hg.mul (BWord.entryCont_evalFrom θ₀ hd ν bs n w h1 hadm.1 hbnd.1)

omit [DecidableEq L] in
/-- The bands after a generator carry only labels of the bands before it and of the generator. -/
theorem BGenB.not_mem_bands {e₀ : L} {bs bs' : List L} (g : BGenB L) (h : g.bands bs = some bs') (hbs : e₀ ∉ bs)
    (hg : e₀ ∉ g.labels) : e₀ ∉ bs' := by
  have hd : ∀ n, e₀ ∉ bs.drop n := fun n hm => hbs (List.mem_of_mem_drop hm)
  have ht : ∀ n, e₀ ∉ bs.take n := fun n hm => hbs (List.mem_of_mem_take hm)
  cases g with
  | cup i ℓ =>
    simp only [BGenB.bands] at h; split_ifs at h; cases h
    simp only [BGenB.labels, List.mem_singleton] at hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨ht i, hg, hg⟩, hd i⟩
  | cap i =>
    simp only [BGenB.bands] at h; split_ifs at h; cases h
    simp only [List.mem_append, not_or]; exact ⟨ht i, hd _⟩
  | jw i =>
    simp only [BGenB.bands] at h; split_ifs at h; cases h; exact hbs
  | V i x y =>
    simp only [BGenB.bands] at h; split_ifs at h; cases h
    simp only [BGenB.labels, List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨ht i, hg.1, hg.2⟩, hd _⟩
  | W i e =>
    simp only [BGenB.bands] at h; split_ifs at h; cases h
    simp only [BGenB.labels, List.mem_singleton] at hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨ht i, hg⟩, hd _⟩
  | X i d =>
    simp only [BGenB.bands] at h; split_ifs at h with hi; cases h
    have m0 : bs.getD i default ∈ bs := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have m1 : bs.getD (i + 1) (bs.getD i default) ∈ bs := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨ht i, fun he => hbs (he ▸ m1), fun he => hbs (he ▸ m0)⟩, hd _⟩

/-- The strands below a band do not see a label off the bands. -/
theorem strandsBelow_update_fresh {e₀ : L} (ν : L → ℕ) (c : ℕ) {bs : List L} (hbs : e₀ ∉ bs) (i : ℕ) :
    strandsBelow (Function.update ν e₀ c) bs i = strandsBelow ν bs i := by
  unfold strandsBelow
  congr 1
  refine List.map_congr_left fun ℓ hℓ => ?_
  exact Function.update_of_ne (fun (he : ℓ = e₀) => hbs (he ▸ List.mem_of_mem_take hℓ)) _ _

/-- **One generator does not see a label it never meets.** -/
theorem BGenB.op_update_fresh {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) {e₀ : L} (c : ℕ) {bs bs' : List L}
    (g : BGenB L) (h : g.bands bs = some bs') (hbs : e₀ ∉ bs) (hg : e₀ ∉ g.labels) :
    g.op a (Function.update ν e₀ c) bs = g.op a ν bs := by
  have hS := strandsBelow_update_fresh ν c hbs
  have hG : ∀ i, i < bs.length → Function.update ν e₀ c (bs.getD i default) = ν (bs.getD i default) := fun i hi =>
    Function.update_of_ne (fun (he : bs.getD i default = e₀) =>
      hbs (he ▸ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _))) _ _
  have hL : ∀ ℓ ∈ g.labels, Function.update ν e₀ c ℓ = ν ℓ := fun ℓ hℓ =>
    Function.update_of_ne (fun (he : ℓ = e₀) => hg (he ▸ hℓ)) _ _
  cases g with
  | cup i ℓ => simp only [BGenB.op, hS, hL ℓ (by simp [BGenB.labels])]
  | cap i =>
    simp only [BGenB.bands] at h; split_ifs at h with hi
    simp only [BGenB.op, hS, hG i (by omega)]
  | jw i =>
    simp only [BGenB.bands] at h; split_ifs at h with hi
    simp only [BGenB.op, hS, hG i hi]
  | V i x y =>
    simp only [BGenB.bands] at h; split_ifs at h with hi
    simp only [BGenB.op, hS, hG i hi, hL x (by simp [BGenB.labels]), hL y (by simp [BGenB.labels])]
  | W i e =>
    simp only [BGenB.bands] at h; split_ifs at h with hi
    simp only [BGenB.op, hS, hG i (by omega), hG (i + 1) hi, hL e (by simp [BGenB.labels])]
  | X i d =>
    simp only [BGenB.bands] at h; split_ifs at h with hi
    simp only [BGenB.op, hS, hG i (by omega), hG (i + 1) hi]

/-- **A colour of a label the word never meets does not change its operator**: if `e₀` is on none of the bands `bs`
and no generator of a fitting word `w` names it, the operator of `w` is the same under `ν` and under `ν` changed at
`e₀`; nor is `e₀` on the bands it ends on. -/
theorem BWord.evalFrom_update_fresh {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) {e₀ : L} (c : ℕ) (bs : List L)
    (hbs : e₀ ∉ bs) : ∀ (w : BWord L) {bs' : List L}, BWord.bandsFrom bs w = some bs' → (∀ g ∈ w, e₀ ∉ g.labels) →
      e₀ ∉ bs' ∧ BWord.evalFrom a (Function.update ν e₀ c) bs w = BWord.evalFrom a ν bs w
  | [], bs', h, _ => by
    simp only [BWord.bandsFrom, Option.some.injEq] at h
    exact ⟨h ▸ hbs, rfl⟩
  | g :: w, bs'', h, hw => by
    simp only [BWord.bandsFrom] at h
    obtain ⟨bs', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ih1, ih2⟩ :=
      BWord.evalFrom_update_fresh a ν c bs hbs w h1 fun g' hg' => hw g' (List.mem_cons_of_mem _ hg')
    have hg := hw g List.mem_cons_self
    refine ⟨g.not_mem_bands h2 ih1 hg, ?_⟩
    simp only [BWord.evalFrom, ih2, h1, Option.map_some, Option.getD_some, g.op_update_fresh a ν c h2 ih1 hg]

omit [DecidableEq L] in
/-- The bands `bs` with the bands `p`, `p + 1` read off: `bs = bs.take p ++ bs[p] :: bs[p + 1] :: bs.drop (p + 2)`. -/
theorem eq_take_pair_drop {bs : List L} {p : ℕ} (hp : p + 1 < bs.length) :
    bs = bs.take p ++ (bs.getD p default :: bs.getD (p + 1) default :: bs.drop (p + 2)) := by
  have hp0 : p < bs.length := by omega
  have h2 : bs.drop (p + 2) = bs.drop (p + 1 + 1) := rfl
  rw [h2, List.getD_eq_getElem _ _ hp0, List.getD_eq_getElem _ _ hp, ← List.drop_eq_getElem_cons hp,
    ← List.drop_eq_getElem_cons hp0, List.take_append_drop]

omit [DecidableEq L] in
/-- The bands after the dual vertex `W p e` on `bs`, `bs.take p ++ [e] ++ bs.drop (p + 2)`: the band `p` is there, the
bands below it are those of `bs`, the bands above it those of `bs` above `p + 1`, and the band `p` is `e`. -/
theorem fuse_bands_facts {bs : List L} {p : ℕ} (hp : p + 1 < bs.length) (e : L) :
    p < (bs.take p ++ [e] ++ bs.drop (p + 2)).length ∧
      (bs.take p ++ [e] ++ bs.drop (p + 2)).take p = bs.take p ∧
      (bs.take p ++ [e] ++ bs.drop (p + 2)).drop (p + 1) = bs.drop (p + 2) ∧
      (bs.take p ++ [e] ++ bs.drop (p + 2)).getD p default = e := by
  have hl : (bs.take p).length = p := List.length_take_of_le (by omega)
  have hA : bs.take p ++ [e] ++ bs.drop (p + 2) = bs.take p ++ (e :: bs.drop (p + 2)) := by simp
  rw [hA]
  refine ⟨?_, List.take_left' hl, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, hl]; omega
  · have h := List.drop_length_add_append (l₁ := bs.take p) (l₂ := e :: bs.drop (p + 2)) 1
    rw [hl] at h
    simpa using h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]
    simp

omit [DecidableEq L] in
/-- The stop pair `[V p x y, W p e₀]` and the projector pair `[jw p, jw (p + 1)]` have the same bands from any `bs`
with `x`, `y` at `p`, `p + 1`: so the stop word closes exactly when the joined word does. -/
theorem BWord.bandsFrom_stop_eq_jw {x y e₀ : L} {p : ℕ} {bs : List L} (hp : p + 1 < bs.length)
    (hpx : bs.getD p default = x) (hpy : bs.getD (p + 1) default = y) :
    BWord.bandsFrom bs [.V p x y, .W p e₀] = BWord.bandsFrom bs [.jw p, .jw (p + 1)] := by
  have hp0 : p < bs.length := by omega
  obtain ⟨hlen, htk, hdr, -⟩ := fuse_bands_facts hp e₀
  have hs := eq_take_pair_drop hp
  rw [hpx, hpy] at hs
  simp only [BWord.bandsFrom, BGenB.bands, Option.bind_some, hp, hp0, hlen, htk, hdr, ↓reduceIte]
  conv_rhs => rw [hs]
  simp

/-- **Mid-band completeness at the stop of a walk, for band words at a root of unity**: the dual vertex joining the
bands `p`, `p + 1` (labels `x`, `y`) into `e₀`, followed by the vertex splitting `e₀` back into `x`, `y`, summed over
the channels with the inverse bubble coefficient, is the projector pair on the two bands. -/
theorem BWord.closedVal_stop_completeness {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ)
    {e₀ x y : L} {p : ℕ} (T B : BWord L) (hfresh : BWord.FreshRun e₀ T B) (hx : 1 ≤ ν x) (hy : 1 ≤ ν y)
    (hx' : ν x ≤ r - 2) (hy' : ν y ≤ r - 2) {bs : List L} (hB : BWord.bands B = some bs)
    (hpx : bs.getD p default = x) (hpy : bs.getD (p + 1) default = y)
    (hclosed : BWord.bands (T ++ [.jw p, .jw (p + 1)] ++ B) = some [])
    (hadmT : BWord.AdmFrom ν bs T) (hadmB : BWord.AdmFrom ν [] B)
    (hbndT : BWord.BoundFrom ν (r - 2) bs T) (hbndB : BWord.BoundFrom ν (r - 2) [] B) :
    ∑ i ∈ (Finset.range (min (ν x) (ν y) + 1)).filter (fun i => ν x + ν y - i ≤ r - 2),
        (kapRec (qE θ₀) (ν x) (ν y) i)⁻¹ *
          closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i))
            (T ++ [.V p x y, .W p e₀] ++ B)) =
      closedVal (BWord.eval (aHalf θ₀) ν (T ++ [.jw p, .jw (p + 1)] ++ B)) := by
  classical
  set s := strandsBelow ν bs p with hs
  set t := ((bs.drop (p + 2)).map ν).sum with ht
  -- the bands: `B` ends on `bs`, the pair keeps `bs`, `T` closes from `bs`
  have hB0 : BWord.bandsFrom [] B = some bs := by rw [← BWord.bands_eq_bandsFrom]; exact hB
  have hp1 : p + 1 < bs.length := by
    by_contra hn
    rw [BWord.bands_eq_bandsFrom, BWord.bandsFrom_append, hB0, Option.bind_some, BWord.bandsFrom_append] at hclosed
    simp [BWord.bandsFrom, BGenB.bands, hn] at hclosed
  have hPj : BWord.bandsFrom bs [.jw p, .jw (p + 1)] = some bs := by
    simp [BWord.bandsFrom, BGenB.bands, hp1, show p < bs.length by omega]
  have hT0 : BWord.bandsFrom bs T = some [] := by
    rw [BWord.bands_eq_bandsFrom, BWord.bandsFrom_append, hB0, Option.bind_some, BWord.bandsFrom_append, hPj,
      Option.bind_some] at hclosed
    exact hclosed
  have hS : BWord.bandsFrom bs [.V p x y, .W p e₀] = some bs := (BWord.bandsFrom_stop_eq_jw hp1 hpx hpy).trans hPj
  have he₀ : e₀ ∉ bs := hfresh.2.2 bs hB
  have hp0 : p < bs.length := by omega
  have hwin : bandStrands ν bs = s + (ν x + ν y) + t := by
    have h1 := bandStrands_eq ν bs p
    have h2 := sum_drop_eq ν bs hp0
    have h3 := sum_drop_eq ν bs hp1
    have h4 : ((bs.drop (p + 1 + 1)).map ν).sum = t := by rw [ht]
    rw [hpx] at h2
    rw [hpy] at h3
    omega
  have hsb1 : strandsBelow ν bs (p + 1) = ν x + s := by
    have h1 := bandStrands_eq ν bs p
    have h2 := bandStrands_eq ν bs (p + 1)
    have h3 := sum_drop_eq ν bs hp0
    rw [hpx] at h3
    omega
  -- the pair: the projectors are `sh s (Qab)`, the stop of channel `i` is `sh s (Vop * Wop)`
  have hpair : ∀ θ, BWord.evalFrom (aHalf θ) ν bs [.jw p, .jw (p + 1)] = sh s (Qab (qE θ) (ν x) (ν y)) := by
    intro θ
    simp only [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, Option.bind_some, hp1, ↓reduceIte, Option.map_some,
      Option.getD_some, mul_one, BGenB.op, hpx, hpy, aHalf_sq, Qab, sh_mul, sh_jwAt, ← hs, hsb1, zero_add]
  have hstop : ∀ i, i ≤ min (ν x) (ν y) →
      BWord.evalFrom (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) bs [.V p x y, .W p e₀] =
        sh s (Vop (qE θ₀) (ν x) (ν y) i * Wop (qE θ₀) (ν x) (ν y) i) := by
    -- `W p e₀` on `bs` then `V p x y` on `bs.take p ++ [e₀] ++ bs.drop (p + 2)`; the channel index is
    -- `(ν x + ν y - (ν x + ν y - 2 i)) / 2 = i` on both; `x, y ≠ e₀` since they are on `bs` (`he₀`)
    intro i hi
    obtain ⟨hix, hiy⟩ := le_min_iff.mp hi
    clear hi
    have hxm : x ∈ bs := by rw [← hpx, List.getD_eq_getElem _ _ hp0]; exact List.getElem_mem hp0
    have hym : y ∈ bs := by rw [← hpy, List.getD_eq_getElem _ _ hp1]; exact List.getElem_mem hp1
    have hxe : x ≠ e₀ := fun h => he₀ (h ▸ hxm)
    have hye : y ≠ e₀ := fun h => he₀ (h ▸ hym)
    obtain ⟨-, htk, -, hget⟩ := fuse_bands_facts hp1 e₀
    have hsb0 : strandsBelow (Function.update ν e₀ (ν x + ν y - 2 * i)) bs p = s := by
      rw [strandsBelow_update_fresh ν _ he₀ p, hs]
    have hsbW : strandsBelow (Function.update ν e₀ (ν x + ν y - 2 * i)) (bs.take p ++ [e₀] ++ bs.drop (p + 2)) p =
        s := by
      rw [← hsb0]
      unfold strandsBelow
      rw [htk]
    have hch : (ν x + ν y - (ν x + ν y - 2 * i)) / 2 = i := by omega
    simp only [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, Option.bind_some, hp1, ↓reduceIte, Option.map_some,
      Option.getD_some, mul_one, BGenB.op, hsb0, hsbW, hget, hpx, hpy, Function.update_of_ne hxe,
      Function.update_of_ne hye, Function.update_self, aHalf_sq, hch, sh_mul]
  -- the words above and below do not see the channel colour
  have hTf : ∀ c, BWord.evalFrom (aHalf θ₀) (Function.update ν e₀ c) bs T = BWord.evalFrom (aHalf θ₀) ν bs T :=
    fun c => (BWord.evalFrom_update_fresh (aHalf θ₀) ν c bs he₀ T hT0 hfresh.1).2
  have hBf : ∀ c, BWord.eval (aHalf θ₀) (Function.update ν e₀ c) B = BWord.eval (aHalf θ₀) ν B := fun c => by
    rw [BWord.eval_eq_evalFrom, BWord.eval_eq_evalFrom]
    exact (BWord.evalFrom_update_fresh (aHalf θ₀) ν c [] (List.not_mem_nil) B hB0 hfresh.2.1).2
  -- split both sides
  have hsplit : ∀ (ν' : L → ℕ) (P : BWord L), BWord.bandsFrom bs P = some bs →
      BWord.eval (aHalf θ₀) ν' (T ++ P ++ B) =
        BWord.evalFrom (aHalf θ₀) ν' bs T * BWord.evalFrom (aHalf θ₀) ν' bs P * BWord.eval (aHalf θ₀) ν' B :=
    fun ν' P hP => by rw [BWord.eval_append _ _ _ hB, BWord.evalFrom_append _ _ T hP]
  rw [hsplit ν _ hPj, hpair θ₀]
  -- continuity of `T` and `B` in the angle, on every window
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hbT : BWord.BoundFrom ν (r - 1) bs T := hbndT.mono (by omega)
  have hbB : BWord.BoundFrom ν (r - 1) [] B := hbndB.mono (by omega)
  have key := closedVal_mid_band_Qab_root hθ₀ hr (s := s) (t := t) hx hy hx' hy'
    (T := fun θ => BWord.evalFrom (aHalf θ) ν bs T) (B := fun θ => BWord.eval (aHalf θ) ν B)
    (fun θ => by
      have := BWord.isTLWord_evalFrom (aHalf θ) ν bs T hT0 hadmT
      rw [aHalf_sq, hwin] at this; simpa [bandStrands] using this)
    (fun θ => by
      have := BWord.isTLWord_evalFrom (aHalf θ) ν [] B hB0 hadmB
      rw [aHalf_sq, hwin, ← BWord.eval_eq_evalFrom] at this; simpa [bandStrands] using this)
    (fun w => by
      have := BWord.entryCont_evalFrom θ₀ hd ν bs w T hT0 hadmT hbT
      rw [hwin] at this; simpa [bandStrands] using this)
    (fun w => by
      have := BWord.entryCont_evalFrom θ₀ hd ν [] w B hB0 hadmB hbB
      simp only [← BWord.eval_eq_evalFrom] at this
      rw [hwin] at this; simpa [bandStrands, add_comm] using this)
  rw [key]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ min (ν x) (ν y) := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  rw [hsplit _ _ hS, hTf, hBf, hstop i hi']

/-- The kinds of steps of the walk of a vertex along its stem. -/
inductive WalkKind
  /-- past a generator on other bands -/
  | interchange
  /-- past a turn of the stem; the vertex changes type -/
  | turn
  /-- an end vertex put into stem form by a box move -/
  | endBox
  /-- past a crossing of the stem; only at a crossing marked passable -/
  | cross

/-! ### The walk as window rewrites of a tagged word

A walk word is a band word whose generators carry a tag; the tag `true` marks a crossing descended from the leg
crossings of the one crossed glued slot (the seeds). Every step rewrites one window `u` of the word into `u'`, both at
the band position `p` of the window: an interchange of two generators on disjoint bands (I), a turn of the walking
vertex around a cup or a cap (T), a box move (E), or the passage of the walking vertex through a crossing of its stem
(N), allowed only at a tagged crossing, whose two crossings it creates are tagged. -/

/-- A walk word: a band word whose generators carry a tag (`true`: a crossing descended from the seeds). -/
abbrev TWord (L : Type*) := List (BGenB L × Bool)

/-- The band word of a walk word. -/
def TWord.erase (w : TWord L) : BWord L := w.map Prod.fst

/-- The walk word moved up by `n` band positions, tags kept. -/
def TWord.shiftPos (n : ℕ) (w : TWord L) : TWord L := w.map fun g => (g.1.shiftPos n, g.2)

/-- Only crossings are tagged. -/
def TWord.TagsOnX (w : TWord L) : Prop := ∀ g ∈ w, g.2 = true → ∃ i d, g.1 = .X i d

/-- The bands after a generator, failing also when a cap closes two bands of different labels. -/
def BGenB.bandsStrict : BGenB L → List L → Option (List L)
  | .cap i, bs => if bs.getD i default = bs.getD (i + 1) default then BGenB.bands (.cap i) bs else none
  | g, bs => g.bands bs

/-- The bands after a band word with the label check of `BGenB.bandsStrict` at every cap. -/
def BWord.bandsStrictFrom (bs : List L) : BWord L → Option (List L)
  | [] => some bs
  | g :: w => (BWord.bandsStrictFrom bs w).bind g.bandsStrict

/-- **The windows of the walk**, at band position `0`, with the bands entering them from below. Untagged
generators carry `false`; an N window consumes a tagged crossing and creates two. -/
inductive WalkRule : WalkKind → List L → TWord L → TWord L → Prop
  | t1 (x y e : L) : WalkRule .turn [] [(.V 1 x y, false), (.cup 0 e, false)]
      [(.W 0 e, false), (.cup 1 x, false), (.cup 0 y, false)]
  | t2 (x y e : L) : WalkRule .turn [] [(.V 0 x y, false), (.cup 0 e, false)]
      [(.W 2 e, false), (.cup 1 y, false), (.cup 0 x, false)]
  | t3 (x y e : L) : WalkRule .turn [x, y, e] [(.cap 0, false), (.W 0 e, false)]
      [(.cap 0, false), (.cap 1, false), (.V 2 y x, false)]
  | t4 (x y e : L) : WalkRule .turn [e, x, y] [(.cap 0, false), (.W 1 e, false)]
      [(.cap 0, false), (.cap 1, false), (.V 0 y x, false)]
  | n1 (x y e c : L) (d : Bool) : WalkRule .cross [e, c] [(.V 1 x y, false), (.X 0 d, true)]
      [(.X 0 d, true), (.X 1 d, true), (.V 0 x y, false)]
  | n2 (x y e c : L) (d : Bool) : WalkRule .cross [c, e] [(.V 0 x y, false), (.X 0 d, true)]
      [(.X 1 d, true), (.X 0 d, true), (.V 1 x y, false)]
  | n3 (x y e c : L) (d : Bool) : WalkRule .cross [x, y, c] [(.X 0 d, true), (.W 0 e, false)]
      [(.W 1 e, false), (.X 0 d, true), (.X 1 d, true)]
  | n4 (x y e c : L) (d : Bool) : WalkRule .cross [c, x, y] [(.X 0 d, true), (.W 1 e, false)]
      [(.W 0 e, false), (.X 1 d, true), (.X 0 d, true)]
  | j1 (ℓ : L) : WalkRule .endBox [ℓ] [(.cap 0, false), (.jw 1, false), (.cup 1 ℓ, false)] [(.jw 0, false)]
  | j2 (ℓ : L) : WalkRule .endBox [ℓ] [(.cap 1, false), (.jw 1, false), (.cup 0 ℓ, false)] [(.jw 0, false)]
  | v1 (x y e : L) : WalkRule .endBox [x, e] [(.cap 0, false), (.V 1 x y, false)] [(.W 0 y, false)]
  | interchange {l l' r r' : List L} (u v : TWord L) (hu : BWord.bandsFrom l u.erase = some l')
      (hv : BWord.bandsFrom r v.erase = some r') :
      WalkRule .interchange (l ++ r) (v.shiftPos l'.length ++ u) (u ++ v.shiftPos l.length)

/-- **One step of the walk**: a window of `w` at band position `p`, on the bands `l ++ bs ++ r` with `|l| = p`, is
rewritten by a walk rule, in either direction. -/
def WalkStep (κ : WalkKind) (w w' : TWord L) : Prop :=
  ∃ (A B u u' : TWord L) (l bs r : List L), (WalkRule κ bs u u' ∨ WalkRule κ bs u' u) ∧
    BWord.bands B.erase = some (l ++ bs ++ r) ∧
    w = A ++ u.shiftPos l.length ++ B ∧ w' = A ++ u'.shiftPos l.length ++ B

/-- A walk: finitely many steps. -/
def Walk : TWord L → TWord L → Prop := Relation.ReflTransGen fun w w' => ∃ κ, WalkStep κ w w'

omit [DecidableEq L] in
/-- Erasing the tags commutes with moving the word up. -/
@[simp] theorem TWord.erase_shiftPos (n : ℕ) (w : TWord L) : (w.shiftPos n).erase = w.erase.shiftPos n := by
  simp [TWord.erase, TWord.shiftPos, BWord.shiftPos, Function.comp_def]

omit [Inhabited L] [DecidableEq L] in
/-- Erasing the tags of a concatenation. -/
@[simp] theorem TWord.erase_append (w w' : TWord L) : (w ++ w').erase = w.erase ++ w'.erase := List.map_append ..

omit [DecidableEq L] in
/-- A window and its rewrite run from the same bands to the same bands. -/
theorem WalkRule.bands_spec {κ : WalkKind} {bs : List L} {u u' : TWord L} (h : WalkRule κ bs u u') :
    ∃ out, BWord.bandsFrom bs u.erase = some out ∧ BWord.bandsFrom bs u'.erase = some out := by
  cases h with
  | @interchange l l' r r' u v hu hv =>
    have a1 : BWord.bandsFrom (l ++ r) u.erase = some (l' ++ r) := by
      simpa using BWord.bandsFrom_shiftPos [] r hu
    have a2 : BWord.bandsFrom (l' ++ r) (v.erase.shiftPos l'.length) = some (l' ++ r') := by
      simpa using BWord.bandsFrom_shiftPos l' [] hv
    have b1 : BWord.bandsFrom (l ++ r) (v.erase.shiftPos l.length) = some (l ++ r') := by
      simpa using BWord.bandsFrom_shiftPos l [] hv
    have b2 : BWord.bandsFrom (l ++ r') u.erase = some (l' ++ r') := by
      simpa using BWord.bandsFrom_shiftPos [] r' hu
    refine ⟨l' ++ r', ?_, ?_⟩ <;>
      simp only [TWord.erase_append, TWord.erase_shiftPos, BWord.bandsFrom_append, a1, a2, b1, b2, Option.bind_some]
  | _ => exact ⟨_, by simp [TWord.erase, BWord.bandsFrom, BGenB.bands]; rfl, by simp [TWord.erase, BWord.bandsFrom, BGenB.bands]⟩

omit [DecidableEq L] in
/-- **A walk rule keeps the bands.** -/
theorem WalkRule.bandsFrom_eq {κ : WalkKind} {bs : List L} {u u' : TWord L} (h : WalkRule κ bs u u')
    (l r : List L) :
    BWord.bandsFrom (l ++ bs ++ r) (u.shiftPos l.length).erase =
      BWord.bandsFrom (l ++ bs ++ r) (u'.shiftPos l.length).erase := by
  obtain ⟨out, h1, h2⟩ := h.bands_spec
  rw [TWord.erase_shiftPos, TWord.erase_shiftPos, BWord.bandsFrom_shiftPos l r h1, BWord.bandsFrom_shiftPos l r h2]

omit [DecidableEq L] in
/-- **A generator moved up has the same conditions**, where it is defined on its own bands. -/
theorem BGenB.adm_shiftPos (ν : L → ℕ) (pre post : List L) {bs bs' : List L} (g : BGenB L)
    (h : g.bands bs = some bs') : (g.shiftPos pre.length).Adm ν (pre ++ bs ++ post) ↔ g.Adm ν bs := by
  have e : ∀ j, j < bs.length → (pre ++ bs ++ post).getD (pre.length + j) default = bs.getD j default := by
    intro j hj
    rw [List.append_assoc, getD_length_add_append, List.getD_append _ _ _ _ hj]
  cases g with
  | cap i =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    simp only [BGenB.shiftPos, BGenB.Adm, show pre.length + i + 1 = pre.length + (i + 1) by omega, e i (by omega),
      e (i + 1) hi]
  | V i x y =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    simp only [BGenB.shiftPos, BGenB.Adm, e i hi]
  | W i e' =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    simp only [BGenB.shiftPos, BGenB.Adm, show pre.length + i + 1 = pre.length + (i + 1) by omega, e i (by omega),
      e (i + 1) hi]
  | _ => simp [BGenB.shiftPos, BGenB.Adm]

omit [DecidableEq L] in
/-- **A word moved up has the same conditions**, where it is defined on its own bands. -/
theorem BWord.admFrom_shiftPos (ν : L → ℕ) (pre post : List L) {bs : List L} :
    ∀ {bs' : List L} {u : BWord L}, BWord.bandsFrom bs u = some bs' →
      (BWord.AdmFrom ν (pre ++ bs ++ post) (u.shiftPos pre.length) ↔ BWord.AdmFrom ν bs u)
  | _, [], _ => by simp [BWord.AdmFrom]
  | bs', g :: u, h => by
    simp only [BWord.bandsFrom] at h
    obtain ⟨m, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    rw [BWord.shiftPos_cons]
    simp only [BWord.AdmFrom, BWord.admFrom_shiftPos ν pre post h₁, BWord.bandsFrom_shiftPos pre post h₁, h₁,
      Option.some.injEq, forall_eq', BGenB.adm_shiftPos ν pre post g h₂]

omit [DecidableEq L] in
/-- The conditions of a concatenation include those of its first part. -/
theorem BWord.AdmFrom.of_append {ν : L → ℕ} {bs : List L} :
    ∀ {w u : BWord L}, BWord.AdmFrom ν bs (w ++ u) → BWord.AdmFrom ν bs u
  | [], _, h => h
  | _ :: w, _, h => BWord.AdmFrom.of_append (w := w) h.1

omit [DecidableEq L] in
/-- A colour bound bounds the starting bands. -/
theorem BWord.BoundFrom.start {ν : L → ℕ} {N : ℕ} {bs : List L} :
    ∀ {w : BWord L}, BWord.BoundFrom ν N bs w → ∀ ℓ ∈ bs, ν ℓ ≤ N
  | [], h => h
  | _ :: _, h => BWord.BoundFrom.start h.1

omit [DecidableEq L] in
/-- **A colour bound of a word moved up bounds the word**, where it is defined on its own bands. -/
theorem BWord.BoundFrom.of_shiftPos {ν : L → ℕ} {N : ℕ} (pre post : List L) {bs : List L} :
    ∀ {bs' : List L} {u : BWord L}, BWord.bandsFrom bs u = some bs' →
      BWord.BoundFrom ν N (pre ++ bs ++ post) (u.shiftPos pre.length) → BWord.BoundFrom ν N bs u
  | _, [], _, hb => by
    simp only [BWord.shiftPos_nil, BWord.BoundFrom] at hb ⊢
    exact fun ℓ hℓ => hb ℓ (by simp [hℓ])
  | bs', g :: u, h, hb => by
    simp only [BWord.bandsFrom] at h
    obtain ⟨m, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    rw [BWord.shiftPos_cons] at hb
    refine ⟨BWord.BoundFrom.of_shiftPos pre post h₁ hb.1, fun m' m'' hm hg ℓ hℓ => ?_⟩
    rw [h₁, Option.some.injEq] at hm
    subst hm
    exact hb.2 _ _ (BWord.bandsFrom_shiftPos pre post h₁) (BGenB.bands_shiftPos pre post g hg) ℓ (by simp [hℓ])

omit [DecidableEq L] in
/-- A colour bound of a concatenation includes that of its first part. -/
theorem BWord.BoundFrom.of_append {ν : L → ℕ} {N : ℕ} {bs : List L} :
    ∀ {w u : BWord L}, BWord.BoundFrom ν N bs (w ++ u) → BWord.BoundFrom ν N bs u
  | [], _, h => h
  | _ :: w, _, h => BWord.BoundFrom.of_append (w := w) h.1

omit [DecidableEq L] in
/-- A colour bound bounds the final bands. -/
theorem BWord.BoundFrom.finish {ν : L → ℕ} {N : ℕ} {bs : List L} :
    ∀ {u : BWord L} {m : List L}, BWord.BoundFrom ν N bs u → BWord.bandsFrom bs u = some m → ∀ ℓ ∈ m, ν ℓ ≤ N
  | [], m, h, hm => by
    simp only [BWord.bandsFrom, Option.some.injEq] at hm
    subst hm; exact h
  | g :: u, m, h, hm => by
    simp only [BWord.bandsFrom] at hm
    obtain ⟨m₀, h₁, h₂⟩ := Option.bind_eq_some_iff.mp hm
    exact h.2 m₀ m h₁ h₂

omit [DecidableEq L] in
/-- A colour bound of `w ++ u` bounds `w` from the bands after `u`. -/
theorem BWord.BoundFrom.append_left {ν : L → ℕ} {N : ℕ} {bs m : List L} :
    ∀ {w u : BWord L}, BWord.BoundFrom ν N bs (w ++ u) → BWord.bandsFrom bs u = some m → BWord.BoundFrom ν N m w
  | [], _, h, hm => h.finish hm
  | _ :: w, _, h, hm => ⟨BWord.BoundFrom.append_left (w := w) h.1 hm, fun b b' hb hg => h.2 b b' (by
      show BWord.bandsFrom bs (w ++ _) = _; rw [BWord.bandsFrom_append, hm, Option.bind_some]; exact hb) hg⟩

omit [DecidableEq L] in
/-- The conditions of `w ++ u` include those of `w` from the bands after `u`. -/
theorem BWord.AdmFrom.append_left {ν : L → ℕ} {bs m : List L} :
    ∀ {w u : BWord L}, BWord.AdmFrom ν bs (w ++ u) → BWord.bandsFrom bs u = some m → BWord.AdmFrom ν m w
  | [], _, _, _ => trivial
  | _ :: w, _, h, hm => ⟨BWord.AdmFrom.append_left (w := w) h.1 hm, fun b hb => h.2 b (by
      show BWord.bandsFrom bs (w ++ _) = _; rw [BWord.bandsFrom_append, hm, Option.bind_some]; exact hb)⟩

section Turns

/-! ### The turns of the walk

A vertex on a leg of a cup, or a dual vertex closed by a cap, turns into the other kind of vertex. Each turn is a
chain of the library's moves: the vertex turn of `BandVertexTurn.lean`, far commutation, a zig-zag, and a box move of
`BandBoxRewrite.lean`. All four are numerically checked in both senses beforehand; here they are proved. -/

variable {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ)

omit [DecidableEq L] in
/-- **T1**: a vertex on the right leg of a cup is the dual vertex on two cups. -/
theorem BWord.evalFrom_turnCupRight (x y e : L) (hp : Even (ν x + ν y + ν e)) (h1 : ν x ≤ ν y + ν e)
    (h2 : ν y ≤ ν x + ν e) (h3 : ν e ≤ ν x + ν y)
    (hd : ∀ j, j < max (ν x) (max (ν y) (ν e)) → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν [] [.V 1 x y, .cup 0 e] = BWord.evalFrom a ν [] [.W 0 e, .cup 1 x, .cup 0 y] := by
  have s1 : BWord.evalFrom a ν [e, e] [.V 1 x y] = BWord.evalFrom a ν [e, e] [.cap 1, .W 2 e, .cup 3 x, .cup 2 y] := by
    simpa using (BWord.evalFrom_turnVW a ν [e] [] e y x (i := 1) rfl
      (by rwa [show ν e + ν y + ν x = ν x + ν y + ν e by ring]) (by omega) (by omega) (by omega)
      (fun j hj => hd j (by omega))).symm
  have s1b : BWord.bandsFrom [e, e] [.V 1 x y] = BWord.bandsFrom [e, e] [.cap 1, .W 2 e, .cup 3 x, .cup 2 y] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have e1 := BWord.evalFrom_rewrite_mid a ν (bs := []) (B := [.cup 0 e]) (by simp [BWord.bandsFrom, BGenB.bands])
    s1b s1 []
  have hu : BWord.bandsFrom ([] : List L) [.cup 0 e] = some [e, e] := by simp [BWord.bandsFrom, BGenB.bands]
  have hv : BWord.bandsFrom ([] : List L) [.W 0 e, .cup 1 x, .cup 0 y] = some [e, x, y] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have ha : BWord.AdmFrom ν ([] : List L) [.cup 0 e] := by simp [BWord.AdmFrom, BGenB.Adm]
  have e2 := BWord.evalFrom_rewrite a ν (BWord.bandsFrom_farComm [] hu hv) (BWord.evalFrom_farComm a ν [] hu ha hv)
    [.cap 1]
  have z : BWord.evalFrom a ν [e, x, y] [.cap 1, .cup 0 e] = BWord.evalFrom a ν [e, x, y] [] := by
    simpa using BWord.evalFrom_zigR a ν [] [x, y] e (i := 0) rfl
  have zb : BWord.bandsFrom [e, x, y] [.cap 1, .cup 0 e] = BWord.bandsFrom [e, x, y] [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have e3 := BWord.evalFrom_rewrite_mid a ν (bs := []) (B := [.W 0 e, .cup 1 x, .cup 0 y]) hv zb z []
  simp only [List.nil_append, List.cons_append, List.append_nil, BWord.shiftPos, List.map, BGenB.shiftPos,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_zero, Nat.zero_add] at e1 e2 e3
  exact e1.trans (e2.trans e3)

omit [DecidableEq L] in
/-- **The cup rotation**: a vertex on the right leg of the cup of `e` is the vertex on the left leg of the cup of
`y`, the three outputs `e, x, y` kept. -/
theorem BWord.evalFrom_rotCup (x y e : L) (hp : Even (ν x + ν y + ν e)) (h1 : ν x ≤ ν y + ν e)
    (h2 : ν y ≤ ν x + ν e) (h3 : ν e ≤ ν x + ν y)
    (hd : ∀ j, j < max (ν x) (max (ν y) (ν e)) → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν [] [.V 1 x y, .cup 0 e] = BWord.evalFrom a ν [] [.V 0 e x, .cup 0 y] := by
  have w : BWord.evalFrom a ν [y, y] [.W 0 e, .cup 1 x] = BWord.evalFrom a ν [y, y] [.V 0 e x] := by
    simpa using BWord.evalFrom_boxW2 a ν [] [y] y x e (i := 0) rfl
      (by rwa [show ν y + ν x + ν e = ν x + ν y + ν e by ring]) (by omega) (by omega) (by omega)
      (fun j hj => hd j (by omega))
  have wb : BWord.bandsFrom [y, y] [.W 0 e, .cup 1 x] = BWord.bandsFrom [y, y] [.V 0 e x] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have e1 := BWord.evalFrom_rewrite_mid a ν (bs := []) (B := [.cup 0 y]) (by simp [BWord.bandsFrom, BGenB.bands])
    wb w []
  simp only [List.nil_append, List.cons_append] at e1
  exact (BWord.evalFrom_turnCupRight a ν x y e hp h1 h2 h3 hd).trans e1

omit [DecidableEq L] in
/-- **T2**: a vertex on the left leg of a cup is the dual vertex on two cups. -/
theorem BWord.evalFrom_turnCupLeft (x y e : L) (hp : Even (ν x + ν y + ν e)) (h1 : ν x ≤ ν y + ν e)
    (h2 : ν y ≤ ν x + ν e) (h3 : ν e ≤ ν x + ν y)
    (hd : ∀ j, j < max (ν x) (max (ν y) (ν e)) → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν [] [.V 0 x y, .cup 0 e] = BWord.evalFrom a ν [] [.W 2 e, .cup 1 y, .cup 0 x] := by
  have r := BWord.evalFrom_rotCup a ν y e x (by rwa [show ν y + ν e + ν x = ν x + ν y + ν e by ring]) (by omega)
    (by omega) (by omega) (fun j hj => hd j (by omega))
  have w : BWord.evalFrom a ν [x, x] [.V 1 y e] = BWord.evalFrom a ν [x, x] [.W 2 e, .cup 1 y] := by
    simpa using (BWord.evalFrom_boxW1 a ν [x] [] y x e (i := 1) rfl
      (by rwa [show ν y + ν x + ν e = ν x + ν y + ν e by ring]) (by omega) (by omega) (by omega)
      (fun j hj => hd j (by omega))).symm
  have wb : BWord.bandsFrom [x, x] [.V 1 y e] = BWord.bandsFrom [x, x] [.W 2 e, .cup 1 y] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have e1 := BWord.evalFrom_rewrite_mid a ν (bs := []) (B := [.cup 0 x]) (by simp [BWord.bandsFrom, BGenB.bands])
    wb w []
  simp only [List.nil_append, List.cons_append] at e1
  exact r.symm.trans e1

omit [DecidableEq L] in
/-- **The cap rotation**: on the bands `x, y, e`, joining `x, y` into `e` and closing the two `e` is joining `y, e`
into `x` and closing the two `x`. -/
theorem BWord.evalFrom_rotCap (x y e : L) (hp : Even (ν x + ν y + ν e)) (h1 : ν x ≤ ν y + ν e)
    (h2 : ν y ≤ ν x + ν e) (h3 : ν e ≤ ν x + ν y)
    (hd : ∀ j, j < max (ν x) (max (ν y) (ν e)) → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν [x, y, e] [.cap 0, .W 0 e] = BWord.evalFrom a ν [x, y, e] [.cap 0, .W 1 x] := by
  -- the left side: the dual vertex bent into a vertex
  have l1 : BWord.evalFrom a ν [x, y, e] [.W 0 e] = BWord.evalFrom a ν [x, y, e] [.cap 1, .V 0 e y] := by
    simpa using (BWord.evalFrom_boxV2 a ν [] [e] e y x (i := 0) rfl
      (by rwa [show ν e + ν y + ν x = ν x + ν y + ν e by ring]) (by omega) (by omega) (by omega)
      (fun j hj => hd j (by omega))).symm
  have l1b : BWord.bandsFrom [x, y, e] [.W 0 e] = BWord.bandsFrom [x, y, e] [.cap 1, .V 0 e y] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have L1 := BWord.evalFrom_rewrite a ν l1b l1 [.cap 0]
  -- the right side: the vertex turn, far commutation and a zig-zag
  have r1 : BWord.evalFrom a ν [x, y, e] [.W 1 x] =
      BWord.evalFrom a ν [x, y, e] [.cap 2, .cap 3, .V 2 e y, .cup 1 x] := by
    simpa using (BWord.evalFrom_turnWV a ν [x] [] y e x (i := 1) rfl
      (by rwa [show ν y + ν e + ν x = ν x + ν y + ν e by ring]) (by omega) (by omega) (by omega)
      (fun j hj => hd j (by omega))).symm
  have r1b : BWord.bandsFrom [x, y, e] [.W 1 x] = BWord.bandsFrom [x, y, e] [.cap 2, .cap 3, .V 2 e y, .cup 1 x] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have R1 := BWord.evalFrom_rewrite a ν r1b r1 [.cap 0]
  have hu : BWord.bandsFrom [x, x] [.cap 0] = some [] := by simp [BWord.bandsFrom, BGenB.bands]
  have hv : BWord.bandsFrom [x, y, e] [.cap 0, .cap 1, .V 0 e y] = some [] := by simp [BWord.bandsFrom, BGenB.bands]
  have ha : BWord.AdmFrom ν [x, x] [.cap 0] := by simp [BWord.AdmFrom, BGenB.Adm, BWord.bandsFrom]
  have R2 := BWord.evalFrom_rewrite_mid a ν (bs := [x, y, e]) (B := [.cup 1 x])
    (by simp [BWord.bandsFrom, BGenB.bands]) (BWord.bandsFrom_farComm [] hu hv)
    (BWord.evalFrom_farComm a ν [] hu ha hv) []
  have z : BWord.evalFrom a ν [x, y, e] [.cap 0, .cup 1 x] = BWord.evalFrom a ν [x, y, e] [] := by
    simpa using BWord.evalFrom_zigL a ν [] [y, e] x (i := 0) rfl
  have zb : BWord.bandsFrom [x, y, e] [.cap 0, .cup 1 x] = BWord.bandsFrom [x, y, e] [] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have R3 := BWord.evalFrom_rewrite a ν zb z [.cap 0, .cap 1, .V 0 e y]
  simp only [List.nil_append, List.cons_append, List.append_nil, BWord.shiftPos, List.map,
    BGenB.shiftPos, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_zero, Nat.zero_add] at L1 R1 R2 R3
  exact L1.trans (R3.symm.trans (R2.trans R1.symm))

omit [DecidableEq L] in
/-- **T3**: a dual vertex capped on its right is a vertex under two caps. -/
theorem BWord.evalFrom_turnCapRight (x y e : L) (hp : Even (ν x + ν y + ν e)) (h1 : ν x ≤ ν y + ν e)
    (h2 : ν y ≤ ν x + ν e) (h3 : ν e ≤ ν x + ν y)
    (hd : ∀ j, j < max (ν x) (max (ν y) (ν e)) → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν [x, y, e] [.cap 0, .W 0 e] = BWord.evalFrom a ν [x, y, e] [.cap 0, .cap 1, .V 2 y x] := by
  have v : BWord.evalFrom a ν [x, y, e] [.W 1 x] = BWord.evalFrom a ν [x, y, e] [.cap 1, .V 2 y x] := by
    simpa using (BWord.evalFrom_boxV1 a ν [x] [] y x e (i := 1) rfl
      (by rwa [show ν y + ν x + ν e = ν x + ν y + ν e by ring]) (by omega) (by omega) (by omega)
      (fun j hj => hd j (by omega))).symm
  have vb : BWord.bandsFrom [x, y, e] [.W 1 x] = BWord.bandsFrom [x, y, e] [.cap 1, .V 2 y x] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have e1 := BWord.evalFrom_rewrite a ν vb v [.cap 0]
  simp only [List.cons_append, List.nil_append] at e1
  exact (BWord.evalFrom_rotCap a ν x y e hp h1 h2 h3 hd).trans e1

omit [DecidableEq L] in
/-- **T4**: a dual vertex capped on its left is a vertex under two caps. -/
theorem BWord.evalFrom_turnCapLeft (x y e : L) (hp : Even (ν x + ν y + ν e)) (h1 : ν x ≤ ν y + ν e)
    (h2 : ν y ≤ ν x + ν e) (h3 : ν e ≤ ν x + ν y)
    (hd : ∀ j, j < max (ν x) (max (ν y) (ν e)) → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν [e, x, y] [.cap 0, .W 1 e] = BWord.evalFrom a ν [e, x, y] [.cap 0, .cap 1, .V 0 y x] := by
  have r := BWord.evalFrom_rotCap a ν e x y (by rwa [show ν e + ν x + ν y = ν x + ν y + ν e by ring]) (by omega)
    (by omega) (by omega) (fun j hj => hd j (by omega))
  have v : BWord.evalFrom a ν [e, x, y] [.W 0 y] = BWord.evalFrom a ν [e, x, y] [.cap 1, .V 0 y x] := by
    simpa using (BWord.evalFrom_boxV2 a ν [] [y] y x e (i := 0) rfl
      (by rwa [show ν y + ν x + ν e = ν x + ν y + ν e by ring]) (by omega) (by omega) (by omega)
      (fun j hj => hd j (by omega))).symm
  have vb : BWord.bandsFrom [e, x, y] [.W 0 y] = BWord.bandsFrom [e, x, y] [.cap 1, .V 0 y x] := by
    simp [BWord.bandsFrom, BGenB.bands]
  have e1 := BWord.evalFrom_rewrite a ν vb v [.cap 0]
  simp only [List.cons_append, List.nil_append] at e1
  exact r.symm.trans e1

end Turns

omit [DecidableEq L] in
/-- **A walk rule keeps the value of its window**, for every colouring under which the window is admissible, with
the quantum dimensions nonzero up to its largest colour. The turns are the vertex-turn identities of
`BandVertexTurn.lean` bent by zig-zags; the passes are `BWord.evalFrom_passUp` and `BWord.evalFrom_passDown` with a
one-generator block; the box moves are those of `BandBoxRewrite.lean`; the interchange is far commutation. -/
theorem WalkRule.evalFrom_window {k : Type*} [Field k] {κ : WalkKind} {bs : List L} {u u' : TWord L}
    (h : WalkRule κ bs u u') (a : kˣ) (ν : L → ℕ) {N : ℕ} (hadm : BWord.AdmFrom ν bs u.erase)
    (hbnd : BWord.BoundFrom ν N bs u.erase) (hd : ∀ j, j ≤ N → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν bs u.erase = BWord.evalFrom a ν bs u'.erase := by
  have hs := hbnd.start
  cases h with
  | t1 x y e =>
    obtain ⟨f, h1, h2, h3⟩ : ∃ f, f ≤ ν x ∧ f ≤ ν y ∧ ν e + 2 * f = ν x + ν y := by
      simpa [TWord.erase, BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm] using hadm
    have hb := BWord.BoundFrom.finish hbnd (m := [e, x, y]) (by simp [TWord.erase, BWord.bandsFrom, BGenB.bands])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
    simpa [TWord.erase] using BWord.evalFrom_turnCupRight a ν x y e ⟨ν e + f, by omega⟩ (by omega) (by omega)
      (by omega) (fun j hj => hd j (by omega))
  | t2 x y e =>
    obtain ⟨f, h1, h2, h3⟩ : ∃ f, f ≤ ν x ∧ f ≤ ν y ∧ ν e + 2 * f = ν x + ν y := by
      simpa [TWord.erase, BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm] using hadm
    have hb := BWord.BoundFrom.finish hbnd (m := [x, y, e]) (by simp [TWord.erase, BWord.bandsFrom, BGenB.bands])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
    simpa [TWord.erase] using BWord.evalFrom_turnCupLeft a ν x y e ⟨ν e + f, by omega⟩ (by omega) (by omega)
      (by omega) (fun j hj => hd j (by omega))
  | t3 x y e =>
    obtain ⟨f, h1, h2, h3⟩ : ∃ f, f ≤ ν x ∧ f ≤ ν y ∧ ν e + 2 * f = ν x + ν y := by
      simpa [TWord.erase, BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm] using hadm
    have hb := hs
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
    simpa [TWord.erase] using BWord.evalFrom_turnCapRight a ν x y e ⟨ν e + f, by omega⟩ (by omega) (by omega)
      (by omega) (fun j hj => hd j (by omega))
  | t4 x y e =>
    obtain ⟨f, h1, h2, h3⟩ : ∃ f, f ≤ ν x ∧ f ≤ ν y ∧ ν e + 2 * f = ν x + ν y := by
      simpa [TWord.erase, BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm] using hadm
    have hb := hs
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
    simpa [TWord.erase] using BWord.evalFrom_turnCapLeft a ν x y e ⟨ν e + f, by omega⟩ (by omega) (by omega)
      (by omega) (fun j hj => hd j (by omega))
  | n1 x y e c d =>
    have hA : BWord.AdmFrom ν [e] [.V 0 x y] := by
      simpa [TWord.erase, BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm] using hadm
    have := BWord.evalFrom_passDown a ν d [] [] c (mid := [e]) (mid' := [x, y]) (u := [.V 0 x y])
      (by simp [BWord.bandsFrom, BGenB.bands]) hA
    simpa [TWord.erase, BWord.crossDown, BWord.shiftPos, BGenB.shiftPos, List.range_succ] using this.symm
  | n2 x y e c d =>
    have hA : BWord.AdmFrom ν [e] [.V 0 x y] := by
      simpa [TWord.erase, BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm] using hadm
    have := BWord.evalFrom_passUp a ν d [] [] c (mid := [e]) (mid' := [x, y]) (u := [.V 0 x y])
      (by simp [BWord.bandsFrom, BGenB.bands]) hA
    simpa [TWord.erase, BWord.crossUp, BWord.shiftPos, BGenB.shiftPos, List.range_succ] using this.symm
  | n3 x y e c d =>
    have hA : BWord.AdmFrom ν [x, y] [.W 0 e] := by
      simpa [TWord.erase, BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm] using hadm
    have := BWord.evalFrom_passDown a ν d [] [] c (mid := [x, y]) (mid' := [e]) (u := [.W 0 e])
      (by simp [BWord.bandsFrom, BGenB.bands]) hA
    simpa [TWord.erase, BWord.crossDown, BWord.shiftPos, BGenB.shiftPos, List.range_succ] using this
  | n4 x y e c d =>
    have hA : BWord.AdmFrom ν [x, y] [.W 0 e] := by
      simpa [TWord.erase, BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm] using hadm
    have := BWord.evalFrom_passUp a ν d [] [] c (mid := [x, y]) (mid' := [e]) (u := [.W 0 e])
      (by simp [BWord.bandsFrom, BGenB.bands]) hA
    simpa [TWord.erase, BWord.crossUp, BWord.shiftPos, BGenB.shiftPos, List.range_succ] using this
  | j1 ℓ =>
    have hℓ := hs ℓ (by simp)
    simpa [TWord.erase] using BWord.evalFrom_boxJ1 a ν [] [] ℓ (i := 0) rfl (fun j hj => hd j (by omega))
  | j2 ℓ =>
    have hℓ := hs ℓ (by simp)
    simpa [TWord.erase] using BWord.evalFrom_boxJ2 a ν [] [] ℓ (i := 0) rfl (fun j hj => hd j (by omega))
  | v1 x y e =>
    have hx := hs x (by simp)
    obtain ⟨f, h1, h2, h3⟩ : ∃ f, f ≤ ν x ∧ f ≤ ν y ∧ ν e + 2 * f = ν x + ν y := by
      simpa [TWord.erase, BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm] using hadm
    simpa [TWord.erase] using BWord.evalFrom_boxV1 a ν [] [] x y e (i := 0) rfl ⟨ν e + f, by omega⟩ (by omega)
      (by omega) (by omega) (fun j hj => hd j (by omega))
  | @interchange l l' r r' u v hu hv =>
    have hadm' : BWord.AdmFrom ν l u.erase := by
      have h0 := hadm
      simp only [TWord.erase_append, TWord.erase_shiftPos] at h0
      exact (BWord.admFrom_shiftPos ν [] r hu).1 (by simpa using h0.of_append)
    simpa [TWord.erase_append, TWord.erase_shiftPos] using BWord.evalFrom_farComm a ν [] hu hadm' hv

omit [DecidableEq L] in
/-- **A walk rule keeps the value** at a root angle, for every colouring under which the window is admissible with
colours at most `r - 2`. -/
theorem WalkRule.evalFrom_eq {κ : WalkKind} {bs : List L} {u u' : TWord L} (h : WalkRule κ bs u u') {r : ℕ}
    {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ) (l rr : List L)
    (hadm : BWord.AdmFrom ν (l ++ bs ++ rr) (u.shiftPos l.length).erase)
    (hbnd : BWord.BoundFrom ν (r - 2) (l ++ bs ++ rr) (u.shiftPos l.length).erase) :
    BWord.evalFrom (aHalf θ₀) ν (l ++ bs ++ rr) (u.shiftPos l.length).erase =
      BWord.evalFrom (aHalf θ₀) ν (l ++ bs ++ rr) (u'.shiftPos l.length).erase := by
  obtain ⟨out, h1, h2⟩ := h.bands_spec
  rw [TWord.erase_shiftPos] at hadm hbnd
  have hd : ∀ j, j ≤ r - 2 → chebD (loopVal (aHalf θ₀ ^ 2)) j ≠ 0 := fun j hj => by
    rw [aHalf_sq]; exact hθ₀.chebD_ne hr hj
  rw [TWord.erase_shiftPos, TWord.erase_shiftPos, BWord.evalFrom_shiftPos _ ν l rr h1,
    BWord.evalFrom_shiftPos _ ν l rr h2,
    h.evalFrom_window _ ν ((BWord.admFrom_shiftPos ν l rr h1).1 hadm) (hbnd.of_shiftPos l rr h1) hd]

/-- The label check refines the bands: where it succeeds it gives the bands. -/
theorem BGenB.bands_of_bandsStrict {g : BGenB L} {bs bs' : List L} (h : g.bandsStrict bs = some bs') :
    g.bands bs = some bs' := by
  cases g <;> simp only [BGenB.bandsStrict] at h <;> try exact h
  split_ifs at h; exact h

/-- The label check of a word refines its bands. -/
theorem BWord.bandsFrom_of_bandsStrictFrom {bs : List L} :
    ∀ {w : BWord L} {bs' : List L}, BWord.bandsStrictFrom bs w = some bs' → BWord.bandsFrom bs w = some bs'
  | [], _, h => h
  | g :: w, bs', h => by
    simp only [BWord.bandsStrictFrom] at h
    obtain ⟨m, hm, hg⟩ := Option.bind_eq_some_iff.mp h
    simp only [BWord.bandsFrom, BWord.bandsFrom_of_bandsStrictFrom hm, Option.bind_some,
      BGenB.bands_of_bandsStrict hg]

/-- The label check of a concatenation. -/
theorem BWord.bandsStrictFrom_append (bs : List L) (w u : BWord L) :
    BWord.bandsStrictFrom bs (w ++ u) = (BWord.bandsStrictFrom bs u).bind fun bs' => BWord.bandsStrictFrom bs' w := by
  induction w with
  | nil => simp [BWord.bandsStrictFrom]
  | cons g w ih => simp only [List.cons_append, BWord.bandsStrictFrom, ih, Option.bind_assoc]

/-- **A generator moved up checks the same labels**, where it is defined on its own bands. -/
theorem BGenB.bandsStrict_shiftPos (pre post : List L) {bs bs' : List L} (g : BGenB L) (h : g.bands bs = some bs') :
    (g.shiftPos pre.length).bandsStrict (pre ++ bs ++ post) = (g.bandsStrict bs).map (pre ++ · ++ post) := by
  have hs := BGenB.bands_shiftPos pre post g h
  cases g with
  | cap i =>
    have h0 := h
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    have e : ∀ j, j < bs.length → (pre ++ bs ++ post).getD (pre.length + j) default = bs.getD j default := by
      intro j hj
      rw [List.append_assoc, getD_length_add_append, List.getD_append _ _ _ _ hj]
    simp only [BGenB.shiftPos] at hs ⊢
    simp only [BGenB.bandsStrict, e i (by omega), show pre.length + i + 1 = pre.length + (i + 1) by omega,
      e (i + 1) hi]
    split_ifs <;> simp_all
  | _ => simp only [BGenB.shiftPos] at hs ⊢; simp only [BGenB.bandsStrict, hs, h, Option.map_some]

/-- **A word moved up checks the same labels**, where it is defined on its own bands. -/
theorem BWord.bandsStrictFrom_shiftPos (pre post : List L) {bs : List L} :
    ∀ {bs' : List L} {u : BWord L}, BWord.bandsFrom bs u = some bs' →
      BWord.bandsStrictFrom (pre ++ bs ++ post) (u.shiftPos pre.length) =
        (BWord.bandsStrictFrom bs u).map (pre ++ · ++ post)
  | _, [], _ => by simp [BWord.bandsStrictFrom]
  | bs', g :: u, h => by
    simp only [BWord.bandsFrom] at h
    obtain ⟨m, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    rw [BWord.shiftPos_cons, BWord.bandsStrictFrom, BWord.bandsStrictFrom_shiftPos pre post h₁, BWord.bandsStrictFrom]
    cases hs : BWord.bandsStrictFrom bs u with
    | none => rfl
    | some m' =>
      obtain rfl : m' = m := Option.some.inj ((BWord.bandsFrom_of_bandsStrictFrom hs).symm.trans h₁)
      simp only [Option.map_some, Option.bind_some, BGenB.bandsStrict_shiftPos pre post g h₂]

/-- A window and its rewrite pass the label check alike. -/
theorem WalkRule.bandsStrict_spec {κ : WalkKind} {bs : List L} {u u' : TWord L} (h : WalkRule κ bs u u') :
    BWord.bandsStrictFrom bs u.erase = BWord.bandsStrictFrom bs u'.erase := by
  cases h with
  | @interchange l l' r r' u v hu hv =>
    have su : ∀ post, BWord.bandsStrictFrom (l ++ post) u.erase =
        (BWord.bandsStrictFrom l u.erase).map (· ++ post) := fun post => by
      simpa using BWord.bandsStrictFrom_shiftPos [] post hu
    have sv : ∀ pre, BWord.bandsStrictFrom (pre ++ r) (v.erase.shiftPos pre.length) =
        (BWord.bandsStrictFrom r v.erase).map (pre ++ ·) := fun pre => by
      simpa using BWord.bandsStrictFrom_shiftPos pre [] hv
    simp only [TWord.erase_append, TWord.erase_shiftPos, BWord.bandsStrictFrom_append, su, sv]
    cases h1 : BWord.bandsStrictFrom l u.erase <;> cases h2 : BWord.bandsStrictFrom r v.erase
    · rfl
    · simp [su, h1]
    · rename_i m
      obtain rfl : m = l' := Option.some.inj ((BWord.bandsFrom_of_bandsStrictFrom h1).symm.trans hu)
      simp [sv, h2]
    · rename_i m n
      obtain rfl : m = l' := Option.some.inj ((BWord.bandsFrom_of_bandsStrictFrom h1).symm.trans hu)
      obtain rfl : n = r' := Option.some.inj ((BWord.bandsFrom_of_bandsStrictFrom h2).symm.trans hv)
      simp [su, sv, h1, h2]
  | _ => simp [TWord.erase, BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]

/-- **A walk rule keeps the label check.** -/
theorem WalkRule.bandsStrictFrom_eq {κ : WalkKind} {bs : List L} {u u' : TWord L} (h : WalkRule κ bs u u')
    (l r : List L) :
    BWord.bandsStrictFrom (l ++ bs ++ r) (u.shiftPos l.length).erase =
      BWord.bandsStrictFrom (l ++ bs ++ r) (u'.shiftPos l.length).erase := by
  obtain ⟨out, h1, h2⟩ := h.bands_spec
  rw [TWord.erase_shiftPos, TWord.erase_shiftPos, BWord.bandsStrictFrom_shiftPos l r h1,
    BWord.bandsStrictFrom_shiftPos l r h2, h.bandsStrict_spec]

omit [Inhabited L] [DecidableEq L] in
/-- A generator moved up is a crossing exactly when it is one. -/
theorem BGenB.exists_shiftPos_eq_X (n : ℕ) (g : BGenB L) :
    (∃ i d, g.shiftPos n = .X i d) ↔ ∃ i d, g = .X i d := by
  cases g <;> simp [BGenB.shiftPos]

omit [Inhabited L] [DecidableEq L] in
/-- Moving a walk word up keeps which generators are tagged crossings. -/
theorem TWord.tagsOnX_shiftPos (n : ℕ) (w : TWord L) : (w.shiftPos n).TagsOnX ↔ w.TagsOnX := by
  simp only [TWord.TagsOnX, TWord.shiftPos, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun g _ => imp_congr_right fun _ => BGenB.exists_shiftPos_eq_X n g.1

omit [Inhabited L] [DecidableEq L] in
/-- Moving a walk word up keeps whether it has a tag. -/
theorem TWord.exists_tag_shiftPos (n : ℕ) (w : TWord L) :
    (∃ g ∈ w.shiftPos n, g.2 = true) ↔ ∃ g ∈ w, g.2 = true := by
  simp [TWord.shiftPos]

omit [Inhabited L] [DecidableEq L] in
/-- Tagged crossings of a concatenation. -/
theorem TWord.tagsOnX_append (w w' : TWord L) : (w ++ w').TagsOnX ↔ w.TagsOnX ∧ w'.TagsOnX := by
  simp only [TWord.TagsOnX, List.mem_append]
  exact ⟨fun h => ⟨fun g hg => h g (.inl hg), fun g hg => h g (.inr hg)⟩,
    fun h g hg => hg.elim (h.1 g) (h.2 g)⟩

omit [DecidableEq L] in
/-- **A walk rule keeps the provenance tags**: a window has only crossings tagged exactly when its rewrite has, and
it has a tagged generator exactly when its rewrite has. So in either direction a rule creates a tagged crossing only
from a tagged one (an N rule passes one tagged crossing and leaves two), and no other generator is ever tagged. -/
theorem WalkRule.tags {κ : WalkKind} {bs : List L} {u u' : TWord L} (h : WalkRule κ bs u u') :
    (u.TagsOnX ↔ u'.TagsOnX) ∧ ((∃ g ∈ u, g.2 = true) ↔ ∃ g ∈ u', g.2 = true) := by
  cases h with
  | interchange u v hu hv =>
    simp only [TWord.tagsOnX_append, TWord.tagsOnX_shiftPos, List.mem_append, or_and_right, exists_or,
      TWord.exists_tag_shiftPos]
    exact ⟨and_comm, or_comm⟩
  | _ => simp [TWord.TagsOnX] <;> rintro _ (⟨-, h⟩ | ⟨-, h⟩) <;> exact ⟨1, by simp [h]⟩

omit [DecidableEq L] in
/-- **A walk keeps the closed value** at a root angle, for every colouring under which every word reachable from `w`
by walk steps (`Walk w v`, in either direction of each step) is admissible with colours at most `r - 2`. -/
theorem Walk.closedVal_eq {w w' : TWord L} (h : Walk w w') {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (ν : L → ℕ) (hadm : ∀ v, Walk w v → BWord.AdmFrom ν [] v.erase ∧ BWord.BoundFrom ν (r - 2) [] v.erase) :
    closedVal (BWord.eval (aHalf θ₀) ν w.erase) = closedVal (BWord.eval (aHalf θ₀) ν w'.erase) := by
  induction h with
  | refl => rfl
  | @tail b c hab hbc ih =>
    have hwc : Walk w c := hab.tail hbc
    refine ih.trans (congrArg closedVal ?_)
    obtain ⟨κ, A, B, u, u', l, bs, r', hρ, hB, rfl, rfl⟩ := hbc
    have hB' : BWord.bandsFrom [] B.erase = some (l ++ bs ++ r') := by rwa [← BWord.bands_eq_bandsFrom]
    have win : ∀ v : TWord L, Walk w (A ++ v ++ B) →
        BWord.AdmFrom ν (l ++ bs ++ r') v.erase ∧ BWord.BoundFrom ν (r - 2) (l ++ bs ++ r') v.erase := by
      intro v hv
      obtain ⟨h1, h2⟩ := hadm _ hv
      simp only [TWord.erase_append] at h1 h2
      exact ⟨(h1.append_left hB').of_append, (h2.append_left hB').of_append⟩
    simp only [TWord.erase_append]
    rcases hρ with hρ | hρ
    · exact BWord.eval_rewrite _ ν (hρ.bandsFrom_eq l r')
        (hρ.evalFrom_eq hθ₀ hr ν l r' (win _ hab).1 (win _ hab).2) A.erase hB
    · exact (BWord.eval_rewrite _ ν (hρ.bandsFrom_eq l r')
        (hρ.evalFrom_eq hθ₀ hr ν l r' (win _ hwc).1 (win _ hwc).2) A.erase hB).symm

/-- **Long completeness, the core**: if the walk takes the word `w` to a word `w'` (each colour of the run kept), and
`w'` is the matched stop `T ++ [V p x y, W p e₀] ++ B`, then the channel sum of `w` is the joined word.

`hMM` is the mirror-match condition: at the stop the two legs meet as `x`, `y` on both sides, in one order. For the
edge-star words it is used after passages of the leg crossings of the one crossed glued slot. It is a named
hypothesis. On the computed walks the legs meet in reversed order at the stop: on the edge-star words of two cores,
the join of the tetrahedron 0235 along the triangle 235 (core 0145) and that of 0345 along 345 (core 0123), walked from
either end, brings the legs as `x`, `y` to a vertex that reads them as `y`, `x` (a computation on a transcription of
the words, not a Lean proof), so `hMM` as stated fails on those words. `BWord.closedVal_longCompleteness_walk`
derives `hwalk` from a walk. -/
theorem BWord.closedVal_longCompleteness_core {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (ν : L → ℕ) {e₀ x y : L} {p : ℕ} (w w' T B : BWord L) (hfresh : BWord.FreshRun e₀ T B)
    (hx : 1 ≤ ν x) (hy : 1 ≤ ν y) (hx' : ν x ≤ r - 2) (hy' : ν y ≤ r - 2) {bs : List L}
    (hB : BWord.bands B = some bs) (hpx : bs.getD p default = x) (hpy : bs.getD (p + 1) default = y)
    (hclosed : BWord.bands (T ++ [.jw p, .jw (p + 1)] ++ B) = some [])
    (hadmT : BWord.AdmFrom ν bs T) (hadmB : BWord.AdmFrom ν [] B)
    (hbndT : BWord.BoundFrom ν (r - 2) bs T) (hbndB : BWord.BoundFrom ν (r - 2) [] B)
    (hwalk : ∀ i ∈ (Finset.range (min (ν x) (ν y) + 1)).filter (fun i => ν x + ν y - i ≤ r - 2),
      closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) w) =
        closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) w'))
    (hMM : w' = T ++ [.V p x y, .W p e₀] ++ B) :
    ∑ i ∈ (Finset.range (min (ν x) (ν y) + 1)).filter (fun i => ν x + ν y - i ≤ r - 2),
        (kapRec (qE θ₀) (ν x) (ν y) i)⁻¹ *
          closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) w) =
      closedVal (BWord.eval (aHalf θ₀) ν (T ++ [.jw p, .jw (p + 1)] ++ B)) := by
  subst hMM
  rw [← BWord.closedVal_stop_completeness hθ₀ hr ν T B hfresh hx hy hx' hy' hB hpx hpy hclosed hadmT hadmB hbndT
    hbndB]
  exact Finset.sum_congr rfl fun i hi => by rw [hwalk i hi]

/-- **Long completeness along a walk**: the core, with the value condition `hwalk` derived from a walk (`Walk`) from
the tagged word `w` to the tagged word `w'`, when every word reachable from `w` by walk steps (`Walk w v`, in either
direction of each step) is admissible with colours at most `r - 2` for each colour of the run. `hMM` stays a named
hypothesis (the stop is the matched pair `V p x y`, `W p e₀`); on the computed edge-star walks the legs meet reversed,
so it fails there as stated (see `BWord.closedVal_longCompleteness_core`). -/
theorem BWord.closedVal_longCompleteness_walk {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (ν : L → ℕ) {e₀ x y : L} {p : ℕ} {w w' : TWord L} (T B : BWord L) (hw : Walk w w') (hfresh : BWord.FreshRun e₀ T B)
    (hx : 1 ≤ ν x) (hy : 1 ≤ ν y) (hx' : ν x ≤ r - 2) (hy' : ν y ≤ r - 2) {bs : List L}
    (hB : BWord.bands B = some bs) (hpx : bs.getD p default = x) (hpy : bs.getD (p + 1) default = y)
    (hclosed : BWord.bands (T ++ [.jw p, .jw (p + 1)] ++ B) = some [])
    (hadmT : BWord.AdmFrom ν bs T) (hadmB : BWord.AdmFrom ν [] B)
    (hbndT : BWord.BoundFrom ν (r - 2) bs T) (hbndB : BWord.BoundFrom ν (r - 2) [] B)
    (hadmW : ∀ i ∈ (Finset.range (min (ν x) (ν y) + 1)).filter (fun i => ν x + ν y - i ≤ r - 2), ∀ v, Walk w v →
      BWord.AdmFrom (Function.update ν e₀ (ν x + ν y - 2 * i)) [] v.erase ∧
        BWord.BoundFrom (Function.update ν e₀ (ν x + ν y - 2 * i)) (r - 2) [] v.erase)
    (hMM : w'.erase = T ++ [.V p x y, .W p e₀] ++ B) :
    ∑ i ∈ (Finset.range (min (ν x) (ν y) + 1)).filter (fun i => ν x + ν y - i ≤ r - 2),
        (kapRec (qE θ₀) (ν x) (ν y) i)⁻¹ *
          closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) w.erase) =
      closedVal (BWord.eval (aHalf θ₀) ν (T ++ [.jw p, .jw (p + 1)] ++ B)) :=
  BWord.closedVal_longCompleteness_core hθ₀ hr ν w.erase w'.erase T B hfresh hx hy hx' hy' hB hpx hpy hclosed hadmT
    hadmB hbndT hbndB (fun i hi => Walk.closedVal_eq hw hθ₀ hr _ (hadmW i hi)) hMM

/-! ### Checks of the walk rules -/

/-- T1 runs from no bands to the bands `e, x, y` on both sides. -/
example : BWord.bandsFrom ([] : List ℕ) [.V 1 1 2, .cup 0 3] = some [3, 1, 2] ∧
    BWord.bandsFrom ([] : List ℕ) [.W 0 3, .cup 1 1, .cup 0 2] = some [3, 1, 2] := by decide

/-- Control: T1 with its two cups swapped ends on other bands, so it is not a rewrite of the window. -/
example : BWord.bandsFrom ([] : List ℕ) [.W 0 3, .cup 1 2, .cup 0 1] ≠ some [3, 1, 2] := by decide

/-- Control: a pass through an untagged crossing is not a walk rule. -/
example (d : Bool) : ¬ WalkRule .cross ([1, 2] : List ℕ) [(.V 1 3 4, false), (.X 0 d, false)]
    [(.X 0 d, true), (.X 1 d, true), (.V 0 3 4, false)] := by
  intro h; cases h

/-- Non-vacuity: one turn is a walk. -/
example : Walk ([(.V 1 1 1, false), (.cup 0 2, false)] : TWord ℕ)
    [(.W 0 2, false), (.cup 1 1, false), (.cup 0 1, false)] :=
  Relation.ReflTransGen.single ⟨.turn, [], [], _, _, [], [], [], .inl (.t1 1 1 2), rfl,
    by simp [TWord.shiftPos, BGenB.shiftPos], by simp [TWord.shiftPos, BGenB.shiftPos]⟩

end Lightlike.TemperleyLieb
