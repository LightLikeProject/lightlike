import Mathlib
import Lightlike.Diagram.BandBoxRewrite
import Lightlike.Diagram.BandFarComm
import Lightlike.TuraevViro.MidBandRoot
import Lightlike.TuraevViro.WordContinuity

/-!
# Long completeness: joining two vertices along a band of a closed band word

Two trivalent vertices joined by a band `e`, summed over the colour of `e` with the inverse bubble coefficient, are
replaced by a 2-cable along the path of `e`. The proof walks one vertex along the band to the other, by local
rewrites of band words that keep the value (`BWord.WalkStep`), and closes with mid-band completeness at the stop
(`BWord.closedVal_stop_completeness`).

The walk passes a generator on other bands (an interchange), a turn of the band (a cup or a cap: the vertex changes
type), and puts an end vertex into stem form (a box move). It passes a crossing of the band only where the crossing is
marked as passable (`allowed`): the long completeness here is stated for walks that pass crossings only at the leg
crossings of one glued slot, the use made of it for the edge stars of the 2-4 moves.

DRAFT, NOT YET COMPILED: the proofs below have no `sorry` but have not been checked by Lean. The passage of a vertex
past the glued slot (MM) is the named hypothesis `hMM` of `BWord.closedVal_longCompleteness_core`, unverified.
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

/-- **A walk rule keeps the bands.** -/
theorem WalkRule.bandsFrom_eq {κ : WalkKind} {bs : List L} {u u' : TWord L} (h : WalkRule κ bs u u')
    (l r : List L) :
    BWord.bandsFrom (l ++ bs ++ r) (u.shiftPos l.length).erase =
      BWord.bandsFrom (l ++ bs ++ r) (u'.shiftPos l.length).erase := by
  sorry

/-- **A walk rule keeps the value** at a root angle, for every colouring under which the window is admissible with
colours at most `r - 2`. -/
theorem WalkRule.evalFrom_eq {κ : WalkKind} {bs : List L} {u u' : TWord L} (h : WalkRule κ bs u u') {r : ℕ}
    {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ) (l rr : List L)
    (hadm : BWord.AdmFrom ν (l ++ bs ++ rr) (u.shiftPos l.length).erase)
    (hbnd : BWord.BoundFrom ν (r - 2) (l ++ bs ++ rr) (u.shiftPos l.length).erase) :
    BWord.evalFrom (aHalf θ₀) ν (l ++ bs ++ rr) (u.shiftPos l.length).erase =
      BWord.evalFrom (aHalf θ₀) ν (l ++ bs ++ rr) (u'.shiftPos l.length).erase := by
  sorry

/-- **A walk rule keeps the label check.** -/
theorem WalkRule.bandsStrictFrom_eq {κ : WalkKind} {bs : List L} {u u' : TWord L} (h : WalkRule κ bs u u')
    (l r : List L) :
    BWord.bandsStrictFrom (l ++ bs ++ r) (u.shiftPos l.length).erase =
      BWord.bandsStrictFrom (l ++ bs ++ r) (u'.shiftPos l.length).erase := by
  sorry

/-- **A walk rule creates tagged crossings only from a tagged one**: the tagged generators of `u'` are crossings,
and `u'` has a tagged generator only if `u` has one. -/
theorem WalkRule.tags {κ : WalkKind} {bs : List L} {u u' : TWord L} (h : WalkRule κ bs u u') (hu : u.TagsOnX) :
    u'.TagsOnX ∧ ((∃ g ∈ u', g.2 = true) → ∃ g ∈ u, g.2 = true) := by
  sorry

/-- **A walk keeps the closed value** at a root angle, for every colouring under which every word of the walk is
admissible with colours at most `r - 2`. -/
theorem Walk.closedVal_eq {w w' : TWord L} (h : Walk w w') {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (ν : L → ℕ) (hadm : ∀ v, Walk w v → BWord.AdmFrom ν [] v.erase ∧ BWord.BoundFrom ν (r - 2) [] v.erase) :
    closedVal (BWord.eval (aHalf θ₀) ν w.erase) = closedVal (BWord.eval (aHalf θ₀) ν w'.erase) := by
  sorry

/-- **Long completeness, the core**: if the walk takes the word `w` to a word `w'` (each colour of the run kept), and
`w'` is the matched stop `T ++ [V p x y, W p e₀] ++ B`, then the channel sum of `w` is the joined word.

`hMM` is the mirror-match condition: at the stop the two legs meet as `x`, `y` on both sides, in one order. For the
edge-star words it is used after passages of the leg crossings of the one crossed glued slot; MM after these passages:
unverified (the glued word as a band word is pending). -/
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

end Lightlike.TemperleyLieb
