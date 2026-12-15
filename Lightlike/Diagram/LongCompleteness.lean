import Mathlib
import Lightlike.Diagram.BandBoxRewrite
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

STATEMENT DRAFT: the declarations below carry `sorry` and were not compiled. They are proposals for review.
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

/-- **One generator at `a = e^{iθ/2}` has continuous entries in `θ`** and keeps the windows of its bands, when its
conditions hold and the quantum integers below the colour bound do not vanish at `θ₀`. -/
theorem BGenB.entryCont_op {N : ℕ} (θ₀ : ℝ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (ν : L → ℕ)
    {bs bs' : List L} (g : BGenB L) (h : g.bands bs = some bs') (hadm : g.Adm ν bs) (hb : ∀ ℓ ∈ bs, ν ℓ ≤ N)
    (hb' : ∀ ℓ ∈ bs', ν ℓ ≤ N) :
    EntryCont (bandStrands ν bs) (bandStrands ν bs') (fun θ => g.op (aHalf θ) ν bs) θ₀ := by
  -- case by case as `BGenB.isTLWord_op` (BlockPass.lean)
  have mem : ∀ i, i < bs.length → bs.getD i default ∈ bs := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  cases g with
  | cup i ℓ =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    cases h
    have hT := bandStrands_eq ν bs i
    refine ((entryCont_nestCup (l := strandsBelow ν bs i) (c := bandStrands ν bs) (by omega) θ₀ (ν ℓ)).congr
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
      (m := strandsBelow ν bs i + ((bs.drop (i + 2)).map ν).sum) (by omega) θ₀ (ν (bs.getD i default))).congr
      (fun θ => by simp only [BGenB.op, aHalf_sq])).cast_counts (by omega) ?_
    rw [← List.append_nil (bs.take i), strands_take_append]
    simp
  | jw i =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    cases h
    have hT := bandStrands_eq ν bs i
    have h1 := sum_drop_eq ν bs hi
    have hc := hb _ (mem i hi)
    exact (entryCont_jwAt (n := bandStrands ν bs) (s := strandsBelow ν bs i) θ₀ (ν (bs.getD i default)) (by omega)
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
    refine ((entryCont_sh_Vop (p := strandsBelow ν bs i) (m := bandStrands ν bs) (N := N) θ₀ hfx hfy (by omega)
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
      (m := strandsBelow ν bs i + ν e + ((bs.drop (i + 2)).map ν).sum) (N := N) θ₀ hfx hfy (by omega) hxN hyN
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
      exact (entryCont_bundleX (N := bandStrands ν bs) θ₀ (strandsBelow ν bs i) (ν (bs.getD i default))
        (ν (bs.getD (i + 1) default)) (by omega)).congr (fun θ => by simp only [BGenB.op, if_true])
    | false =>
      exact (entryCont_bundleX_eA_inv (N := bandStrands ν bs) θ₀ (strandsBelow ν bs i) (ν (bs.getD i default))
        (ν (bs.getD (i + 1) default)) (by omega)).congr (fun θ => by simp only [BGenB.op, Bool.false_eq_true, if_false])

/-- **A band word at `a = e^{iθ/2}` has continuous entries in `θ`**, from the strands of the bands it starts on to
the strands of the bands it ends on. -/
theorem BWord.entryCont_evalFrom {N : ℕ} (θ₀ : ℝ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (ν : L → ℕ)
    (bs : List L) : ∀ (w : BWord L) {bs' : List L}, BWord.bandsFrom bs w = some bs' → BWord.AdmFrom ν bs w →
      BWord.BoundFrom ν N bs w →
      EntryCont (bandStrands ν bs) (bandStrands ν bs') (fun θ => BWord.evalFrom (aHalf θ) ν bs w) θ₀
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
    have hg := g.entryCont_op θ₀ hd ν h2 (hadm.2 bs' h1) hb' (hbnd.2 bs' bs'' h1 h2)
    simp only [BWord.evalFrom, h1, Option.map_some, Option.getD_some]
    exact hg.mul (BWord.entryCont_evalFrom θ₀ hd ν bs w h1 hadm.1 hbnd.1)

/-- **A colour of a label the word never meets does not change its operator**: if `e₀` is on none of the bands `bs`
and no generator of `w` names it, the operator of `w` is the same under `ν` and under `ν` changed at `e₀`. -/
theorem BWord.evalFrom_update_fresh {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) {e₀ : L} (c : ℕ) (bs : List L)
    (hbs : e₀ ∉ bs) : ∀ (w : BWord L), (∀ g ∈ w, e₀ ∉ g.labels) →
      BWord.evalFrom a (Function.update ν e₀ c) bs w = BWord.evalFrom a ν bs w := by
  -- the bands after each generator carry only labels of `bs` and of the generators (`BGenB.bands`), so `e₀` is on
  -- none of them; each `BGenB.op` reads `ν` only on its bands and its own labels
  sorry

/-- The stop pair `[V p x y, W p e₀]` and the projector pair `[jw p, jw (p + 1)]` have the same bands from any `bs`
with `x`, `y` at `p`, `p + 1`: so the stop word closes exactly when the joined word does. -/
theorem BWord.bandsFrom_stop_eq_jw {x y e₀ : L} {p : ℕ} {bs : List L} (hp : p + 1 < bs.length)
    (hpx : bs.getD p default = x) (hpy : bs.getD (p + 1) default = y) :
    BWord.bandsFrom bs [.V p x y, .W p e₀] = BWord.bandsFrom bs [.jw p, .jw (p + 1)] := by
  sorry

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
  -- split both sides with `BWord.eval_append` at `B` and at the pair; `T`, `B` do not see the update
  -- (`BWord.evalFrom_update_fresh`, FreshRun); the pair is `sh s (Vop * Wop)` resp. `sh s (Qab)`
  -- (`BGenB.op`, `Qab` = `jwAt 0 a * jwAt a b`); then `closedVal_mid_band_Qab_root` with
  -- `T θ := evalFrom (aHalf θ) ν bs T`, `B θ := evalFrom (aHalf θ) ν [] B`: `hT`/`hB` from `BWord.isTLWord_evalFrom`
  -- and `aHalf_sq`, `hTc`/`hBc` from `BWord.entryCont_evalFrom` with `N := r - 1` and `hθ₀.chebD_ne hr`
  sorry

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

/-- **One step of the walk**: the word `w` with the walking vertex at list position `k` and the passable crossings at
the positions `allowed` becomes `w'`, `k'`, `allowed'`, by a step of kind `κ`; the value is kept for every colouring
under which both words are admissible. A `cross` step needs the crossing it passes to be in `allowed`; the two
crossings it leaves are in `allowed'` (their provenance is the crossing passed). -/
def BWord.WalkStep (a : ℂˣ) (κ : WalkKind) (w : BWord L) (k : ℕ) (allowed : Finset ℕ) (w' : BWord L) (k' : ℕ)
    (allowed' : Finset ℕ) : Prop :=
  (κ = .cross → ∃ j ∈ allowed, j = k - 1 ∨ j = k + 1) ∧
    ∀ ν : L → ℕ, BWord.bands w = some [] →
      closedVal (BWord.eval a ν w) = closedVal (BWord.eval a ν w')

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
