import Mathlib
import Lightlike.Diagram.WalkExtra
import Lightlike.TuraevViro.FreeLoop
import Lightlike.Diagram.BandCurl
import Lightlike.Diagram.LongCompletenessTwisted
import Lightlike.TuraevViro.FusionRootLimit
import Lightlike.TemperleyLieb.TwistDual

/-!
# Walks with scalar steps: the free projected loop and the curl

An extended walk (`WalkX`, `Lightlike.Diagram.WalkExtra`) keeps the closed value of a band word. Some moves change it
by a scalar instead. Here such a move is a window rule with its factor (`ScaledRule`), and a chain of extended walks
and scaled steps (`WalkK`) multiplies the closed value by the product of the factors (`WalkK.closedVal_eq`).

The first scaled move is the removal of a free projected loop: a cup of the band `ℓ`, the projector on one of its legs
and the cap closing it, `[cap i, jw i, cup i ℓ]`, is `Δ_{ν ℓ}` times the empty word on any bands
(`BWord.evalFrom_freeLoop`, from `loop_eq_smul`). Its only hypothesis is that the quantum integers `Δ_j` below the
colour of the loop do not vanish, which holds at a root angle for every colour at most `r - 2`.

The other scaled move is the curl on a projected band (the first Reidemeister move): a crossing on the two legs of a
cup, or of a cap, of the band `ℓ` with the projector on each leg, `[X i d, jw i, jw (i+1), cup i ℓ]` or
`[cap i, jw i, jw (i+1), X i d]`, is `θ(ν ℓ)^{±1}` times the same word without the crossing (`CurlRule`; `θ(m)` is
`twistEig a m m m`, the exponent `+1` for the direct crossing). The projectors are part of the window: the curl is a
scalar only on a projected band. At a generic angle this is `bundleX_curl_cup`/`bundleX_curl_cap` (and their inverse
forms), which ask the quantum integers below `2m + 2` not to vanish; that bound is met in a punctured neighbourhood of
every angle (`eventually_generic` at `2m + 2`), so it costs nothing at the root. At a root angle the curl step holds on
closed words by continuity in the angle (`CurlStep.closedVal_eq`), for every colouring under which both words are
admissible with colours at most `r - 2`, the hypothesis of `WalkX.closedVal_eq`: every colour `m ≤ r - 2`, with no
other bound. The same factor at the root, on windows of basis states rather than on closed words, is the subject of a
separate module (`bundleX_curl_cup_root` and its three companions); the two forms are meant to be reconciled.

The third scaled move is the half-twist at a vertex: a crossing of the two legs of a vertex `V x y` splitting `e`,
`[X i d, V i x y]`, is `λ(ν x, ν y; i)^{±1}` times the vertex with its legs exchanged, `[V i y x]`, and a crossing of
the two bands entering a dual vertex, `[W i e, X i d]`, is the same factor times `[W i e]` (`HTRule`; `λ` is
`twistEig`, the channel `i = (ν x + ν y - ν e) / 2`, the exponent `+1` for the direct crossing). At a generic angle this
is `twist_Vop'`, `twist_inv_Vop_sh` and `twist_Wop'` (the inverse at the dual vertex follows from cancelling
crossings), which ask the quantum integers below `ν x + ν y + 2` not to vanish; the bound is met near every angle, and
`HTStep.closedVal_eq` carries the step to a root angle on closed words by continuity, as for the curl, for every
colouring under which both words are admissible with colours at most `r - 2`.
-/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

variable {L : Type*} [Inhabited L] [DecidableEq L]

section FreeLoop

variable {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) (l₁ l₂ : List L)

omit [DecidableEq L] in
/-- **A free loop keeps the bands**: `[cap i, jw i, cup i ℓ]` runs from `l₁ ++ l₂` back to `l₁ ++ l₂`, `i = |l₁|`. -/
theorem BWord.bandsFrom_freeLoop (ℓ : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ l₂) [.cap i, .jw i, .cup i ℓ] = BWord.bandsFrom (l₁ ++ l₂) [] := by
  subst hi; box_simp

omit [DecidableEq L] in
/-- **A free projected loop is `Δ` times nothing**: on the bands `l₁ ++ l₂`, `[cap i, jw i, cup i ℓ]` is
`Δ_{ν ℓ}` times the identity, when the quantum integers below `ν ℓ` do not vanish. -/
theorem BWord.evalFrom_freeLoop (ℓ : L) {i : ℕ} (hi : l₁.length = i)
    (hd : ∀ j, j < ν ℓ → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ l₂) [.cap i, .jw i, .cup i ℓ] =
      chebD (loopVal (a ^ 2)) (ν ℓ) • BWord.evalFrom a ν (l₁ ++ l₂) [] := by
  subst hi
  have h := loop_eq_smul (a ^ 2) hd (bandStrands ν l₁)
  box_simp
  simpa [mul_assoc] using h

end FreeLoop

/-! ### Scaled rules and the scaled rewrite -/

/-- **The scaled windows**, at band position `0`, with the bands entering them from below and the factor by which the
first word is the second. -/
inductive ScaledRule {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) : List L → TWord L → TWord L → k → Prop
  /-- A free loop of the band `ℓ` through a projector is `Δ_{ν ℓ}` times nothing. -/
  | loop (ℓ : L) (hd : ∀ j, j < ν ℓ → chebD (loopVal (a ^ 2)) j ≠ 0) :
      ScaledRule a ν [] [(.cap 0, false), (.jw 0, false), (.cup 0 ℓ, false)] [] (chebD (loopVal (a ^ 2)) (ν ℓ))

omit [DecidableEq L] in
/-- A scaled window and its rewrite run from the same bands to the same bands. -/
theorem ScaledRule.bands_spec {k : Type*} [Field k] {a : kˣ} {ν : L → ℕ} {bs : List L} {u u' : TWord L} {c : k}
    (h : ScaledRule a ν bs u u' c) :
    ∃ out, BWord.bandsFrom bs u.erase = some out ∧ BWord.bandsFrom bs u'.erase = some out := by
  cases h; exact ⟨_, rfl, rfl⟩

omit [DecidableEq L] in
/-- **A scaled rule scales the operator of its window.** -/
theorem ScaledRule.evalFrom_window {k : Type*} [Field k] {a : kˣ} {ν : L → ℕ} {bs : List L} {u u' : TWord L} {c : k}
    (h : ScaledRule a ν bs u u' c) : BWord.evalFrom a ν bs u.erase = c • BWord.evalFrom a ν bs u'.erase := by
  cases h with
  | loop ℓ hd => exact BWord.evalFrom_freeLoop a ν [] [] ℓ (i := 0) rfl hd

omit [DecidableEq L] in
/-- **A scaled rule scales the operator**, at any band position. -/
theorem ScaledRule.evalFrom_eq {k : Type*} [Field k] {a : kˣ} {ν : L → ℕ} {bs : List L} {u u' : TWord L} {c : k}
    (h : ScaledRule a ν bs u u' c) (l rr : List L) :
    BWord.evalFrom a ν (l ++ bs ++ rr) (u.shiftPos l.length).erase =
      c • BWord.evalFrom a ν (l ++ bs ++ rr) (u'.shiftPos l.length).erase := by
  obtain ⟨out, h1, h2⟩ := h.bands_spec
  rw [TWord.erase_shiftPos, TWord.erase_shiftPos, BWord.evalFrom_shiftPos _ ν l rr h1,
    BWord.evalFrom_shiftPos _ ν l rr h2, h.evalFrom_window, sh_smul]

omit [DecidableEq L] in
/-- **The scaled rewrite**: if `p`, `p'` run from `bs` to the same bands and `p` is `c` times `p'` there, then
`eval (A ++ p ++ B) = c • eval (A ++ p' ++ B)` for every word `A` and every `B` ending on `bs`. -/
theorem BWord.eval_rewrite_smul {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) {bs out : List L} {p p' : BWord L} {c : k}
    (hp : BWord.bandsFrom bs p = some out) (hp' : BWord.bandsFrom bs p' = some out)
    (he : BWord.evalFrom a ν bs p = c • BWord.evalFrom a ν bs p') (A : BWord L) {B : BWord L}
    (hB : BWord.bands B = some bs) :
    BWord.eval a ν (A ++ p ++ B) = c • BWord.eval a ν (A ++ p' ++ B) := by
  rw [BWord.eval_append a ν (A ++ p) hB, BWord.eval_append a ν (A ++ p') hB, BWord.evalFrom_append a ν A hp,
    BWord.evalFrom_append a ν A hp', he, mul_smul_comm, smul_mul_assoc]

/-- **One scaled step**: a window of `w` at band position `|l|`, on the bands `l ++ bs ++ r`, is rewritten by a scaled
rule with factor `c`, so that `w` is `c` times `w'`. -/
def ScaledStep {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) (w w' : TWord L) (c : k) : Prop :=
  ∃ (A B u u' : TWord L) (l bs r : List L), ScaledRule a ν bs u u' c ∧
    BWord.bands B.erase = some (l ++ bs ++ r) ∧
    w = A ++ u.shiftPos l.length ++ B ∧ w' = A ++ u'.shiftPos l.length ++ B

omit [DecidableEq L] in
/-- **A scaled step scales the value** of the word. -/
theorem ScaledStep.eval_eq {k : Type*} [Field k] {a : kˣ} {ν : L → ℕ} {w w' : TWord L} {c : k}
    (h : ScaledStep a ν w w' c) : BWord.eval a ν w.erase = c • BWord.eval a ν w'.erase := by
  obtain ⟨A, B, u, u', l, bs, r, hρ, hB, rfl, rfl⟩ := h
  obtain ⟨out, h1, h2⟩ := hρ.bands_spec
  have h1' := BWord.bandsFrom_shiftPos l r h1
  have h2' := BWord.bandsFrom_shiftPos l r h2
  rw [← TWord.erase_shiftPos] at h1' h2'
  simp only [TWord.erase_append]
  exact BWord.eval_rewrite_smul a ν h1' h2' (hρ.evalFrom_eq l r) A.erase hB

/-! ### The curl on a projected band -/

/-- The factor of a curl on a band of colour `m`: `θ(m) = twistEig a m m m` for the direct crossing (`d = true`) and
`θ(m)⁻¹` for the inverse crossing. -/
noncomputable def curlFac {k : Type*} [Field k] (a : kˣ) (m : ℕ) (d : Bool) : k :=
  if d then twistEig a m m m else (twistEig a m m m)⁻¹

/-- The curl factor does not vanish. -/
theorem curlFac_ne_zero {k : Type*} [Field k] (a : kˣ) (m : ℕ) (d : Bool) : curlFac a m d ≠ 0 := by
  cases d <;> simp [curlFac, twistEig_ne_zero]

/-- **The curl windows** of the band `ℓ` with crossing sense `d`, at band position `0`, with the bands entering them
from below: a crossing on the two projected legs of a cup, or of a cap, and the same word without the crossing. -/
inductive CurlRule (ℓ : L) (d : Bool) : List L → TWord L → TWord L → Prop
  /-- A crossing on the two projected legs of a cup of `ℓ`. -/
  | cup (t : Bool) : CurlRule ℓ d [] [(.X 0 d, t), (.jw 0, false), (.jw 1, false), (.cup 0 ℓ, false)]
      [(.jw 0, false), (.jw 1, false), (.cup 0 ℓ, false)]
  /-- A crossing on the two legs of a cap of `ℓ`, projected before the cap. -/
  | cap (t : Bool) : CurlRule ℓ d [ℓ, ℓ] [(.cap 0, false), (.jw 0, false), (.jw 1, false), (.X 0 d, t)]
      [(.cap 0, false), (.jw 0, false), (.jw 1, false)]

omit [DecidableEq L] in
/-- A curl window and its rewrite run from the same bands to the same bands. -/
theorem CurlRule.bands_spec {ℓ : L} {d : Bool} {bs : List L} {u u' : TWord L} (h : CurlRule ℓ d bs u u') :
    ∃ out, BWord.bandsFrom bs u.erase = some out ∧ BWord.bandsFrom bs u'.erase = some out := by
  cases h <;> exact ⟨_, rfl, rfl⟩

omit [DecidableEq L] in
/-- **The curl window at a generic parameter**: when the quantum integers below `2 ν ℓ + 2` do not vanish, the curl
window is `θ(ν ℓ)^{±1}` times the window without the crossing. -/
theorem CurlRule.evalFrom_window {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) {ℓ : L} {d : Bool} {bs : List L}
    {u u' : TWord L} (h : CurlRule ℓ d bs u u') (hd : ∀ j, j < ν ℓ + ν ℓ + 2 → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν bs u.erase = curlFac a (ν ℓ) d • BWord.evalFrom a ν bs u'.erase := by
  have j0 : (jwAt (a ^ 2) 0 0 : Module.End k (ModelSpace k)) = 1 := rfl
  have hV : Vop (a ^ 2) (ν ℓ) (ν ℓ) (ν ℓ) = jwAt (a ^ 2) 0 (ν ℓ) * jwAt (a ^ 2) (ν ℓ) (ν ℓ) * nestCup (a ^ 2) 0 (ν ℓ) := by
    simp only [Vop, Qab, Nat.sub_self, show ν ℓ + ν ℓ - 2 * ν ℓ = 0 by omega, j0, mul_one]
  have hW : Wop (a ^ 2) (ν ℓ) (ν ℓ) (ν ℓ) = nestCap (a ^ 2) 0 (ν ℓ) * (jwAt (a ^ 2) 0 (ν ℓ) * jwAt (a ^ 2) (ν ℓ) (ν ℓ)) := by
    simp only [Wop, Qab, Nat.sub_self, show ν ℓ + ν ℓ - 2 * ν ℓ = 0 by omega, j0, one_mul]
  cases h with
  | cup t =>
    cases d
    · have e := bundleX_curl_cup_inv a 0 (ν ℓ) hd le_rfl
      simp only [Lightlike.TemperleyLieb.sh_zero_left, hV] at e
      simpa [TWord.erase, BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, curlFac, mul_assoc]
        using e
    · have e := bundleX_curl_cup a 0 (ν ℓ) hd le_rfl
      simp only [Lightlike.TemperleyLieb.sh_zero_left, hV] at e
      simpa [TWord.erase, BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, curlFac, mul_assoc]
        using e
  | cap t =>
    cases d
    · have e := bundleX_curl_cap_inv a 0 (ν ℓ) hd le_rfl
      simp only [Lightlike.TemperleyLieb.sh_zero_left, hW] at e
      simpa [TWord.erase, BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, curlFac, mul_assoc]
        using e
    · have e := bundleX_curl_cap a 0 (ν ℓ) hd le_rfl
      simp only [Lightlike.TemperleyLieb.sh_zero_left, hW] at e
      simpa [TWord.erase, BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, curlFac, mul_assoc]
        using e

/-- **One curl step**: a curl window of `w` at band position `|l|`, on the bands `l ++ bs ++ r`, is removed in `w'`. -/
def CurlStep (ℓ : L) (d : Bool) (w w' : TWord L) : Prop :=
  ∃ (A B u u' : TWord L) (l bs r : List L), CurlRule ℓ d bs u u' ∧
    BWord.bands B.erase = some (l ++ bs ++ r) ∧
    w = A ++ u.shiftPos l.length ++ B ∧ w' = A ++ u'.shiftPos l.length ++ B

omit [DecidableEq L] in
/-- **A curl step at a generic parameter** scales the value by the curl factor. -/
theorem CurlStep.eval_eq {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) {ℓ : L} {d : Bool} {w w' : TWord L}
    (h : CurlStep ℓ d w w') (hd : ∀ j, j < ν ℓ + ν ℓ + 2 → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.eval a ν w.erase = curlFac a (ν ℓ) d • BWord.eval a ν w'.erase := by
  obtain ⟨A, B, u, u', l, bs, r, hρ, hB, rfl, rfl⟩ := h
  obtain ⟨out, h1, h2⟩ := hρ.bands_spec
  have h1' := BWord.bandsFrom_shiftPos l r h1
  have h2' := BWord.bandsFrom_shiftPos l r h2
  rw [← TWord.erase_shiftPos] at h1' h2'
  have he : BWord.evalFrom a ν (l ++ bs ++ r) (u.shiftPos l.length).erase =
      curlFac a (ν ℓ) d • BWord.evalFrom a ν (l ++ bs ++ r) (u'.shiftPos l.length).erase := by
    rw [TWord.erase_shiftPos, TWord.erase_shiftPos, BWord.evalFrom_shiftPos _ ν l r h1,
      BWord.evalFrom_shiftPos _ ν l r h2, hρ.evalFrom_window a ν hd, sh_smul]
  simp only [TWord.erase_append]
  exact BWord.eval_rewrite_smul a ν h1' h2' he A.erase hB

omit [DecidableEq L] in
/-- A curl step keeps a closed word closed. -/
theorem CurlStep.bands_eq {ℓ : L} {d : Bool} {w w' : TWord L} (h : CurlStep ℓ d w w') :
    BWord.bands w.erase = BWord.bands w'.erase := by
  obtain ⟨A, B, u, u', l, bs, r, hρ, hB, rfl, rfl⟩ := h
  obtain ⟨out, h1, h2⟩ := hρ.bands_spec
  have h1' := BWord.bandsFrom_shiftPos l r h1
  have h2' := BWord.bandsFrom_shiftPos l r h2
  rw [← TWord.erase_shiftPos] at h1' h2'
  simp only [TWord.erase_append]
  exact BWord.bands_rewrite (h1'.trans h2'.symm) A.erase hB

/-- **A curl step at a root of unity**: at a root angle `θ₀` of level `r`, the closed value of a closed word `w` is
`θ(ν ℓ)^{±1}` times that of `w'`, the word with the curl removed, for every colouring under which both words are
admissible with colours at most `r - 2` (so every colour `ν ℓ ≤ r - 2` of the curled band). Proved at generic angles
from `CurlStep.eval_eq` (whose bound `2 ν ℓ + 2` holds near every angle, `eventually_generic`) and carried to `θ₀` by
continuity in the angle (`BWord.entryCont_evalFrom`). -/
theorem CurlStep.closedVal_eq {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {ν : L → ℕ} {ℓ : L} {d : Bool}
    {w w' : TWord L} (h : CurlStep ℓ d w w') (hcl : BWord.bands w.erase = some [])
    (hw : BWord.AdmFrom ν [] w.erase ∧ BWord.BoundFrom ν (r - 2) [] w.erase)
    (hw' : BWord.AdmFrom ν [] w'.erase ∧ BWord.BoundFrom ν (r - 2) [] w'.erase) :
    closedVal (BWord.eval (aHalf θ₀) ν w.erase) = curlFac (aHalf θ₀) (ν ℓ) d *
      closedVal (BWord.eval (aHalf θ₀) ν w'.erase) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hcont : ∀ v : TWord L, BWord.bands v.erase = some [] →
      BWord.AdmFrom ν [] v.erase ∧ BWord.BoundFrom ν (r - 2) [] v.erase →
      ContinuousAt (fun θ => closedVal (BWord.eval (aHalf θ) ν v.erase)) θ₀ := by
    intro v hv ⟨ha, hb⟩
    have hc := BWord.entryCont_evalFrom θ₀ hd ν [] 0 v.erase (by rwa [← BWord.bands_eq_bandsFrom]) ha
      (hb.mono (by omega))
    exact ((hc.cast_counts (by simp [bandStrands]) (by simp [bandStrands])).congr fun θ => by
      rw [BWord.eval_eq_evalFrom]).continuousAt_closedVal
  have hfac : ContinuousAt (fun θ => curlFac (aHalf θ) (ν ℓ) d) θ₀ := by
    cases d
    · exact ((continuous_twistEig_aHalf _ _ _).continuousAt.inv₀ (twistEig_ne_zero _ _ _ _))
    · exact (continuous_twistEig_aHalf _ _ _).continuousAt
  refine eq_of_continuousAt_of_eventually_ne (f := fun θ => closedVal (BWord.eval (aHalf θ) ν w.erase))
    (g := fun θ => curlFac (aHalf θ) (ν ℓ) d * closedVal (BWord.eval (aHalf θ) ν w'.erase))
    (hcont w hcl hw) (hfac.mul (hcont w' (h.bands_eq ▸ hcl) hw')) ?_
  filter_upwards [eventually_generic θ₀ (ν ℓ + ν ℓ + 2)] with θ hθ
  rw [h.eval_eq (aHalf θ) ν (fun j hj => by rw [aHalf_sq]; exact hθ.1 j hj.le), closedVal_smul]

/-- The factor of a half-twist at a vertex with legs of colours `m`, `b` and channel `i`: `λ(m, b; i)` for the direct
crossing (`d = true`) and `λ(m, b; i)⁻¹` for the inverse crossing. -/
noncomputable def htFac {k : Type*} [Field k] (a : kˣ) (m b i : ℕ) (d : Bool) : k :=
  if d then twistEig a m b i else (twistEig a m b i)⁻¹

/-- The half-twist factor does not vanish. -/
theorem htFac_ne_zero {k : Type*} [Field k] (a : kˣ) (m b i : ℕ) (d : Bool) : htFac a m b i d ≠ 0 := by
  cases d <;> simp [htFac, twistEig_ne_zero]

/-- **The half-twist windows** at a vertex with legs `x`, `y` and merged band `e`, crossing sense `d`, at band
position `0`: a crossing of the two legs of a vertex, or of the two bands entering a dual vertex, and the vertex with
its legs exchanged (respectively the dual vertex alone). -/
inductive HTRule (x y e : L) (d : Bool) : List L → TWord L → TWord L → Prop
  /-- The two legs of the vertex `V 0 x y` cross. -/
  | V (t : Bool) : HTRule x y e d [e] [(.X 0 d, t), (.V 0 x y, false)] [(.V 0 y x, false)]
  /-- The two bands `x`, `y` cross before the dual vertex `W 0 e` joins them. -/
  | W (t : Bool) : HTRule x y e d [x, y] [(.W 0 e, false), (.X 0 d, t)] [(.W 0 e, false)]

omit [DecidableEq L] in
/-- A half-twist window and its rewrite run from the same bands to the same bands. -/
theorem HTRule.bands_spec {x y e : L} {d : Bool} {bs : List L} {u u' : TWord L} (h : HTRule x y e d bs u u') :
    ∃ out, BWord.bandsFrom bs u.erase = some out ∧ BWord.bandsFrom bs u'.erase = some out := by
  cases h <;> exact ⟨_, rfl, rfl⟩

omit [DecidableEq L] in
/-- **The half-twist window at a generic parameter**: when the quantum integers below `ν x + ν y + 2` do not vanish,
an admissible half-twist window is `λ(ν x, ν y; i)^{±1}` times the window without the crossing,
`i = (ν x + ν y - ν e) / 2`. -/
theorem HTRule.evalFrom_window {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) {x y e : L} {d : Bool} {bs : List L}
    {u u' : TWord L} (h : HTRule x y e d bs u u') (hadm : BWord.AdmFrom ν bs u.erase)
    (hd : ∀ j, j < ν x + ν y + 2 → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν bs u.erase = htFac a (ν x) (ν y) ((ν x + ν y - ν e) / 2) d • BWord.evalFrom a ν bs u'.erase := by
  cases h with
  | V t =>
    obtain ⟨f, h1, h2, h3⟩ : ∃ f, f ≤ ν x ∧ f ≤ ν y ∧ ν e + 2 * f = ν x + ν y := by
      simpa [TWord.erase, BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm] using hadm
    have hi : (ν x + ν y - ν e) / 2 = f := by omega
    have hi' : (ν y + ν x - ν e) / 2 = f := by omega
    cases d
    · have e' := twist_inv_Vop_sh a 0 (m := ν y) (b := ν x) h2 h1 hd (by omega)
      rw [twistEig_comm a h2 h1] at e'
      simp only [Lightlike.TemperleyLieb.sh_zero_left] at e'
      simpa [TWord.erase, BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, htFac, hi, hi', Lightlike.TemperleyLieb.sh_zero_left]
        using e'
    · have e' := twist_Vop' a (m := ν x) (b := ν y) h1 h2 hd le_rfl
      simpa [TWord.erase, BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, htFac, hi, hi', Lightlike.TemperleyLieb.sh_zero_left]
        using e'
  | W t =>
    obtain ⟨f, h2, h1, h3⟩ : ∃ f, f ≤ ν y ∧ f ≤ ν x ∧ ν e + 2 * f = ν y + ν x := by
      simpa [TWord.erase, BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm] using hadm
    have hi : (ν x + ν y - ν e) / 2 = f := by omega
    have hi' : (ν y + ν x - ν e) / 2 = f := by omega
    cases d
    · have e1 := twist_Wop' a (m := ν x) (b := ν y) h1 h2 hd le_rfl
      have hc : bundleX (a : k) (eA a) 0 (ν y) (ν x) * bundleX ((a : k)⁻¹) (eA a) 0 (ν x) (ν y) = 1 := by
        simpa [crossCoef] using bundleX_crossCoef_cancel a true 0 (ν y) (ν x)
      have e' : Wop (a ^ 2) (ν y) (ν x) f * bundleX ((a : k)⁻¹) (eA a) 0 (ν x) (ν y) =
          (twistEig a (ν x) (ν y) f)⁻¹ • Wop (a ^ 2) (ν x) (ν y) f := by
        rw [eq_inv_smul_iff₀ (twistEig_ne_zero' a _ _ _), ← smul_mul_assoc, ← e1, mul_assoc, hc, mul_one]
      simpa [TWord.erase, BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, htFac, hi, hi', Lightlike.TemperleyLieb.sh_zero_left]
        using e'
    · have e' := twist_Wop' a (m := ν y) (b := ν x) h2 h1 hd (by omega)
      rw [twistEig_comm a h2 h1] at e'
      simpa [TWord.erase, BWord.evalFrom, BWord.bandsFrom, BGenB.bands, BGenB.op, strandsBelow, htFac, hi, hi', Lightlike.TemperleyLieb.sh_zero_left]
        using e'

/-- **One half-twist step**: a half-twist window of `w` at band position `|l|`, on the bands `l ++ bs ++ r`, is
untwisted in `w'`. -/
def HTStep (x y e : L) (d : Bool) (w w' : TWord L) : Prop :=
  ∃ (A B u u' : TWord L) (l bs r : List L), HTRule x y e d bs u u' ∧
    BWord.bands B.erase = some (l ++ bs ++ r) ∧
    w = A ++ u.shiftPos l.length ++ B ∧ w' = A ++ u'.shiftPos l.length ++ B

omit [DecidableEq L] in
/-- **A half-twist step at a generic parameter** scales the value of an admissible word by the half-twist factor. -/
theorem HTStep.eval_eq {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) {x y e : L} {d : Bool} {w w' : TWord L}
    (h : HTStep x y e d w w') (hadm : BWord.AdmFrom ν [] w.erase)
    (hd : ∀ j, j < ν x + ν y + 2 → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.eval a ν w.erase = htFac a (ν x) (ν y) ((ν x + ν y - ν e) / 2) d • BWord.eval a ν w'.erase := by
  obtain ⟨A, B, u, u', l, bs, r, hρ, hB, rfl, rfl⟩ := h
  obtain ⟨out, h1, h2⟩ := hρ.bands_spec
  have hB' : BWord.bandsFrom [] B.erase = some (l ++ bs ++ r) := by rwa [← BWord.bands_eq_bandsFrom]
  have hwin : BWord.AdmFrom ν bs u.erase := by
    simp only [TWord.erase_append] at hadm
    have := (hadm.append_left hB').of_append
    rw [TWord.erase_shiftPos] at this
    exact (BWord.admFrom_shiftPos ν l r h1).1 this
  have h1' := BWord.bandsFrom_shiftPos l r h1
  have h2' := BWord.bandsFrom_shiftPos l r h2
  rw [← TWord.erase_shiftPos] at h1' h2'
  have he : BWord.evalFrom a ν (l ++ bs ++ r) (u.shiftPos l.length).erase =
      htFac a (ν x) (ν y) ((ν x + ν y - ν e) / 2) d • BWord.evalFrom a ν (l ++ bs ++ r) (u'.shiftPos l.length).erase := by
    rw [TWord.erase_shiftPos, TWord.erase_shiftPos, BWord.evalFrom_shiftPos _ ν l r h1,
      BWord.evalFrom_shiftPos _ ν l r h2, hρ.evalFrom_window a ν hwin hd, sh_smul]
  simp only [TWord.erase_append]
  exact BWord.eval_rewrite_smul a ν h1' h2' he A.erase hB

omit [DecidableEq L] in
/-- A half-twist step keeps a closed word closed. -/
theorem HTStep.bands_eq {x y e : L} {d : Bool} {w w' : TWord L} (h : HTStep x y e d w w') :
    BWord.bands w.erase = BWord.bands w'.erase := by
  obtain ⟨A, B, u, u', l, bs, r, hρ, hB, rfl, rfl⟩ := h
  obtain ⟨out, h1, h2⟩ := hρ.bands_spec
  have h1' := BWord.bandsFrom_shiftPos l r h1
  have h2' := BWord.bandsFrom_shiftPos l r h2
  rw [← TWord.erase_shiftPos] at h1' h2'
  simp only [TWord.erase_append]
  exact BWord.bands_rewrite (h1'.trans h2'.symm) A.erase hB

/-- **A half-twist step at a root of unity**: at a root angle `θ₀` of level `r`, the closed value of a closed word `w`
is `λ(ν x, ν y; i)^{±1}` times that of `w'`, the word with the half-twist undone, `i = (ν x + ν y - ν e) / 2`, for
every colouring under which both words are admissible with colours at most `r - 2`. Proved at generic angles from
`HTStep.eval_eq`, whose bound `ν x + ν y + 2` holds near every angle (`eventually_generic`), and carried to `θ₀` by
continuity in the angle (`BWord.entryCont_evalFrom`), as for the curl. -/
theorem HTStep.closedVal_eq {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {ν : L → ℕ} {x y e : L}
    {d : Bool} {w w' : TWord L} (h : HTStep x y e d w w') (hcl : BWord.bands w.erase = some [])
    (hw : BWord.AdmFrom ν [] w.erase ∧ BWord.BoundFrom ν (r - 2) [] w.erase)
    (hw' : BWord.AdmFrom ν [] w'.erase ∧ BWord.BoundFrom ν (r - 2) [] w'.erase) :
    closedVal (BWord.eval (aHalf θ₀) ν w.erase) = htFac (aHalf θ₀) (ν x) (ν y) ((ν x + ν y - ν e) / 2) d *
      closedVal (BWord.eval (aHalf θ₀) ν w'.erase) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hcont : ∀ v : TWord L, BWord.bands v.erase = some [] →
      BWord.AdmFrom ν [] v.erase ∧ BWord.BoundFrom ν (r - 2) [] v.erase →
      ContinuousAt (fun θ => closedVal (BWord.eval (aHalf θ) ν v.erase)) θ₀ := by
    intro v hv ⟨ha, hb⟩
    have hc := BWord.entryCont_evalFrom θ₀ hd ν [] 0 v.erase (by rwa [← BWord.bands_eq_bandsFrom]) ha
      (hb.mono (by omega))
    exact ((hc.cast_counts (by simp [bandStrands]) (by simp [bandStrands])).congr fun θ => by
      rw [BWord.eval_eq_evalFrom]).continuousAt_closedVal
  have hfac : ContinuousAt (fun θ => htFac (aHalf θ) (ν x) (ν y) ((ν x + ν y - ν e) / 2) d) θ₀ := by
    cases d
    · exact ((continuous_twistEig_aHalf _ _ _).continuousAt.inv₀ (twistEig_ne_zero _ _ _ _))
    · exact (continuous_twistEig_aHalf _ _ _).continuousAt
  refine eq_of_continuousAt_of_eventually_ne (f := fun θ => closedVal (BWord.eval (aHalf θ) ν w.erase))
    (g := fun θ => htFac (aHalf θ) (ν x) (ν y) ((ν x + ν y - ν e) / 2) d * closedVal (BWord.eval (aHalf θ) ν w'.erase))
    (hcont w hcl hw) (hfac.mul (hcont w' (h.bands_eq ▸ hcl) hw')) ?_
  filter_upwards [eventually_generic θ₀ (ν x + ν y + 2)] with θ hθ
  rw [h.eval_eq (aHalf θ) ν hw.1 (fun j hj => by rw [aHalf_sq]; exact hθ.1 j hj.le), closedVal_smul]

/-! ### Chains of walks and scaled steps -/

/-- **A scaled walk** from `w` to `w'` with factor `c`, at the root angle `θ₀` of level `r` and the colouring `ν`:
extended walks (each with the admissibility of every word it reaches, the hypothesis of `WalkX.closedVal_eq`) and
scaled steps in either direction (a backward step divides by its factor, which must not vanish). -/
inductive WalkK (r : ℕ) (θ₀ : ℝ) (ν : L → ℕ) : TWord L → TWord L → ℂ → Prop
  /-- The empty chain, factor `1`. -/
  | refl (w : TWord L) : WalkK r θ₀ ν w w 1
  /-- An extended walk, whose reachable words are admissible with colours at most `r - 2`, then a chain. -/
  | walk {w v w' : TWord L} {c : ℂ} (h : WalkX w v)
      (hadm : ∀ u, WalkX w u → BWord.AdmFrom ν [] u.erase ∧ BWord.BoundFrom ν (r - 2) [] u.erase)
      (t : WalkK r θ₀ ν v w' c) : WalkK r θ₀ ν w w' c
  /-- A scaled step forward, then a chain. -/
  | scaled {w v w' : TWord L} {c c' : ℂ} (h : ScaledStep (aHalf θ₀) ν w v c) (t : WalkK r θ₀ ν v w' c') :
      WalkK r θ₀ ν w w' (c * c')
  /-- A scaled step backward, with a nonzero factor, then a chain. -/
  | scaledRev {w v w' : TWord L} {c c' : ℂ} (h : ScaledStep (aHalf θ₀) ν v w c) (hc : c ≠ 0)
      (t : WalkK r θ₀ ν v w' c') : WalkK r θ₀ ν w w' (c⁻¹ * c')
  /-- A curl removed from a closed word, both words admissible with colours at most `r - 2`, then a chain. -/
  | curl {w v w' : TWord L} {c' : ℂ} {ℓ : L} {d : Bool} (h : CurlStep ℓ d w v) (hcl : BWord.bands w.erase = some [])
      (hw : BWord.AdmFrom ν [] w.erase ∧ BWord.BoundFrom ν (r - 2) [] w.erase)
      (hv : BWord.AdmFrom ν [] v.erase ∧ BWord.BoundFrom ν (r - 2) [] v.erase)
      (t : WalkK r θ₀ ν v w' c') : WalkK r θ₀ ν w w' (curlFac (aHalf θ₀) (ν ℓ) d * c')
  /-- A curl created in a closed word, both words admissible with colours at most `r - 2`, then a chain. -/
  | curlRev {w v w' : TWord L} {c' : ℂ} {ℓ : L} {d : Bool} (h : CurlStep ℓ d v w)
      (hcl : BWord.bands v.erase = some [])
      (hv : BWord.AdmFrom ν [] v.erase ∧ BWord.BoundFrom ν (r - 2) [] v.erase)
      (hw : BWord.AdmFrom ν [] w.erase ∧ BWord.BoundFrom ν (r - 2) [] w.erase)
      (t : WalkK r θ₀ ν v w' c') : WalkK r θ₀ ν w w' ((curlFac (aHalf θ₀) (ν ℓ) d)⁻¹ * c')
  /-- A half-twist undone in a closed word, both words admissible with colours at most `r - 2`, then a chain. -/
  | ht {w v w' : TWord L} {c' : ℂ} {x y e : L} {d : Bool} (h : HTStep x y e d w v)
      (hcl : BWord.bands w.erase = some [])
      (hw : BWord.AdmFrom ν [] w.erase ∧ BWord.BoundFrom ν (r - 2) [] w.erase)
      (hv : BWord.AdmFrom ν [] v.erase ∧ BWord.BoundFrom ν (r - 2) [] v.erase)
      (t : WalkK r θ₀ ν v w' c') : WalkK r θ₀ ν w w' (htFac (aHalf θ₀) (ν x) (ν y) ((ν x + ν y - ν e) / 2) d * c')
  /-- A half-twist made in a closed word, both words admissible with colours at most `r - 2`, then a chain. -/
  | htRev {w v w' : TWord L} {c' : ℂ} {x y e : L} {d : Bool} (h : HTStep x y e d v w)
      (hcl : BWord.bands v.erase = some [])
      (hv : BWord.AdmFrom ν [] v.erase ∧ BWord.BoundFrom ν (r - 2) [] v.erase)
      (hw : BWord.AdmFrom ν [] w.erase ∧ BWord.BoundFrom ν (r - 2) [] w.erase)
      (t : WalkK r θ₀ ν v w' c') :
      WalkK r θ₀ ν w w' ((htFac (aHalf θ₀) (ν x) (ν y) ((ν x + ν y - ν e) / 2) d)⁻¹ * c')

/-- **A scaled walk multiplies the closed value by its factor** at a root angle: the closed value of `w` is `c` times
that of `w'`. -/
theorem WalkK.closedVal_eq {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {ν : L → ℕ} {w w' : TWord L}
    {c : ℂ} (h : WalkK r θ₀ ν w w' c) :
    closedVal (BWord.eval (aHalf θ₀) ν w.erase) = c * closedVal (BWord.eval (aHalf θ₀) ν w'.erase) := by
  induction h with
  | refl => rw [one_mul]
  | walk h hadm _ ih => rw [h.closedVal_eq hθ₀ hr ν hadm, ih]
  | scaled h _ ih => rw [h.eval_eq, closedVal_smul, ih, mul_assoc]
  | @scaledRev w v w' c c' h hc _ ih =>
    have e := congrArg closedVal h.eval_eq
    rw [closedVal_smul] at e
    rw [mul_assoc, ← ih, e, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  | curl h hcl hw hv _ ih => rw [h.closedVal_eq hθ₀ hr hcl hw hv, ih, mul_assoc]
  | @curlRev w v w' c' ℓ d h hcl hv hw _ ih =>
    rw [mul_assoc, ← ih, h.closedVal_eq hθ₀ hr hcl hv hw, ← mul_assoc, inv_mul_cancel₀ (curlFac_ne_zero _ _ _),
      one_mul]
  | ht h hcl hw hv _ ih => rw [h.closedVal_eq hθ₀ hr hcl hw hv, ih, mul_assoc]
  | @htRev w v w' c' x y e d h hcl hv hw _ ih =>
    rw [mul_assoc, ← ih, h.closedVal_eq hθ₀ hr hcl hv hw, ← mul_assoc, inv_mul_cancel₀ (htFac_ne_zero _ _ _ _ _),
      one_mul]

/-! ### Trust checks -/

omit [DecidableEq L] in
/-- Non-vacuity: a free projected loop is a scaled walk to the empty word with factor `Δ_{ν ℓ}`, so its closed value
is `Δ_{ν ℓ}`. -/
example {r : ℕ} {θ₀ : ℝ} (ν : L → ℕ) (ℓ : L)
    (hd : ∀ j, j < ν ℓ → chebD (loopVal ((aHalf θ₀) ^ 2)) j ≠ 0) :
    WalkK r θ₀ ν [(.cap 0, false), (.jw 0, false), (.cup 0 ℓ, false)] [] (chebD (loopVal ((aHalf θ₀) ^ 2)) (ν ℓ) * 1) :=
  .scaled ⟨[], [], _, _, [], [], [], ScaledRule.loop ℓ hd, rfl, rfl, rfl⟩ (.refl _)

omit [DecidableEq L] in
/-- Control: the factor of a loop window is forced; a loop window with any other factor is no scaled rule. -/
example {k : Type*} [Field k] (a : kˣ) (ν : L → ℕ) (ℓ : L) {bs : List L} {c : k}
    (h : ScaledRule a ν bs [(.cap 0, false), (.jw 0, false), (.cup 0 ℓ, false)] [] c) :
    c = chebD (loopVal (a ^ 2)) (ν ℓ) := by
  cases h; rfl

omit [DecidableEq L] in
/-- Non-vacuity: a projected cup closed by a cap, with a direct crossing on its legs, is one curl step away from the
same loop without the crossing. -/
example (ℓ : L) : CurlStep ℓ true [(.cap 0, false), (.X 0 true, false), (.jw 0, false), (.jw 1, false), (.cup 0 ℓ, false)]
    [(.cap 0, false), (.jw 0, false), (.jw 1, false), (.cup 0 ℓ, false)] :=
  ⟨[(.cap 0, false)], [], _, _, [], [], [], CurlRule.cup false, rfl, rfl, rfl⟩

omit [DecidableEq L] in
/-- Control: a crossing on the legs of a cup with no projectors is no curl window (on an unprojected band the curl is
not a scalar). -/
example (ℓ : L) (d : Bool) {bs : List L} :
    ¬ CurlRule ℓ d bs [(.X 0 d, false), (.cup 0 ℓ, false)] [(.cup 0 ℓ, false)] := by
  intro h; cases h

omit [DecidableEq L] in
/-- Non-vacuity: a theta graph drawn with a direct crossing of two legs of its lower vertex is one half-twist step
away from the drawing with those legs exchanged. -/
example (x y e : L) : HTStep x y e true
    [(.cap 0, false), (.W 0 e, false), (.X 0 true, false), (.V 0 x y, false), (.cup 0 e, false)]
    [(.cap 0, false), (.W 0 e, false), (.V 0 y x, false), (.cup 0 e, false)] :=
  ⟨[(.cap 0, false), (.W 0 e, false)], [(.cup 0 e, false)], _, _, [], [e], [e], HTRule.V false, rfl, rfl, rfl⟩

omit [DecidableEq L] in
/-- Control: the half-twist factor is not `1` in general: at the vertex of legs `1`, `1` and channel `0` it is
`λ(1, 1; 0) = a`, not `1` unless `a = 1`. -/
example {k : Type*} [Field k] (a : kˣ) : htFac a 1 1 0 true = (a : k) := by
  simp [htFac, twistEig]

omit [DecidableEq L] in
/-- Control: a crossing of a vertex's leg with a band beside it is no half-twist window. -/
example (x y e c : L) (d : Bool) :
    ¬ HTRule x y e d [e, c] [(.X 1 d, false), (.V 0 x y, false)] [(.V 0 y x, false)] := by
  intro h; cases h

end Lightlike.TemperleyLieb
