import Mathlib
import Lightlike.Diagram.LongCompleteness
import Lightlike.Diagram.BandBlockPass
import Lightlike.Diagram.BandCrossRotate
import Lightlike.Diagram.BandJwAbsorb
import Lightlike.TemperleyLieb.VertexBend
import Lightlike.TemperleyLieb.Slide
import Lightlike.TemperleyLieb.CrossingInverse

/-!
# More window moves for walks: cancelling crossings, zigzags and rotations

The walk of `LongCompleteness` (`Walk`, `Walk.closedVal_eq`) rewrites windows of a tagged band word by the rules
`WalkRule`: interchanges, turns, end boxes and passages. This file adds the planar and second Reidemeister moves that
have an evaluation lemma but no walk rule, as window rules at band position `0` (`ExtraRule`):
* `cancel`: two crossings of opposite senses on the same pair of bands cancel (`BWord.evalFrom_crossCancel`);
* `zigR`, `zigL`: a zigzag of a band straightens (`BWord.evalFrom_zigR`, `BWord.evalFrom_zigL`);
* `cupRot`, `capRot`: a crossing next to a cup or a cap turns around it (`BWord.evalFrom_crossCupRot`,
  `BWord.evalFrom_crossCapRot`).
The projectors move by the window rules `JwRule`, each an identity of the Temperley–Lieb algebra:
* `absV`, `absW`, `legV0`, `legV1`, `legW0`, `legW1`: a vertex absorbs a projector on its merged band or on one leg
  (`BWord.evalFrom_jwAbsorbV`, `…W`, `…VLeg`, `…WLeg`); the parity and triangle conditions these need are read off
  the admissibility of the vertex (`BGenB.Adm`), so they hold for every admissible colouring, with no further
  restriction;
* `idem`: two projectors on one band are one (`jwAt_idem`);
* `cupSlide`, `capSlide`: a projector on one leg of a cup or a cap moves to the other leg (`jwAt_mul_nestCup_slide`,
  `nestCap_mul_jwAt_slide`; the cap's two colours are equal by admissibility);
* `crossL`, `crossR`: a projector passes a crossing of either sense (`bundleX_jw_left`, `bundleX_jw_right`).
They need the colours of their window at most `r - 2` at a root angle, like `WalkRule`.
`ExtraStep` and `JwStep` apply a rule at any band position of a word, in either direction, and `WalkX` is a chain of
walk steps, extra steps and projector steps. `WalkX.closedVal_eq`: along such a chain the closed value is unchanged at a root angle, for every
colouring under which every word of the chain is admissible with colours at most `r - 2` (the hypothesis of
`Walk.closedVal_eq`).

Two moves of the joins change the value by a scalar, so they are not steps of `WalkX`: the curl on a projected band
(the first Reidemeister move, factor `θ(m)^{±1}`) and the removal of a free projected loop (factor `Δ`). They are the
scaled steps of `WalkK` (`Lightlike.Diagram.WalkScaled`).
-/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

variable {L : Type*} [Inhabited L] [DecidableEq L]

/-- **The extra windows**, at band position `0`, with the bands entering them from below. Crossings carry any tags;
the other generators carry `false`. -/
inductive ExtraRule : List L → TWord L → TWord L → Prop
  /-- Two crossings of opposite senses on the bands `x, y` cancel. -/
  | cancel (x y : L) (d t t' : Bool) : ExtraRule [x, y] [(.X 0 (!d), t), (.X 0 d, t')] []
  /-- A zigzag to the right on the band `ℓ` straightens. -/
  | zigR (ℓ : L) : ExtraRule [ℓ] [(.cap 1, false), (.cup 0 ℓ, false)] []
  /-- A zigzag to the left on the band `ℓ` straightens. -/
  | zigL (ℓ : L) : ExtraRule [ℓ] [(.cap 0, false), (.cup 1 ℓ, false)] []
  /-- A crossing above a cup turns around the cup to its other side, changing its sense. -/
  | cupRot (b ℓ : L) (d t : Bool) : ExtraRule [b] [(.X 0 d, t), (.cup 1 ℓ, false)] [(.X 1 (!d), t), (.cup 0 ℓ, false)]
  /-- A crossing below a cap turns around the cap to its other side, changing its sense. -/
  | capRot (b e : L) (d t : Bool) :
      ExtraRule [b, e, b] [(.cap 1, false), (.X 0 d, t)] [(.cap 0, false), (.X 1 (!d), t)]

omit [DecidableEq L] in
/-- A window and its rewrite run from the same bands to the same bands. -/
theorem ExtraRule.bands_spec {bs : List L} {u u' : TWord L} (h : ExtraRule bs u u') :
    ∃ out, BWord.bandsFrom bs u.erase = some out ∧ BWord.bandsFrom bs u'.erase = some out := by
  cases h <;> exact ⟨_, rfl, rfl⟩

omit [DecidableEq L] in
/-- **An extra rule keeps the bands**, at any band position. -/
theorem ExtraRule.bandsFrom_eq {bs : List L} {u u' : TWord L} (h : ExtraRule bs u u') (l r : List L) :
    BWord.bandsFrom (l ++ bs ++ r) (u.shiftPos l.length).erase =
      BWord.bandsFrom (l ++ bs ++ r) (u'.shiftPos l.length).erase := by
  obtain ⟨out, h1, h2⟩ := h.bands_spec
  rw [TWord.erase_shiftPos, TWord.erase_shiftPos, BWord.bandsFrom_shiftPos l r h1, BWord.bandsFrom_shiftPos l r h2]

omit [DecidableEq L] in
/-- **An extra rule keeps the operator of its window**, with no hypothesis on the colouring. -/
theorem ExtraRule.evalFrom_window {k : Type*} [Field k] {bs : List L} {u u' : TWord L} (h : ExtraRule bs u u')
    (a : kˣ) (ν : L → ℕ) : BWord.evalFrom a ν bs u.erase = BWord.evalFrom a ν bs u'.erase := by
  cases h with
  | cancel x y d t t' =>
    exact BWord.evalFrom_crossCancel a ν (bs := [x, y]) (i := 0) (by simp) d
  | zigR ℓ => exact BWord.evalFrom_zigR a ν [] [] ℓ (i := 0) rfl
  | zigL ℓ => exact BWord.evalFrom_zigL a ν [] [] ℓ (i := 0) rfl
  | cupRot b ℓ d t => exact BWord.evalFrom_crossCupRot a ν [] [] b ℓ d (i := 0) rfl
  | capRot b e d t => exact BWord.evalFrom_crossCapRot a ν [] [] b e b d (i := 0) rfl rfl

omit [DecidableEq L] in
/-- **An extra rule keeps the operator**, at any band position. -/
theorem ExtraRule.evalFrom_eq {k : Type*} [Field k] {bs : List L} {u u' : TWord L} (h : ExtraRule bs u u')
    (a : kˣ) (ν : L → ℕ) (l rr : List L) :
    BWord.evalFrom a ν (l ++ bs ++ rr) (u.shiftPos l.length).erase =
      BWord.evalFrom a ν (l ++ bs ++ rr) (u'.shiftPos l.length).erase := by
  obtain ⟨out, h1, h2⟩ := h.bands_spec
  rw [TWord.erase_shiftPos, TWord.erase_shiftPos, BWord.evalFrom_shiftPos _ ν l rr h1,
    BWord.evalFrom_shiftPos _ ν l rr h2, h.evalFrom_window a ν]

/-- **One extra step**: a window of `w` at band position `p`, on the bands `l ++ bs ++ r` with `|l| = p`, is rewritten
by an extra rule, in either direction. -/
def ExtraStep (w w' : TWord L) : Prop :=
  ∃ (A B u u' : TWord L) (l bs r : List L), (ExtraRule bs u u' ∨ ExtraRule bs u' u) ∧
    BWord.bands B.erase = some (l ++ bs ++ r) ∧
    w = A ++ u.shiftPos l.length ++ B ∧ w' = A ++ u'.shiftPos l.length ++ B

omit [Inhabited L] [DecidableEq L] in
/-- A projector passes the bundle crossing of either sense from its left block to its right. -/
theorem bundleX_jwAt_left_sign {k : Type*} [Field k] (a : kˣ) (d : Bool) (m n : ℕ) :
    bundleX (if d then (a : k) else (a : k)⁻¹) (eA a) 0 m n * jwAt (a ^ 2) 0 m =
      jwAt (a ^ 2) n m * bundleX (if d then (a : k) else (a : k)⁻¹) (eA a) 0 m n := by
  cases d
  · simpa [jwAt, eA] using bundleX_jw_left (inv_ne_zero a.ne_zero) (isTL_eA_inv (k := k) a) (loopVal (a ^ 2)) 0 m n
  · simpa [jwAt, eA] using bundleX_jw_left a.ne_zero (isTL_eA (k := k) a) (loopVal (a ^ 2)) 0 m n

omit [Inhabited L] [DecidableEq L] in
/-- A projector passes the bundle crossing of either sense from its right block to its left. -/
theorem bundleX_jwAt_right_sign {k : Type*} [Field k] (a : kˣ) (d : Bool) (m n : ℕ) :
    bundleX (if d then (a : k) else (a : k)⁻¹) (eA a) 0 m n * jwAt (a ^ 2) m n =
      jwAt (a ^ 2) 0 n * bundleX (if d then (a : k) else (a : k)⁻¹) (eA a) 0 m n := by
  cases d
  · simpa [jwAt, eA] using bundleX_jw_right (inv_ne_zero a.ne_zero) (isTL_eA_inv (k := k) a) (loopVal (a ^ 2)) 0 m n
  · simpa [jwAt, eA] using bundleX_jw_right a.ne_zero (isTL_eA (k := k) a) (loopVal (a ^ 2)) 0 m n

/-- **The projector windows**, at band position `0`, with the bands entering them from below. Crossings carry any
tags; the other generators carry `false`. -/
inductive JwRule : List L → TWord L → TWord L → Prop
  /-- A vertex absorbs a projector on the band it splits. -/
  | absV (x y e : L) : JwRule [e] [(.V 0 x y, false), (.jw 0, false)] [(.V 0 x y, false)]
  /-- A dual vertex absorbs a projector on the band it produces. -/
  | absW (x y e : L) : JwRule [x, y] [(.jw 0, false), (.W 0 e, false)] [(.W 0 e, false)]
  /-- A vertex absorbs a projector on its left leg. -/
  | legV0 (x y e : L) : JwRule [e] [(.jw 0, false), (.V 0 x y, false)] [(.V 0 x y, false)]
  /-- A vertex absorbs a projector on its right leg. -/
  | legV1 (x y e : L) : JwRule [e] [(.jw 1, false), (.V 0 x y, false)] [(.V 0 x y, false)]
  /-- A dual vertex absorbs a projector on its left leg. -/
  | legW0 (x y e : L) : JwRule [x, y] [(.W 0 e, false), (.jw 0, false)] [(.W 0 e, false)]
  /-- A dual vertex absorbs a projector on its right leg. -/
  | legW1 (x y e : L) : JwRule [x, y] [(.W 0 e, false), (.jw 1, false)] [(.W 0 e, false)]
  /-- Two projectors on one band are one. -/
  | idem (b : L) : JwRule [b] [(.jw 0, false), (.jw 0, false)] [(.jw 0, false)]
  /-- A projector on the right leg of a cup moves to its left leg. -/
  | cupSlide (ℓ : L) : JwRule [] [(.jw 1, false), (.cup 0 ℓ, false)] [(.jw 0, false), (.cup 0 ℓ, false)]
  /-- A projector on the right leg of a cap moves to its left leg; the two colours of a cap are equal by admissibility. -/
  | capSlide (b c : L) : JwRule [b, c] [(.cap 0, false), (.jw 1, false)] [(.cap 0, false), (.jw 0, false)]
  /-- A projector on the left band below a crossing passes it, to the right band above. -/
  | crossL (b c : L) (d t : Bool) : JwRule [b, c] [(.X 0 d, t), (.jw 0, false)] [(.jw 1, false), (.X 0 d, t)]
  /-- A projector on the right band below a crossing passes it, to the left band above. -/
  | crossR (b c : L) (d t : Bool) : JwRule [b, c] [(.X 0 d, t), (.jw 1, false)] [(.jw 0, false), (.X 0 d, t)]

omit [DecidableEq L] in
/-- A projector window and its rewrite run from the same bands to the same bands. -/
theorem JwRule.bands_spec {bs : List L} {u u' : TWord L} (h : JwRule bs u u') :
    ∃ out, BWord.bandsFrom bs u.erase = some out ∧ BWord.bandsFrom bs u'.erase = some out := by
  cases h <;> exact ⟨_, rfl, rfl⟩

omit [DecidableEq L] in
/-- **A projector rule keeps the operator of its window**, for every colouring under which the window is admissible
with colours at most `N`, where the Chebyshev values up to `N` are nonzero. The vertex absorptions take their parity
and triangle conditions from the admissibility of the vertex. -/
theorem JwRule.evalFrom_window {k : Type*} [Field k] {bs : List L} {u u' : TWord L} (h : JwRule bs u u')
    (a : kˣ) (ν : L → ℕ) {N : ℕ} (hadm : BWord.AdmFrom ν bs u.erase)
    (hbnd : BWord.BoundFrom ν N bs u.erase) (hd : ∀ j, j ≤ N → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν bs u.erase = BWord.evalFrom a ν bs u'.erase := by
  have hs := hbnd.start
  cases h with
  | absV x y e =>
    obtain ⟨f, h1, h2, h3⟩ : ∃ f, f ≤ ν x ∧ f ≤ ν y ∧ ν e + 2 * f = ν x + ν y := by
      simpa [TWord.erase, BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm] using hadm
    have he := hs e (by simp)
    simpa [TWord.erase] using BWord.evalFrom_jwAbsorbV a ν [] [] x y e (i := 0) rfl ⟨ν e + f, by omega⟩
      (by omega) (by omega) (by omega) (fun j hj => hd j (by omega))
  | absW x y e =>
    obtain ⟨f, h1, h2, h3⟩ : ∃ f, f ≤ ν x ∧ f ≤ ν y ∧ ν e + 2 * f = ν x + ν y := by
      simpa [TWord.erase, BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm] using hadm
    have hb := BWord.BoundFrom.finish hbnd (m := [e]) (by simp [TWord.erase, BWord.bandsFrom, BGenB.bands])
    have he := hb e (by simp)
    simpa [TWord.erase] using BWord.evalFrom_jwAbsorbW a ν [] [] x y e (i := 0) rfl ⟨ν e + f, by omega⟩
      (by omega) (by omega) (by omega) (fun j hj => hd j (by omega))
  | legV0 x y e =>
    have hb := BWord.BoundFrom.finish hbnd (m := [x, y]) (by simp [TWord.erase, BWord.bandsFrom, BGenB.bands])
    have hx := hb x (by simp); have hy := hb y (by simp)
    simpa [TWord.erase] using BWord.evalFrom_jwAbsorbVLeg a ν [] [] x y e (i := 0) rfl 0 (by norm_num)
      (fun j hj => hd j (by omega))
  | legV1 x y e =>
    have hb := BWord.BoundFrom.finish hbnd (m := [x, y]) (by simp [TWord.erase, BWord.bandsFrom, BGenB.bands])
    have hx := hb x (by simp); have hy := hb y (by simp)
    simpa [TWord.erase] using BWord.evalFrom_jwAbsorbVLeg a ν [] [] x y e (i := 0) rfl 1 (by norm_num)
      (fun j hj => hd j (by omega))
  | legW0 x y e =>
    have hx := hs x (by simp); have hy := hs y (by simp)
    simpa [TWord.erase] using BWord.evalFrom_jwAbsorbWLeg a ν [] [] x y e (i := 0) rfl 0 (by norm_num)
      (fun j hj => hd j (by omega))
  | legW1 x y e =>
    have hx := hs x (by simp); have hy := hs y (by simp)
    simpa [TWord.erase] using BWord.evalFrom_jwAbsorbWLeg a ν [] [] x y e (i := 0) rfl 1 (by norm_num)
      (fun j hj => hd j (by omega))
  | idem b =>
    have hb := hs b (by simp)
    have hp := jwAt_idem (k := k) (a ^ 2) (c := ν b) (N := ν b) le_rfl (fun j hj => hd j (by omega))
    simp only [TWord.erase, List.map_cons, List.map_nil]
    box_simp
    exact hp
  | cupSlide ℓ =>
    have hb := BWord.BoundFrom.finish hbnd (m := [ℓ, ℓ]) (by simp [TWord.erase, BWord.bandsFrom, BGenB.bands])
    have hl := hb ℓ (by simp)
    have hp := jwAt_mul_nestCup_slide (k := k) (a ^ 2) (l := 0) (i := ν ℓ) (m := ν ℓ) le_rfl
      (fun j hj => hd j (by omega))
    rw [zero_add, Nat.sub_self] at hp
    simp only [TWord.erase, List.map_cons, List.map_nil]
    box_simp
    exact hp
  | capSlide b c =>
    have hbc : ν b = ν c := by
      simpa [TWord.erase, BWord.AdmFrom, BWord.bandsFrom, BGenB.bands, BGenB.Adm] using hadm
    have hb := hs b (by simp)
    have hp := nestCap_mul_jwAt_slide (k := k) (a ^ 2) 0 (ν b) 0 (ν c) (by omega) (fun j hj => hd j (by omega))
    rw [zero_add, add_zero, Nat.sub_zero, hbc, Nat.sub_self] at hp
    simp only [TWord.erase, List.map_cons, List.map_nil]
    box_simp
    rw [hbc]; exact hp
  | crossL b c d t =>
    have hp := bundleX_jwAt_left_sign (k := k) a d (ν b) (ν c)
    simp only [TWord.erase, List.map_cons, List.map_nil]
    box_simp
    exact hp
  | crossR b c d t =>
    have hp := bundleX_jwAt_right_sign (k := k) a d (ν b) (ν c)
    simp only [TWord.erase, List.map_cons, List.map_nil]
    box_simp
    exact hp

omit [DecidableEq L] in
/-- **A projector rule keeps the bands**, at any band position. -/
theorem JwRule.bandsFrom_eq {bs : List L} {u u' : TWord L} (h : JwRule bs u u') (l r : List L) :
    BWord.bandsFrom (l ++ bs ++ r) (u.shiftPos l.length).erase =
      BWord.bandsFrom (l ++ bs ++ r) (u'.shiftPos l.length).erase := by
  obtain ⟨out, h1, h2⟩ := h.bands_spec
  rw [TWord.erase_shiftPos, TWord.erase_shiftPos, BWord.bandsFrom_shiftPos l r h1, BWord.bandsFrom_shiftPos l r h2]

omit [DecidableEq L] in
/-- **A projector rule keeps the value** at a root angle, at any band position, for every colouring under which the
window is admissible with colours at most `r - 2`. -/
theorem JwRule.evalFrom_eq {bs : List L} {u u' : TWord L} (h : JwRule bs u u') {r : ℕ}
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

/-- **One projector step**: a projector window of `w` at band position `|l|`, rewritten in either direction. -/
def JwStep (w w' : TWord L) : Prop :=
  ∃ (A B u u' : TWord L) (l bs r : List L), (JwRule bs u u' ∨ JwRule bs u' u) ∧
    BWord.bands B.erase = some (l ++ bs ++ r) ∧
    w = A ++ u.shiftPos l.length ++ B ∧ w' = A ++ u'.shiftPos l.length ++ B

/-- **An extended walk**: finitely many walk steps, extra steps and projector steps. -/
def WalkX : TWord L → TWord L → Prop :=
  Relation.ReflTransGen fun w w' => (∃ κ, WalkStep κ w w') ∨ ExtraStep w w' ∨ JwStep w w'

omit [DecidableEq L] in
/-- A walk is an extended walk. -/
theorem Walk.walkX {w w' : TWord L} (h : Walk w w') : WalkX w w' :=
  Relation.ReflTransGen.mono (fun _ _ hs => Or.inl hs) w w' h

omit [DecidableEq L] in
/-- **An extended walk keeps the closed value** at a root angle, for every colouring under which every word reachable
from `w` by the chain is admissible with colours at most `r - 2`. The extra steps need no hypothesis of their own; the
projector steps use the same one as the walk steps. -/
theorem WalkX.closedVal_eq {w w' : TWord L} (h : WalkX w w') {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (ν : L → ℕ) (hadm : ∀ v, WalkX w v → BWord.AdmFrom ν [] v.erase ∧ BWord.BoundFrom ν (r - 2) [] v.erase) :
    closedVal (BWord.eval (aHalf θ₀) ν w.erase) = closedVal (BWord.eval (aHalf θ₀) ν w'.erase) := by
  induction h with
  | refl => rfl
  | @tail b c hab hbc ih =>
    have hwc : WalkX w c := hab.tail hbc
    refine ih.trans (congrArg closedVal ?_)
    rcases hbc with ⟨κ, A, B, u, u', l, bs, r', hρ, hB, rfl, rfl⟩ | ⟨A, B, u, u', l, bs, r', hρ, hB, rfl, rfl⟩ |
      ⟨A, B, u, u', l, bs, r', hρ, hB, rfl, rfl⟩
    · have hB' : BWord.bandsFrom [] B.erase = some (l ++ bs ++ r') := by rwa [← BWord.bands_eq_bandsFrom]
      have win : ∀ v : TWord L, WalkX w (A ++ v ++ B) →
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
    · simp only [TWord.erase_append]
      rcases hρ with hρ | hρ
      · exact BWord.eval_rewrite _ ν (hρ.bandsFrom_eq l r') (hρ.evalFrom_eq _ ν l r') A.erase hB
      · exact (BWord.eval_rewrite _ ν (hρ.bandsFrom_eq l r') (hρ.evalFrom_eq _ ν l r') A.erase hB).symm
    · have hB' : BWord.bandsFrom [] B.erase = some (l ++ bs ++ r') := by rwa [← BWord.bands_eq_bandsFrom]
      have win : ∀ v : TWord L, WalkX w (A ++ v ++ B) →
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

/-! ### Trust checks -/

omit [DecidableEq L] in
/-- Non-vacuity: a closed loop with a right zigzag is one extra step away from the plain loop. -/
example (ℓ : L) : WalkX ([(.cap 0, false), (.cap 1, false), (.cup 0 ℓ, false), (.cup 0 ℓ, false)] : TWord L)
    [(.cap 0, false), (.cup 0 ℓ, false)] :=
  Relation.ReflTransGen.single (Or.inr (Or.inl ⟨[(.cap 0, false)], [(.cup 0 ℓ, false)], _, _, [], [ℓ], [ℓ],
    Or.inl (ExtraRule.zigR ℓ), rfl, rfl, rfl⟩))

omit [DecidableEq L] in
/-- Non-vacuity: two crossings of opposite senses on the middle bands of two nested loops cancel. -/
example (x : L) : WalkX ([(.cap 0, false), (.cap 2, false), (.X 1 false, false), (.X 1 true, false),
    (.cup 2 x, false), (.cup 0 x, false)] : TWord L) [(.cap 0, false), (.cap 2, false), (.cup 2 x, false),
    (.cup 0 x, false)] :=
  Relation.ReflTransGen.single (Or.inr (Or.inl ⟨[(.cap 0, false), (.cap 2, false)], [(.cup 2 x, false), (.cup 0 x, false)],
    _, _, [x], [x, x], [x], Or.inl (ExtraRule.cancel x x true false false), rfl, rfl, rfl⟩))

omit [DecidableEq L] in
/-- Control: a zigzag rule needs the cap and the cup at the two positions of a zigzag; the window
`[cap 0, cup 0 ℓ]` (a cap closing the loop its cup opened) is no extra window. -/
example (ℓ : L) (bs : List L) : ¬ ExtraRule bs [(.cap 0, false), (.cup 0 ℓ, false)] [] := by
  intro h; cases h

omit [DecidableEq L] in
/-- Non-vacuity: a loop with a projector on the right leg of its cup is one projector step from the loop with the
projector on the left leg. -/
example (ℓ : L) : WalkX ([(.cap 0, false), (.jw 1, false), (.cup 0 ℓ, false)] : TWord L)
    [(.cap 0, false), (.jw 0, false), (.cup 0 ℓ, false)] :=
  Relation.ReflTransGen.single (Or.inr (Or.inr ⟨[(.cap 0, false)], [], _, _, [], [], [],
    Or.inl (JwRule.cupSlide ℓ), rfl, rfl, rfl⟩))

omit [DecidableEq L] in
/-- Control: a projector is removed only into a vertex that absorbs it or into another projector; a lone projector
is no projector window to the empty word. -/
example (bs : List L) : ¬ JwRule bs [(.jw 0, false)] [] := by
  intro h; cases h

omit [DecidableEq L] in
/-- Control: a vertex absorbs a projector on its own bands, not one beside them: on the bands `[e, c]`, a projector on
the band `c` next to `V 0 x y` is no absorption window. -/
example (x y e c : L) : ¬ JwRule [e, c] [(.V 0 x y, false), (.jw 1, false)] [(.V 0 x y, false)] := by
  intro h; cases h

end Lightlike.TemperleyLieb
