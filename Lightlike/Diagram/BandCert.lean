import Mathlib
import Lightlike.Diagram.BandFarComm
import Lightlike.Diagram.BandBoxRewrite
import Lightlike.Diagram.BandCrossRotate
import Lightlike.Diagram.BandCrossQuarter
import Lightlike.Diagram.BandVertexTurn
import Lightlike.Diagram.BandJwAbsorb
import Lightlike.TemperleyLieb.BandReflect

/-!
# Certificates for chains of band-word rewrites

A chain of local rewrites between two band words with natural-number band labels is checked by computation: each
step names a rewrite (`CertKind`), the place where it acts and its direction; `applyStep` checks that the left side
occurs there and that the bands below satisfy the rewrite's conditions, and returns the rewritten word. A chain that
runs (`runCert w c = some w'`) gives equal operators, `BWord.eval a ν w = BWord.eval a ν w'` (`runCert_sound`), for
every `ν` satisfying one shared hypothesis (`CertHyp`): the triangle conditions with parity at a list of triads and
the projectors defined on a list of labels.

The rewrites, each the band-word lemma it applies:
* far commutation of two generators on disjoint bands (`BWord.eval_farComm`);
* a generator passing a band that crosses all of its bands, above or below (`BWord.eval_passUp`,
  `BWord.eval_passDown`);
* a projector slid round a cap or a cup (`BWord.eval_jwCapSlide`, `BWord.eval_jwCupSlide`, proved here), turned by
  a zigzag (`BWord.eval_boxJ1`, `BWord.eval_boxJ2`), absorbed by a leg of a vertex
  (`BWord.eval_jwAbsorbVLeg`, `BWord.eval_jwAbsorbWLeg`);
* the four bends of a vertex (`BWord.eval_boxV1`, `BWord.eval_boxV2`, `BWord.eval_boxW1`, `BWord.eval_boxW2`) and
  its two turns (`BWord.eval_turnVW`, `BWord.eval_turnWV`);
* a crossing turned by a quarter (`BWord.eval_crossQuarter`), cancelled against its inverse (`BWord.eval_crossCancel`)
  and rotated round a cap or a cup (`BWord.eval_crossCapRot`, `BWord.eval_crossCapRot'`, `BWord.eval_crossCupRot`).

Use beyond the present words: any identity between two drawings of a network reached by these moves is proved by
one `decide +kernel` on the chain, the side conditions coming once from the colouring.
-/

namespace Lightlike.TemperleyLieb

deriving instance DecidableEq for BGenB

variable {k : Type*} [Field k]

/-! ### A projector slides round a cap or a cup

The band-word form of `nestCap_mul_jwAt_slide` and `jwAt_mul_nestCup_slide`: a projector on one band of a cap (or of a
cup) is the projector on the other band. -/

section Slide

variable {L : Type*} [Inhabited L] (a : kˣ) (ν : L → ℕ) (l₁ l₂ : List L)

theorem BWord.bandsFrom_jwCapSlide (ℓ : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ ℓ :: ℓ :: l₂) [.cap i, .jw (i + 1)] = BWord.bandsFrom (l₁ ++ ℓ :: ℓ :: l₂) [.cap i, .jw i] := by
  subst hi; box_simp

theorem BWord.evalFrom_jwCapSlide (ℓ : L) {i : ℕ} (hi : l₁.length = i)
    (hd : ∀ j, j < ν ℓ → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ ℓ :: ℓ :: l₂) [.cap i, .jw (i + 1)] =
      BWord.evalFrom a ν (l₁ ++ ℓ :: ℓ :: l₂) [.cap i, .jw i] := by
  subst hi; box_simp
  have h := nestCap_mul_jwAt_slide (k := k) (a ^ 2) (bandStrands ν l₁) (ν ℓ) 0 (ν ℓ) (by omega) hd
  simpa using h

theorem BWord.bandsFrom_jwCupSlide (ℓ : L) {i : ℕ} (hi : l₁.length = i) :
    BWord.bandsFrom (l₁ ++ l₂) [.jw (i + 1), .cup i ℓ] = BWord.bandsFrom (l₁ ++ l₂) [.jw i, .cup i ℓ] := by
  subst hi; box_simp

theorem BWord.evalFrom_jwCupSlide (ℓ : L) {i : ℕ} (hi : l₁.length = i)
    (hd : ∀ j, j < ν ℓ → chebD (loopVal (a ^ 2)) j ≠ 0) :
    BWord.evalFrom a ν (l₁ ++ l₂) [.jw (i + 1), .cup i ℓ] = BWord.evalFrom a ν (l₁ ++ l₂) [.jw i, .cup i ℓ] := by
  subst hi; box_simp
  have h := jwAt_mul_nestCup_slide (k := k) (a ^ 2) (l := bandStrands ν l₁) (i := ν ℓ) (m := ν ℓ) le_rfl hd
  simpa using h

/-- **A projector slides round a cap** to the other band of the cap. -/
theorem BWord.eval_jwCapSlide (ℓ : L) {i : ℕ} (hi : l₁.length = i)
    (hd : ∀ j, j < ν ℓ → chebD (loopVal (a ^ 2)) j ≠ 0) (A : BWord L) {B : BWord L}
    (hB : BWord.bands B = some (l₁ ++ ℓ :: ℓ :: l₂)) :
    BWord.eval a ν (A ++ [.cap i, .jw (i + 1)] ++ B) = BWord.eval a ν (A ++ [.cap i, .jw i] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_jwCapSlide l₁ l₂ ℓ hi) (BWord.evalFrom_jwCapSlide a ν l₁ l₂ ℓ hi hd) A hB

/-- **A projector slides round a cup** to the other band of the cup. -/
theorem BWord.eval_jwCupSlide (ℓ : L) {i : ℕ} (hi : l₁.length = i)
    (hd : ∀ j, j < ν ℓ → chebD (loopVal (a ^ 2)) j ≠ 0) (A : BWord L) {B : BWord L}
    (hB : BWord.bands B = some (l₁ ++ l₂)) :
    BWord.eval a ν (A ++ [.jw (i + 1), .cup i ℓ] ++ B) = BWord.eval a ν (A ++ [.jw i, .cup i ℓ] ++ B) :=
  BWord.eval_rewrite a ν (BWord.bandsFrom_jwCupSlide l₁ l₂ ℓ hi) (BWord.evalFrom_jwCupSlide a ν l₁ l₂ ℓ hi hd) A hB

end Slide

/-- The shared hypothesis of a certificate: the triangle conditions with parity at the triads `T` and the
projectors defined on the labels `Ls`. -/
structure CertHyp (a : kˣ) (ν : ℕ → ℕ) (T : List (ℕ × ℕ × ℕ)) (Ls : List ℕ) : Prop where
  /-- the triangle conditions with parity at every triad of `T` -/
  tri : ∀ t ∈ T, BandTriangle (ν t.1) (ν t.2.1) (ν t.2.2)
  /-- the projector on every label of `Ls` is defined -/
  jw : ∀ ℓ ∈ Ls, JWOk (a ^ 2) (ν ℓ)

/-- A rewrite of a band word, with its parameters. -/
inductive CertKind
  /-- `g` on the first `m` bands (ending on `m'` bands) and `h` on the bands above, in either order -/
  | farComm (g h : BGenB ℕ) (m m' : ℕ)
  /-- `g` on the `nIn` bands above position `j` passing the band at `j` crossing upward -/
  | passUp (j : ℕ) (g : BGenB ℕ) (d : Bool) (nIn nOut : ℕ)
  /-- `g` on the `nIn` bands from position `j` passing the band above them crossing downward -/
  | passDown (j : ℕ) (g : BGenB ℕ) (d : Bool) (nIn nOut : ℕ)
  /-- a projector slid round the cap at `i` (`BWord.eval_jwCapSlide`) -/
  | capSlide (i ℓ : ℕ)
  /-- a projector slid round the cup at `i` (`BWord.eval_jwCupSlide`) -/
  | cupSlide (i ℓ : ℕ)
  /-- a projector turned by a zigzag on its right (`BWord.eval_boxJ1`) -/
  | boxJ1 (i ℓ : ℕ)
  /-- a projector turned by a zigzag on its left (`BWord.eval_boxJ2`) -/
  | boxJ2 (i ℓ : ℕ)
  /-- a projector on leg `t` of a vertex absorbed (`BWord.eval_jwAbsorbVLeg`) -/
  | absVLeg (i t x y : ℕ)
  /-- a projector on leg `t` of a dual vertex absorbed (`BWord.eval_jwAbsorbWLeg`) -/
  | absWLeg (i t x y e : ℕ)
  /-- a vertex with a cap on its first leg is a dual vertex (`BWord.eval_boxV1`) -/
  | boxV1 (i x y e : ℕ)
  /-- a vertex with a cap on its second leg is a dual vertex (`BWord.eval_boxV2`) -/
  | boxV2 (i x y e : ℕ)
  /-- a dual vertex on a cup at its first leg is a vertex (`BWord.eval_boxW1`) -/
  | boxW1 (i x y e : ℕ)
  /-- a dual vertex on a cup at its second leg is a vertex (`BWord.eval_boxW2`) -/
  | boxW2 (i x y e : ℕ)
  /-- a dual vertex bent by a cap and two cups is a vertex (`BWord.eval_turnVW`) -/
  | turnVW (i x y e : ℕ)
  /-- a vertex bent by a cup and two caps is a dual vertex (`BWord.eval_turnWV`) -/
  | turnWV (i x y e : ℕ)
  /-- a crossing turned by a quarter (`BWord.eval_crossQuarter`) -/
  | quarter (i b e : ℕ) (d : Bool)
  /-- a crossing cancelled against its inverse (`BWord.eval_crossCancel`) -/
  | cancel (i : ℕ) (d : Bool)
  /-- a crossing rotated round a cap on its right (`BWord.eval_crossCapRot`) -/
  | capRot (i b e : ℕ) (d : Bool)
  /-- a crossing rotated round a cap on its left (`BWord.eval_crossCapRot'`) -/
  | capRot' (i b e : ℕ) (d : Bool)
  /-- a crossing rotated round a cup (`BWord.eval_crossCupRot`) -/
  | cupRot (i b ℓ : ℕ) (d : Bool)

/-- The left side of a rewrite (the head acts last). -/
def CertKind.lhs : CertKind → BWord ℕ
  | .farComm g h _ m' => [h.shiftPos m', g]
  | .passUp j g d _ nOut => BWord.crossUp j nOut d ++ BWord.shiftPos (j + 1) [g]
  | .passDown j g d _ nOut => BWord.crossDown j nOut d ++ BWord.shiftPos j [g]
  | .capSlide i _ => [.cap i, .jw (i + 1)]
  | .cupSlide i ℓ => [.jw (i + 1), .cup i ℓ]
  | .boxJ1 i ℓ => [.cap i, .jw (i + 1), .cup (i + 1) ℓ]
  | .boxJ2 i ℓ => [.cap (i + 1), .jw (i + 1), .cup i ℓ]
  | .absVLeg i t x y => [.jw (i + t), .V i x y]
  | .absWLeg i t _ _ e => [.W i e, .jw (i + t)]
  | .boxV1 i x y _ => [.cap i, .V (i + 1) x y]
  | .boxV2 i x y _ => [.cap (i + 1), .V i x y]
  | .boxW1 i x _ e => [.W (i + 1) e, .cup i x]
  | .boxW2 i _ y e => [.W i e, .cup (i + 1) y]
  | .turnVW i x y e => [.cap i, .W (i + 1) x, .cup (i + 2) e, .cup (i + 1) y]
  | .turnWV i x y e => [.cap (i + 1), .cap (i + 2), .V (i + 1) y x, .cup i e]
  | .quarter i _ _ d => [.X i d]
  | .cancel i d => [.X i (!d), .X i d]
  | .capRot i _ _ d => [.cap (i + 1), .X i d]
  | .capRot' i _ _ d => [.cap i, .X (i + 1) d]
  | .cupRot i _ ℓ d => [.X i d, .cup (i + 1) ℓ]

/-- The right side of a rewrite. -/
def CertKind.rhs : CertKind → BWord ℕ
  | .farComm g h m _ => [g, h.shiftPos m]
  | .passUp j g d nIn _ => BWord.shiftPos j [g] ++ BWord.crossUp j nIn d
  | .passDown j g d nIn _ => BWord.shiftPos (j + 1) [g] ++ BWord.crossDown j nIn d
  | .capSlide i _ => [.cap i, .jw i]
  | .cupSlide i ℓ => [.jw i, .cup i ℓ]
  | .boxJ1 i _ => [.jw i]
  | .boxJ2 i _ => [.jw i]
  | .absVLeg i _ x y => [.V i x y]
  | .absWLeg i _ _ _ e => [.W i e]
  | .boxV1 i _ y _ => [.W i y]
  | .boxV2 i x _ _ => [.W i x]
  | .boxW1 i x _ e => [.V i x e]
  | .boxW2 i _ y e => [.V i e y]
  | .turnVW i _ y e => [.V i e y]
  | .turnWV i _ _ e => [.W i e]
  | .quarter i _ e d => [.cap (i + 2), .X (i + 1) (!d), .cup i e]
  | .cancel _ _ => []
  | .capRot i _ _ d => [.cap i, .X (i + 1) (!d)]
  | .capRot' i _ _ d => [.cap (i + 1), .X i (!d)]
  | .cupRot i _ ℓ d => [.X (i + 1) (!d), .cup i ℓ]

/-- The conditions of a generator on the bands it acts on (`BGenB.Adm`), checked through the triads `T`. -/
def admOK (T : List (ℕ × ℕ × ℕ)) (bs : List ℕ) : BGenB ℕ → Bool
  | .cap i => decide (i + 1 < bs.length ∧ bs[i]? = bs[i + 1]?)
  | .V i x y => match bs[i]? with
    | some c => decide ((x, y, c) ∈ T)
    | none => false
  | .W i e => match bs[i]?, bs[i + 1]? with
    | some x, some y => decide ((x, y, e) ∈ T)
    | _, _ => false
  | _ => true

/-- The conditions of a rewrite on the bands `bs` below it. -/
def CertKind.ok (T : List (ℕ × ℕ × ℕ)) (Ls : List ℕ) (bs : List ℕ) : CertKind → Bool
  | .farComm g h m m' => decide (m ≤ bs.length ∧ ((BWord.bandsFrom (bs.take m) [g]).map List.length = some m') ∧
      (BWord.bandsFrom (bs.drop m) [h]).isSome = true) && admOK T (bs.take m) g
  | .passUp j g _ nIn nOut => decide (j + 1 + nIn ≤ bs.length ∧
      (BWord.bandsFrom ((bs.drop (j + 1)).take nIn) [g]).map List.length = some nOut) &&
      admOK T ((bs.drop (j + 1)).take nIn) g
  | .passDown j g _ nIn nOut => decide (j + nIn + 1 ≤ bs.length ∧
      (BWord.bandsFrom ((bs.drop j).take nIn) [g]).map List.length = some nOut) &&
      admOK T ((bs.drop j).take nIn) g
  | .capSlide i ℓ => decide (bs[i]? = some ℓ ∧ bs[i + 1]? = some ℓ ∧ ℓ ∈ Ls)
  | .cupSlide i ℓ => decide (i ≤ bs.length ∧ ℓ ∈ Ls)
  | .boxJ1 i ℓ => decide (bs[i]? = some ℓ ∧ ℓ ∈ Ls)
  | .boxJ2 i ℓ => decide (bs[i]? = some ℓ ∧ ℓ ∈ Ls)
  | .absVLeg i t x y => decide (t < 2 ∧ i < bs.length ∧ x ∈ Ls ∧ y ∈ Ls)
  | .absWLeg i t x y _ => decide (t < 2 ∧ bs[i]? = some x ∧ bs[i + 1]? = some y ∧ x ∈ Ls ∧ y ∈ Ls)
  | .boxV1 i x y e => decide (bs[i]? = some x ∧ bs[i + 1]? = some e ∧ (x, y, e) ∈ T ∧ x ∈ Ls)
  | .boxV2 i x y e => decide (bs[i]? = some e ∧ bs[i + 1]? = some y ∧ (x, y, e) ∈ T ∧ y ∈ Ls)
  | .boxW1 i x y e => decide (bs[i]? = some y ∧ (x, y, e) ∈ T ∧ x ∈ Ls)
  | .boxW2 i x y e => decide (bs[i]? = some x ∧ (x, y, e) ∈ T ∧ y ∈ Ls)
  | .turnVW i x y e => decide (bs[i]? = some x ∧ (x, y, e) ∈ T ∧ x ∈ Ls ∧ y ∈ Ls ∧ e ∈ Ls)
  | .turnWV i x y e => decide (bs[i]? = some x ∧ bs[i + 1]? = some y ∧ (x, y, e) ∈ T ∧ x ∈ Ls ∧ y ∈ Ls ∧ e ∈ Ls)
  | .quarter i b e _ => decide (bs[i]? = some b ∧ bs[i + 1]? = some e)
  | .cancel i _ => decide (i + 1 < bs.length)
  | .capRot i b e _ => decide (bs[i]? = some b ∧ bs[i + 1]? = some e ∧ bs[i + 2]? = some b)
  | .capRot' i b e _ => decide (bs[i]? = some b ∧ bs[i + 1]? = some e ∧ bs[i + 2]? = some b)
  | .cupRot i b _ _ => decide (bs[i]? = some b)

/-! ### Splitting the bands at a position -/

lemma cert_split1 {bs : List ℕ} {i x : ℕ} (h : bs[i]? = some x) :
    bs = bs.take i ++ x :: bs.drop (i + 1) ∧ (bs.take i).length = i := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.1 h
  refine ⟨?_, by simp [hi.le]⟩
  conv_lhs => rw [← List.take_append_drop i bs]
  rw [List.drop_eq_getElem_cons hi, hx]

lemma cert_split2 {bs : List ℕ} {i x y : ℕ} (h : bs[i]? = some x) (h' : bs[i + 1]? = some y) :
    bs = bs.take i ++ x :: y :: bs.drop (i + 2) ∧ (bs.take i).length = i := by
  obtain ⟨e1, e2⟩ := cert_split1 h
  obtain ⟨hi, hy⟩ := List.getElem?_eq_some_iff.1 h'
  refine ⟨?_, e2⟩
  conv_lhs => rw [e1]
  rw [List.drop_eq_getElem_cons hi, hy]

lemma cert_split3 {bs : List ℕ} {i x y z : ℕ} (h : bs[i]? = some x) (h' : bs[i + 1]? = some y)
    (h'' : bs[i + 2]? = some z) :
    bs = bs.take i ++ x :: y :: z :: bs.drop (i + 3) ∧ (bs.take i).length = i := by
  obtain ⟨e1, e2⟩ := cert_split2 h h'
  obtain ⟨hi, hz⟩ := List.getElem?_eq_some_iff.1 h''
  refine ⟨?_, e2⟩
  conv_lhs => rw [e1]
  rw [List.drop_eq_getElem_cons hi, hz]

variable {a : kˣ} {ν : ℕ → ℕ} {T : List (ℕ × ℕ × ℕ)} {Ls : List ℕ}

lemma CertHyp.jw2 (h : CertHyp a ν T Ls) {x y : ℕ} (hx : x ∈ Ls) (hy : y ∈ Ls) :
    ∀ j, j < max (ν x) (ν y) → chebD (loopVal (a ^ 2)) j ≠ 0 := fun j hj => by
  rcases lt_max_iff.1 hj with hj | hj
  exacts [h.jw x hx j hj, h.jw y hy j hj]

lemma CertHyp.jw3 (h : CertHyp a ν T Ls) {x y e : ℕ} (hx : x ∈ Ls) (hy : y ∈ Ls) (he : e ∈ Ls) :
    ∀ j, j < max (ν x) (max (ν y) (ν e)) → chebD (loopVal (a ^ 2)) j ≠ 0 := fun j hj => by
  rcases lt_max_iff.1 hj with hj | hj
  · exact h.jw x hx j hj
  · exact h.jw2 hy he j hj

/-- The conditions checked by `admOK` give those of `BWord.AdmFrom` for a one-generator word. -/
lemma CertHyp.admFrom (h : CertHyp a ν T Ls) {bs : List ℕ} {g : BGenB ℕ} (hg : admOK T bs g = true) :
    BWord.AdmFrom ν bs [g] := by
  refine ⟨trivial, fun bs' hbs' => ?_⟩
  simp only [BWord.bandsFrom, Option.some.injEq] at hbs'
  subst hbs'
  cases g with
  | cap i =>
    simp only [admOK, decide_eq_true_eq] at hg
    obtain ⟨hi, he⟩ := hg
    simp only [BGenB.Adm, List.getD_eq_getElem?_getD, he]
  | V i x y =>
    cases hc : bs[i]? with
    | none => simp [admOK, hc] at hg
    | some c =>
      simp only [admOK, hc, decide_eq_true_eq] at hg
      obtain ⟨f, hf⟩ := bandTriangle_iff_exists.1 (h.tri _ hg)
      exact ⟨f, hf.1, hf.2.1, by simpa [List.getD_eq_getElem?_getD, hc] using hf.2.2⟩
  | W i e =>
    cases hx : bs[i]? with
    | none => simp [admOK, hx] at hg
    | some x =>
    cases hy : bs[i + 1]? with
    | none => simp [admOK, hx, hy] at hg
    | some y =>
    simp only [admOK, hx, hy, decide_eq_true_eq] at hg
    obtain ⟨f, hf⟩ := bandTriangle_iff_exists.1 (h.tri _ hg)
    exact ⟨f, by simpa [List.getD_eq_getElem?_getD, hx] using hf.1, by simpa [List.getD_eq_getElem?_getD, hy] using hf.2.1,
      by simpa [List.getD_eq_getElem?_getD, hx, hy] using hf.2.2⟩
  | cup i ℓ => trivial
  | jw i => trivial
  | X i d => trivial

/-- **Soundness of a rewrite**: above any word `B` ending on bands where its conditions hold, the two sides of a
rewrite give the same operator under any word `A`. -/
theorem CertKind.sound (h : CertHyp a ν T Ls) (κ : CertKind) (A : BWord ℕ) {B : BWord ℕ} {bs : List ℕ}
    (hB : BWord.bands B = some bs) (hok : κ.ok T Ls bs = true) :
    BWord.eval a ν (A ++ κ.lhs ++ B) = BWord.eval a ν (A ++ κ.rhs ++ B) := by
  cases κ with
  | farComm g h' m m' =>
    simp only [CertKind.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hm, hl, hr⟩, hadm⟩ := hok
    obtain ⟨l', hl', hlen⟩ := Option.map_eq_some_iff.1 hl
    obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hr
    have hB' : BWord.bands B = some (bs.take m ++ bs.drop m ++ []) := by simpa using hB
    have := BWord.eval_farComm (a := a) (ν := ν) [] (u := [g]) (v := [h']) hl' (h.admFrom hadm) hr' A hB'
    simpa [CertKind.lhs, CertKind.rhs, BWord.shiftPos, List.length_take, hlen, Nat.min_eq_left hm] using this
  | passUp j g d nIn nOut =>
    simp only [CertKind.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hlen, hl⟩, hadm⟩ := hok
    obtain ⟨mid', hmid', hn⟩ := Option.map_eq_some_iff.1 hl
    have hj : j < bs.length := by omega
    have hsplit : bs = bs.take j ++ bs[j] :: (bs.drop (j + 1)).take nIn ++ bs.drop (j + 1 + nIn) := by
      conv_lhs => rw [← List.take_append_drop j bs, List.drop_eq_getElem_cons hj,
        ← List.take_append_drop nIn (bs.drop (j + 1)), List.drop_drop]
      simp [Nat.add_comm]
    rw [hsplit] at hB
    have := BWord.eval_passUp a ν d (bs.take j) (bs.drop (j + 1 + nIn)) bs[j] (u := [g]) hmid' (h.admFrom hadm) A hB
    have hj' : (bs.take j).length = j := by simp [hj.le]
    rw [hj', hn] at this
    have hnIn : ((bs.drop (j + 1)).take nIn).length = nIn := by simp; omega
    rw [hnIn] at this
    simpa [CertKind.lhs, CertKind.rhs, List.append_assoc] using this
  | passDown j g d nIn nOut =>
    simp only [CertKind.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hlen, hl⟩, hadm⟩ := hok
    obtain ⟨mid', hmid', hn⟩ := Option.map_eq_some_iff.1 hl
    have hj : j + nIn < bs.length := by omega
    have hsplit : bs = bs.take j ++ (bs.drop j).take nIn ++ bs[j + nIn] :: bs.drop (j + nIn + 1) := by
      conv_lhs => rw [← List.take_append_drop j bs, ← List.take_append_drop nIn (bs.drop j), List.drop_drop,
        List.drop_eq_getElem_cons (by omega : j + nIn < bs.length)]
      simp [List.append_assoc]
    rw [hsplit] at hB
    have := BWord.eval_passDown a ν d (bs.take j) (bs.drop (j + nIn + 1)) bs[j + nIn] (u := [g]) hmid'
      (h.admFrom hadm) A hB
    have hj' : (bs.take j).length = j := by simp; omega
    have hnIn : ((bs.drop j).take nIn).length = nIn := by simp; omega
    rw [hj', hn, hnIn] at this
    simpa [CertKind.lhs, CertKind.rhs, List.append_assoc] using this
  | capSlide i ℓ =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    obtain ⟨e1, e2⟩ := cert_split2 hok.1 hok.2.1
    rw [e1] at hB
    exact BWord.eval_jwCapSlide a ν _ _ ℓ e2 (h.jw ℓ hok.2.2) A hB
  | cupSlide i ℓ =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    have e1 : bs = bs.take i ++ bs.drop i := (List.take_append_drop i bs).symm
    have e2 : (bs.take i).length = i := by simp [hok.1]
    rw [e1] at hB
    exact BWord.eval_jwCupSlide a ν _ _ ℓ e2 (h.jw ℓ hok.2) A hB
  | boxJ1 i ℓ =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    obtain ⟨e1, e2⟩ := cert_split1 hok.1
    rw [e1] at hB
    exact BWord.eval_boxJ1 a ν _ _ ℓ e2 (h.jw ℓ hok.2) A hB
  | boxJ2 i ℓ =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    obtain ⟨e1, e2⟩ := cert_split1 hok.1
    rw [e1] at hB
    exact BWord.eval_boxJ2 a ν _ _ ℓ e2 (h.jw ℓ hok.2) A hB
  | absVLeg i t x y =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    obtain ⟨ht, hi, hx, hy⟩ := hok
    obtain ⟨e1, e2⟩ := cert_split1 (List.getElem?_eq_getElem hi)
    rw [e1] at hB
    exact BWord.eval_jwAbsorbVLeg a ν _ _ x y _ e2 t ht (h.jw2 hx hy) A hB
  | absWLeg i t x y e =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    obtain ⟨ht, h1, h2, hx, hy⟩ := hok
    obtain ⟨e1, e2⟩ := cert_split2 h1 h2
    rw [e1] at hB
    exact BWord.eval_jwAbsorbWLeg a ν _ _ x y e e2 t ht (h.jw2 hx hy) A hB
  | boxV1 i x y e =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    obtain ⟨h1, h2, hT, hx⟩ := hok
    obtain ⟨e1, e2⟩ := cert_split2 h1 h2
    rw [e1] at hB
    obtain ⟨hp, hxy, hx', hy'⟩ := h.tri _ hT
    exact BWord.eval_boxV1 a ν _ _ x y e e2 hp hxy hx' hy' (h.jw x hx) A hB
  | boxV2 i x y e =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    obtain ⟨h1, h2, hT, hy⟩ := hok
    obtain ⟨e1, e2⟩ := cert_split2 h1 h2
    rw [e1] at hB
    obtain ⟨hp, hxy, hx', hy'⟩ := h.tri _ hT
    exact BWord.eval_boxV2 a ν _ _ x y e e2 hp hxy hx' hy' (h.jw y hy) A hB
  | boxW1 i x y e =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    obtain ⟨h1, hT, hx⟩ := hok
    obtain ⟨e1, e2⟩ := cert_split1 h1
    rw [e1] at hB
    obtain ⟨hp, hxy, hx', hy'⟩ := h.tri _ hT
    exact BWord.eval_boxW1 a ν _ _ x y e e2 hp hxy hx' hy' (h.jw x hx) A hB
  | boxW2 i x y e =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    obtain ⟨h1, hT, hy⟩ := hok
    obtain ⟨e1, e2⟩ := cert_split1 h1
    rw [e1] at hB
    obtain ⟨hp, hxy, hx', hy'⟩ := h.tri _ hT
    exact BWord.eval_boxW2 a ν _ _ x y e e2 hp hxy hx' hy' (h.jw y hy) A hB
  | turnVW i x y e =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    obtain ⟨h1, hT, hx, hy, he⟩ := hok
    obtain ⟨e1, e2⟩ := cert_split1 h1
    rw [e1] at hB
    obtain ⟨hp, hxy, hx', hy'⟩ := h.tri _ hT
    exact BWord.eval_turnVW a ν _ _ x y e e2 hp hx' hy' hxy (h.jw3 hx hy he) A hB
  | turnWV i x y e =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    obtain ⟨h1, h2, hT, hx, hy, he⟩ := hok
    obtain ⟨e1, e2⟩ := cert_split2 h1 h2
    rw [e1] at hB
    obtain ⟨hp, hxy, hx', hy'⟩ := h.tri _ hT
    exact BWord.eval_turnWV a ν _ _ x y e e2 hp hx' hy' hxy (h.jw3 hx hy he) A hB
  | quarter i b e d =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    obtain ⟨e1, e2⟩ := cert_split2 hok.1 hok.2
    rw [e1] at hB
    exact BWord.eval_crossQuarter a ν _ _ b e d e2 A hB
  | cancel i d =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    simpa [CertKind.lhs, CertKind.rhs] using BWord.eval_crossCancel a ν hok d A hB
  | capRot i b e d =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    obtain ⟨e1, e2⟩ := cert_split3 hok.1 hok.2.1 hok.2.2
    rw [e1] at hB
    exact BWord.eval_crossCapRot a ν _ _ b e b d e2 rfl A hB
  | capRot' i b e d =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    obtain ⟨e1, e2⟩ := cert_split3 hok.1 hok.2.1 hok.2.2
    rw [e1] at hB
    exact BWord.eval_crossCapRot' a ν _ _ b e b d e2 rfl A hB
  | cupRot i b ℓ d =>
    simp only [CertKind.ok, decide_eq_true_eq] at hok
    obtain ⟨e1, e2⟩ := cert_split1 hok
    rw [e1] at hB
    exact BWord.eval_crossCupRot a ν _ _ b ℓ d e2 A hB

/-- One step of a certificate: a rewrite, the number of generators above it, and its direction (`rev`: right side
to left side). -/
structure CertStep where
  /-- the number of generators above the rewrite -/
  pos : ℕ
  /-- the rewrite -/
  kind : CertKind
  /-- `true`: the right side is replaced by the left side -/
  rev : Bool

/-- The word after replacing `l` by `r` below the first `pos` generators, when `l` occurs there and the conditions
of `κ` hold on the bands below. -/
def applySide (T : List (ℕ × ℕ × ℕ)) (Ls : List ℕ) (w : BWord ℕ) (pos : ℕ) (l r : BWord ℕ) (κ : CertKind) :
    Option (BWord ℕ) :=
  match BWord.bands (w.drop (pos + l.length)) with
  | some bs =>
    if (w.drop pos).take l.length = l ∧ κ.ok T Ls bs = true then
      some (w.take pos ++ r ++ w.drop (pos + l.length))
    else none
  | none => none

/-- The word after one step, when the step's left side (its right side, for `rev`) occurs at its place and its
conditions hold. -/
def applyStep (T : List (ℕ × ℕ × ℕ)) (Ls : List ℕ) (w : BWord ℕ) (st : CertStep) : Option (BWord ℕ) :=
  if st.rev then applySide T Ls w st.pos st.kind.rhs st.kind.lhs st.kind
  else applySide T Ls w st.pos st.kind.lhs st.kind.rhs st.kind

/-- The word at the end of a chain of steps. -/
def runCert (T : List (ℕ × ℕ × ℕ)) (Ls : List ℕ) : BWord ℕ → List CertStep → Option (BWord ℕ)
  | w, [] => some w
  | w, st :: c => (applyStep T Ls w st).bind fun w' => runCert T Ls w' c

theorem applySide_spec {w w' : BWord ℕ} {pos : ℕ} {l r : BWord ℕ} {κ : CertKind}
    (hs : applySide T Ls w pos l r κ = some w') :
    ∃ bs, BWord.bands (w.drop (pos + l.length)) = some bs ∧ κ.ok T Ls bs = true ∧
      w = w.take pos ++ l ++ w.drop (pos + l.length) ∧ w' = w.take pos ++ r ++ w.drop (pos + l.length) := by
  unfold applySide at hs
  cases hB : BWord.bands (w.drop (pos + l.length)) with
  | none => simp [hB] at hs
  | some bs =>
    simp only [hB] at hs
    split_ifs at hs with hc
    · rw [Option.some.injEq] at hs
      refine ⟨bs, rfl, hc.2, ?_, hs.symm⟩
      have hd : (w.drop pos).drop l.length = w.drop (pos + l.length) := by simp [List.drop_drop]
      conv_lhs => rw [← List.take_append_drop pos w, ← List.take_append_drop l.length (w.drop pos), hc.1, hd]
      rw [List.append_assoc]

theorem applyStep_sound (h : CertHyp a ν T Ls) {w w' : BWord ℕ} {st : CertStep}
    (hs : applyStep T Ls w st = some w') : BWord.eval a ν w = BWord.eval a ν w' := by
  unfold applyStep at hs
  cases hr : st.rev
  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hs
    obtain ⟨bs, hB, hok, hw, hw'⟩ := applySide_spec hs
    rw [hw']
    conv_lhs => rw [hw]
    exact st.kind.sound h _ hB hok
  · simp only [hr, ↓reduceIte] at hs
    obtain ⟨bs, hB, hok, hw, hw'⟩ := applySide_spec hs
    rw [hw']
    conv_lhs => rw [hw]
    exact (st.kind.sound h _ hB hok).symm

/-- **Soundness of a certificate**: a chain that runs from `w` to `w'` gives equal operators. -/
theorem runCert_sound (h : CertHyp a ν T Ls) :
    ∀ {w w' : BWord ℕ} {c : List CertStep}, runCert T Ls w c = some w' → BWord.eval a ν w = BWord.eval a ν w'
  | w, w', [], hc => by simp only [runCert, Option.some.injEq] at hc; rw [hc]
  | w, w', st :: c, hc => by
    simp only [runCert, Option.bind_eq_some_iff] at hc
    obtain ⟨w₁, h₁, h₂⟩ := hc
    rw [applyStep_sound h h₁, runCert_sound h h₂]

/-- Non-vacuity: a crossing and its inverse above a cup cancel, and the certificate's step runs. -/
example : runCert [] [] [.X 0 false, .X 0 true, .cup 0 (3 : ℕ)] [⟨0, .cancel 0 true, false⟩] = some [.cup 0 3] := by
  decide

end Lightlike.TemperleyLieb
