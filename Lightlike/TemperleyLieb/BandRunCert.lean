import Mathlib
import Lightlike.TemperleyLieb.OuterCable
import Lightlike.TemperleyLieb.StrandValid

/-!
# Band words with the same wiring of bands

Two closed band words have the same closed value, for all widths, when their boxes correspond, each with the same
generator on the same bands, and their wirings at one strand per band agree: the same ports of the boxes share a
class, and the loops of bends carry the same labels. That check does not depend on the widths and is computable
(`bandRunCert`); `closedVal_eval_eq_of_bandRunCert` is its soundness, for all band words and widths, through the
cabling of the wiring run (`oRun_cable`, `CabM.closed_lookup`) and the drawing independence of
`closedVal_substW_eq`.
-/

namespace Lightlike.TemperleyLieb

variable {L : Type*} [Inhabited L]

/-! ### The boxes of a band word -/

/-- The number of input bands of a box generator (`0` for a bend). -/
def BGenB.nIns : BGenB L → ℕ
  | .jw _ => 1 | .V _ _ _ => 1 | .W _ _ => 2 | .X _ _ => 2 | _ => 0

/-- The number of output bands of a box generator (`0` for a bend). -/
def BGenB.nOuts : BGenB L → ℕ
  | .jw _ => 1 | .V _ _ _ => 2 | .W _ _ => 1 | .X _ _ => 2 | _ => 0

/-- The `j`-th generator of a band word, in the order of application. -/
def BWord.genAt (w : BWord L) (j : ℕ) : BGenB L := w.reverse.getD j (.cap 0)

/-- The bands below the `j`-th generator of a band word. -/
def BWord.bandsAt (w : BWord L) (j : ℕ) : List L := (BWord.bands (w.drop (w.length - j))).getD []

/-- The input bands of the `j`-th generator. -/
def BWord.insAt (w : BWord L) (j : ℕ) : List L := ((w.bandsAt j).drop (w.genAt j).pos).take (w.genAt j).nIns

/-- The output bands of the `j`-th generator. -/
def BWord.outsAt (w : BWord L) (j : ℕ) : List L :=
  ((w.bandsAt (j + 1)).drop (w.genAt j).pos).take (w.genAt j).nOuts

/-- The boxes of a band word at one strand per band: the box `j` is the `j`-th generator. -/
def BWord.spec1 (w : BWord L) : BoxSpec := ⟨fun b => (w.genAt b).nIns, fun b => (w.genAt b).nOuts, fun _ => []⟩

/-- The widths of the ports of the box `j`: its input bands, then its output bands. -/
def BWord.pws (ν : L → ℕ) (w : BWord L) (j : ℕ) : List ℕ := (w.insAt j ++ w.outsAt j).map ν

omit [Inhabited L] in
lemma BWord.genAt_cons_self (g : BGenB L) (w : BWord L) : BWord.genAt (g :: w) w.length = g := by
  simp [BWord.genAt, List.getD_eq_getElem?_getD]

omit [Inhabited L] in
lemma BWord.genAt_cons_lt (g : BGenB L) (w : BWord L) {j : ℕ} (hj : j < w.length) :
    BWord.genAt (g :: w) j = w.genAt j := by
  rw [BWord.genAt, BWord.genAt, List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using hj)]

lemma BWord.bandsAt_cons_le (g : BGenB L) (w : BWord L) {j : ℕ} (hj : j ≤ w.length) :
    BWord.bandsAt (g :: w) j = w.bandsAt j := by
  simp only [BWord.bandsAt, List.length_cons, show w.length + 1 - j = (w.length - j) + 1 by omega,
    List.drop_succ_cons]

lemma BWord.bandsAt_self (w : BWord L) : w.bandsAt w.length = (BWord.bands w).getD [] := by
  simp [BWord.bandsAt]

lemma BWord.insAt_cons_lt (g : BGenB L) (w : BWord L) {j : ℕ} (hj : j < w.length) :
    BWord.insAt (g :: w) j = w.insAt j := by
  simp only [BWord.insAt, BWord.genAt_cons_lt g w hj, BWord.bandsAt_cons_le g w hj.le]

lemma BWord.outsAt_cons_lt (g : BGenB L) (w : BWord L) {j : ℕ} (hj : j < w.length) :
    BWord.outsAt (g :: w) j = w.outsAt j := by
  simp only [BWord.outsAt, BWord.genAt_cons_lt g w hj, BWord.bandsAt_cons_le g w hj]

lemma BWord.insAt_cons_self (g : BGenB L) (w : BWord L) :
    BWord.insAt (g :: w) w.length = (((BWord.bands w).getD []).drop g.pos).take g.nIns := by
  simp only [BWord.insAt, BWord.genAt_cons_self, BWord.bandsAt_cons_le g w le_rfl, BWord.bandsAt_self]

lemma BWord.outsAt_cons_self (g : BGenB L) (w : BWord L) :
    BWord.outsAt (g :: w) w.length = (((BWord.bands (g :: w)).getD []).drop g.pos).take g.nOuts := by
  have : BWord.bandsAt (g :: w) (w.length + 1) = (BWord.bands (g :: w)).getD [] := BWord.bandsAt_self (g :: w)
  simp only [BWord.outsAt, BWord.genAt_cons_self, this]

lemma split_at_getD (bs : List L) {i : ℕ} (h : i < bs.length) :
    bs = bs.take i ++ [bs.getD i default] ++ bs.drop (i + 1) := by
  rw [List.append_assoc, List.singleton_append, List.getD_eq_getElem _ _ h, List.getElem_cons_drop,
    List.take_append_drop]

/-- **A box generator on its bands**: it replaces its input bands, from its position, by its output bands. -/
lemma BGenB.bands_box {g : BGenB L} (hg : g.isBend = false) {bs bs' : List L} (h : g.bands bs = some bs') :
    ∃ outL, bs' = bs.take g.pos ++ outL ++ bs.drop (g.pos + g.nIns) ∧ g.pos + g.nIns ≤ bs.length ∧
      outL.length = g.nOuts := by
  cases g with
  | cup => simp [BGenB.isBend] at hg
  | cap => simp [BGenB.isBend] at hg
  | jw i =>
    simp only [BGenB.bands] at h; split_ifs at h with hi; cases h
    exact ⟨[bs.getD i default], split_at_getD bs hi, hi, rfl⟩
  | V i x y =>
    simp only [BGenB.bands] at h; split_ifs at h with hi; cases h
    exact ⟨[x, y], rfl, hi, rfl⟩
  | W i e =>
    simp only [BGenB.bands] at h; split_ifs at h with hi; cases h
    exact ⟨[e], rfl, by simp only [BGenB.pos, BGenB.nIns]; omega, rfl⟩
  | X i d =>
    simp only [BGenB.bands] at h; split_ifs at h with hi; cases h
    exact ⟨[_, _], rfl, by simp only [BGenB.pos, BGenB.nIns]; omega, rfl⟩

lemma take_drop_mid {β : Type*} (A B C : List β) : ((A ++ B ++ C).drop A.length).take B.length = B := by simp

/-- **The cabling hypotheses from the boxes**: `CableOK` holds when each box generator `j` is the box `nm j` with
its numbers of bands, its port widths and its numbers of strands. -/
theorem BWord.cableOK_of (σ₁ σν : BoxSpec) (pws : ℕ → List ℕ) (ν : L → ℕ) (nm : ℕ → ℕ) : ∀ w : BWord L,
    (BWord.bands w).isSome → (∀ j < w.length, (w.genAt j).isBend = false →
      σ₁.nIn (nm j) = (w.genAt j).nIns ∧ σ₁.nOut (nm j) = (w.genAt j).nOuts ∧
        pws (nm j) = (w.insAt j ++ w.outsAt j).map ν ∧ σν.nIn (nm j) = ((w.insAt j).map ν).sum ∧
          σν.nOut (nm j) = ((w.outsAt j).map ν).sum) → BWord.CableOK σ₁ σν pws ν nm w
  | [], _, _ => trivial
  | g :: w, hb, h => by
    obtain ⟨bs', hbs'⟩ := Option.isSome_iff_exists.1 hb
    have hbs'' := hbs'
    rw [BWord.bands] at hbs''
    obtain ⟨bs, hbs, hg⟩ := Option.bind_eq_some_iff.1 hbs''
    refine ⟨BWord.cableOK_of σ₁ σν pws ν nm w (by rw [hbs]; rfl) fun j hj hgj => ?_, fun bs₀ hbs₀ hgb => ?_⟩
    · have := h j (by simp; omega) (by rwa [BWord.genAt_cons_lt g w hj])
      rwa [BWord.genAt_cons_lt g w hj, BWord.insAt_cons_lt g w hj, BWord.outsAt_cons_lt g w hj] at this
    · rw [hbs, Option.some.injEq] at hbs₀; subst hbs₀
      obtain ⟨hi, ho, hp, hni, hno⟩ := h w.length (by simp) (by rw [BWord.genAt_cons_self]; exact hgb)
      rw [BWord.genAt_cons_self] at hi ho
      simp only [BWord.insAt_cons_self, BWord.outsAt_cons_self, hbs, hbs', Option.getD_some] at hp hni hno
      obtain ⟨outL, rfl, hle, hlen⟩ := BGenB.bands_box hgb hg
      have hA : (bs.take g.pos).length = g.pos := by simp; omega
      have hmid := take_drop_mid (bs.take g.pos) outL (bs.drop (g.pos + g.nIns))
      rw [hA, hlen] at hmid
      rw [hmid] at hp hno
      refine ⟨outL, by rw [hi]; exact hg, by rw [hi]; exact hle, by rw [ho, hlen], ?_, ?_, ?_⟩
      · rw [hp, hi, List.map_append]
      · rw [hni, hi]
      · rw [hno]

/-- The boxes of the translation of a band word are the names of its box generators. -/
lemma boxesW_toBox_iff (ν : L → ℕ) (nm : ℕ → ℕ) : ∀ (w : BWord L) {b : ℕ},
    b ∈ boxesW (BWord.toBox ν nm w) ↔ ∃ j < w.length, (w.genAt j).isBend = false ∧ nm j = b
  | [], b => by simp [BWord.toBox, boxesW]
  | g :: w, b => by
    have ih := boxesW_toBox_iff ν nm w (b := b)
    rw [BWord.toBox]
    constructor
    · intro h
      split_ifs at h with hg
      · rw [boxesW_bends] at h
        obtain ⟨j, hj, h1, h2⟩ := ih.1 h
        exact ⟨j, by simp; omega, by rwa [BWord.genAt_cons_lt g w hj], h2⟩
      · simp only [List.singleton_append, boxesW, List.mem_cons] at h
        rcases h with rfl | h
        · exact ⟨w.length, by simp, by rw [BWord.genAt_cons_self]; simpa using hg, rfl⟩
        · obtain ⟨j, hj, h1, h2⟩ := ih.1 h
          exact ⟨j, by simp; omega, by rwa [BWord.genAt_cons_lt g w hj], h2⟩
    · rintro ⟨j, hj, h1, rfl⟩
      rcases (show j < w.length ∨ j = w.length by simp at hj; omega) with hj' | rfl
      · have : nm j ∈ boxesW (BWord.toBox ν nm w) :=
          ih.2 ⟨j, hj', by rwa [BWord.genAt_cons_lt g w hj'] at h1, rfl⟩
        split_ifs <;> simp [boxesW_bends, boxesW, this]
      · rw [BWord.genAt_cons_self] at h1
        simp [h1, boxesW]

/-- The boxes of the translation are distinct when the names are. -/
lemma boxesW_toBox_nodup (ν : L → ℕ) (nm : ℕ → ℕ) : ∀ w : BWord L,
    (∀ i j, i < w.length → j < w.length → nm i = nm j → i = j) → (boxesW (BWord.toBox ν nm w)).Nodup
  | [], _ => by simp [BWord.toBox, boxesW]
  | g :: w, hnm => by
    have ih := boxesW_toBox_nodup ν nm w fun i j hi hj h => hnm i j (by simp; omega) (by simp; omega) h
    rw [BWord.toBox]
    split_ifs
    · rwa [boxesW_bends]
    · simp only [List.singleton_append, boxesW, List.nodup_cons]
      refine ⟨fun h => ?_, ih⟩
      obtain ⟨j, hj, he⟩ := boxesW_toBox ν nm w h
      have := hnm _ _ (by simp; omega) (by simp) he
      omega

/-- A box spec is valid when each box word is valid from its inputs to its outputs. -/
lemma BoxSpec.valid_of (σ : BoxSpec) (h : ∀ b, validW (σ.nIn b) (σ.word b) = some (σ.nOut b)) : σ.Valid := by
  intro b
  rw [boxW, gRunFrom_append, gRunFrom_marksW _ _ 0 _ (by simp [windowState]), Option.bind_some, gRunFrom_append]
  have key : ∀ (st : GState) (j : ℕ), st.len = σ.nIn b → ∃ ls, ((gRunFrom j (σ.word b) st).bind
      (gRunFrom (j + (σ.word b).length) (marksW 0 (σ.nOut b)))) = some ls ∧ ls.len = σ.nOut b := by
    intro st j hl
    obtain ⟨st', hst, hl'⟩ := gRunFrom_isSome_of_validW j (σ.word b) st (σ.nOut b) (by rw [hl]; exact h b)
    rw [hst, Option.bind_some, gRunFrom_marksW _ _ 0 _ (by omega)]
    exact ⟨_, rfl, hl'⟩
  exact key _ _ (by simp [windowState])

/-- A word with boxes whose wiring run ends on `n` open strands fits, on `n` strands. -/
lemma fitsW_of_oRun (σ : BoxSpec) : ∀ (w : List BGen) {o : ORun}, oRun σ w = some o → fitsW σ w = some o.ends.length
  | [], o, h => by simp only [oRun, Option.some.injEq] at h; subst h; rfl
  | g :: w, o, h => by
    obtain ⟨o0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    rw [fitsW, fitsW_of_oRun σ w h0, Option.bind_some]
    cases g with
    | cup i =>
      simp only [oStep] at hs; split_ifs at hs with hi; cases hs
      simp only [hi, ite_true, Option.some.injEq, List.length_append, List.length_take, List.length_drop]
      simp; omega
    | cap p =>
      simp only [oStep] at hs; split_ifs at hs with hi; cases hs
      simp [hi, ORun.cap, ORun.merge]; omega
    | box b s =>
      simp only [oStep] at hs; split_ifs at hs with hi; cases hs
      simp [hi, ORun.box]; omega

/-! ### Loops of bends with their labels -/

/-- The labels of the loops of bends of a band word: the band closed by each cap of the band level that closes a
loop. -/
def bLoopLabels (σ₁ : BoxSpec) (nm : ℕ → ℕ) : BWord L → List L
  | [] => []
  | g :: w => bLoopLabels σ₁ nm w ++ match g, oRun σ₁ (BWord.toBox (fun _ => 1) nm w), BWord.bands w with
    | .cap i, some o, some bs => if o.ends.getD i (.inr 0) = o.ends.getD (i + 1) (.inr 0) ∧
        (o.ends.getD i (.inr 0)).isRight then [bs.getD i default] else []
    | _, _, _ => []

/-- The loops weighted by width are the widths of the loop labels. -/
lemma bLoops_eq (σ₁ : BoxSpec) (ν : L → ℕ) (nm : ℕ → ℕ) : ∀ w : BWord L,
    bLoops σ₁ ν nm w = ((bLoopLabels σ₁ nm w).map ν).sum
  | [] => rfl
  | g :: w => by
    simp only [bLoops, bLoopLabels, List.map_append, List.sum_append, bLoops_eq σ₁ ν nm w, Nat.add_left_cancel_iff]
    rcases g with _ | i | _ | _ | _ | _ <;> try rfl
    rcases oRun σ₁ (BWord.toBox (fun _ => 1) nm w) with _ | o <;> rcases BWord.bands w with _ | bs <;> try rfl
    dsimp only
    split_ifs <;> simp


/-! ### The boxes: bands, admissibility, contents -/

lemma bands_isSome_of_cons {g : BGenB L} {w : BWord L} (h : (BWord.bands (g :: w)).isSome) :
    (BWord.bands w).isSome := by
  rw [BWord.bands] at h
  cases hb : BWord.bands w <;> simp_all

/-- The `j`-th generator takes the bands below it to the bands above it. -/
lemma BWord.bands_genAt : ∀ (w : BWord L) {j : ℕ}, (BWord.bands w).isSome → j < w.length →
    (w.genAt j).bands (w.bandsAt j) = some (w.bandsAt (j + 1))
  | [], _, _, hj => absurd hj (by simp)
  | g :: w, j, hb, hj => by
    rcases (show j < w.length ∨ j = w.length by simp at hj; omega) with hj' | rfl
    · rw [BWord.genAt_cons_lt g w hj', BWord.bandsAt_cons_le g w hj'.le, BWord.bandsAt_cons_le g w hj']
      exact BWord.bands_genAt w (bands_isSome_of_cons hb) hj'
    · obtain ⟨bs', hbs'⟩ := Option.isSome_iff_exists.1 hb
      have h2 := hbs'
      rw [BWord.bands] at h2
      obtain ⟨bs, hbs, hg⟩ := Option.bind_eq_some_iff.1 h2
      have : BWord.bandsAt (g :: w) (w.length + 1) = (BWord.bands (g :: w)).getD [] := BWord.bandsAt_self (g :: w)
      rw [BWord.genAt_cons_self, BWord.bandsAt_cons_le g w le_rfl, BWord.bandsAt_self, this, hbs, hbs',
        Option.getD_some, Option.getD_some, hg]

/-- The `j`-th generator has admissible widths on the bands below it. -/
lemma BWord.widthAdm_genAt (ν : L → ℕ) : ∀ (w : BWord L) {j : ℕ}, BWord.WidthAdm ν w → (BWord.bands w).isSome →
    j < w.length → (w.genAt j).WidthAdm ν (w.bandsAt j)
  | [], _, _, _, hj => absurd hj (by simp)
  | g :: w, j, ⟨hA, hg⟩, hb, hj => by
    rcases (show j < w.length ∨ j = w.length by simp at hj; omega) with hj' | rfl
    · rw [BWord.genAt_cons_lt g w hj', BWord.bandsAt_cons_le g w hj'.le]
      exact BWord.widthAdm_genAt ν w hA (bands_isSome_of_cons hb) hj'
    · obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 (bands_isSome_of_cons hb)
      rw [BWord.genAt_cons_self, BWord.bandsAt_cons_le g w le_rfl, BWord.bandsAt_self, hbs, Option.getD_some]
      exact hg bs hbs

variable {k : Type*} [Field k]

/-- What the box named `nm j` holds is the expansion of the `j`-th generator on its bands. -/
lemma BWord.boxContent_genAt (a : kˣ) (ν : L → ℕ) (nm : ℕ → ℕ) : ∀ (w : BWord L) {j : ℕ},
    (∀ i j, i < w.length → j < w.length → nm i = nm j → i = j) → j < w.length → (w.genAt j).isBend = false →
      BWord.boxContent a ν nm w (nm j) = (w.genAt j).boxExp a ν (w.bandsAt j)
  | [], _, _, hj, _ => absurd hj (by simp)
  | g :: w, j, hnm, hj, hb => by
    rw [BWord.boxContent]
    rcases (show j < w.length ∨ j = w.length by simp at hj; omega) with hj' | rfl
    · have hne : ¬ ((!g.isBend && decide (nm w.length = nm j)) = true) := fun h => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have := hnm _ _ (by simp) (by simp; omega) h.2
        omega
      simp only [hne]
      rw [BWord.genAt_cons_lt g w hj', BWord.bandsAt_cons_le g w hj'.le]
      rw [BWord.genAt_cons_lt g w hj'] at hb
      exact BWord.boxContent_genAt a ν nm w (fun i j hi hj h => hnm i j (by simp; omega) (by simp; omega) h) hj' hb
    · rw [BWord.genAt_cons_self] at hb ⊢
      simp [hb, BWord.bandsAt_cons_le g w le_rfl, BWord.bandsAt_self]

lemma drop_take_one {bs : List L} {i : ℕ} (h : i < bs.length) : (bs.drop i).take 1 = [bs.getD i default] := by
  rw [List.getD_eq_getElem _ _ h, List.drop_eq_getElem_cons h]; rfl

lemma drop_take_two {bs : List L} {i : ℕ} (h : i + 1 < bs.length) :
    (bs.drop i).take 2 = [bs.getD i default, bs.getD (i + 1) default] := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h, List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons h]; rfl

lemma drop_take_mid {β : Type*} (A B C : List β) {i : ℕ} (h : A.length = i) :
    ((A ++ B ++ C).drop i).take B.length = B := by subst h; exact take_drop_mid A B C

/-- **The expansion of a box is valid**: on admissible widths, every strand word of the expansion of a box
generator runs from the strands of its input bands to the strands of its output bands. -/
lemma BGenB.boxExp_valid (a : kˣ) (ν : L → ℕ) {g : BGenB L} (hg : g.isBend = false) {bs bs' : List L}
    (hA : g.WidthAdm ν bs) (hb : g.bands bs = some bs') :
    SPoly.Valid ((((bs.drop g.pos).take g.nIns).map ν).sum) ((((bs'.drop g.pos).take g.nOuts).map ν).sum)
      (g.boxExp a ν bs) := by
  cases g with
  | cup => simp [BGenB.isBend] at hg
  | cap => simp [BGenB.isBend] at hg
  | jw i =>
    simp only [BGenB.bands] at hb; split_ifs at hb with hi; cases hb
    show SPoly.Valid ((((bs.drop i).take 1).map ν).sum) ((((bs.drop i).take 1).map ν).sum) _
    rw [drop_take_one hi]
    simpa [BGenB.boxExp] using jwExp_valid (k := k) (a ^ 2) 0 (ν (bs.getD i default)) _ le_rfl
  | V i x y =>
    simp only [BGenB.bands] at hb; split_ifs at hb with hi; cases hb
    obtain ⟨f, hfx, hfy, hf⟩ := hA
    show SPoly.Valid ((((bs.drop i).take 1).map ν).sum)
      (((((bs.take i ++ [x, y] ++ bs.drop (i + 1)).drop i).take [x, y].length).map ν).sum)
      (VopExp (a ^ 2) (ν x) (ν y) ((ν x + ν y - ν (bs.getD i default)) / 2))
    rw [drop_take_one hi, drop_take_mid _ _ _ (by simp; omega),
      show (ν x + ν y - ν (bs.getD i default)) / 2 = f by omega]
    have hv := VopExp_valid (k := k) (a ^ 2) hfx hfy
    rw [show ν x + ν y - 2 * f = ν (bs.getD i default) by omega] at hv
    simpa using hv
  | W i e =>
    simp only [BGenB.bands] at hb; split_ifs at hb with hi; cases hb
    obtain ⟨f, hfx, hfy, hf⟩ := hA
    show SPoly.Valid ((((bs.drop i).take 2).map ν).sum)
      (((((bs.take i ++ [e] ++ bs.drop (i + 2)).drop i).take [e].length).map ν).sum)
      (WopExp (a ^ 2) (ν (bs.getD i default)) (ν (bs.getD (i + 1) default))
        ((ν (bs.getD i default) + ν (bs.getD (i + 1) default) - ν e) / 2))
    rw [drop_take_two hi, drop_take_mid _ _ _ (by simp; omega),
      show (ν (bs.getD i default) + ν (bs.getD (i + 1) default) - ν e) / 2 = f by omega]
    have hv := WopExp_valid (k := k) (a ^ 2) hfx hfy
    rw [show ν (bs.getD i default) + ν (bs.getD (i + 1) default) - 2 * f = ν e by omega] at hv
    simpa using hv
  | X i d =>
    simp only [BGenB.bands] at hb; split_ifs at hb with hi; cases hb
    have e1 : bs.getD (i + 1) (bs.getD i default) = bs.getD (i + 1) default := by
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi]
    show SPoly.Valid ((((bs.drop i).take 2).map ν).sum)
      (((((bs.take i ++ [bs.getD (i + 1) (bs.getD i default), bs.getD i default] ++ bs.drop (i + 2)).drop i).take
        [bs.getD (i + 1) (bs.getD i default), bs.getD i default].length).map ν).sum) _
    rw [drop_take_two hi, drop_take_mid _ _ _ (by simp; omega), e1]
    have hv := bundleXExp_valid (if d then (a : k) else ((a : k)⁻¹)) (ν (bs.getD i default))
      (ν (bs.getD (i + 1) default))
    simpa [add_comm, BGenB.boxExp] using hv

section Cert

variable [DecidableEq L]

/-- Two box generators are the same box, up to their positions. -/
def BGenB.sameBox : BGenB L → BGenB L → Bool
  | .jw _, .jw _ => true
  | .V _ x y, .V _ x' y' => x == x' && y == y'
  | .W _ e, .W _ e' => e == e'
  | .X _ d, .X _ d' => d == d'
  | _, _ => false

omit [Inhabited L] in
lemma BGenB.sameBox_spec {g h : BGenB L} (hs : g.sameBox h = true) :
    g.isBend = false ∧ g.nIns = h.nIns ∧ g.nOuts = h.nOuts := by
  cases g <;> cases h <;> simp_all [BGenB.sameBox, BGenB.isBend, BGenB.nIns, BGenB.nOuts]

omit [DecidableEq L] in
lemma getD_of_drop_take {bs bs' : List L} {i i' n : ℕ} (h : (bs.drop i).take n = (bs'.drop i').take n) {t : ℕ}
    (ht : t < n) : bs.getD (i + t) default = bs'.getD (i' + t) default := by
  have := congrArg (fun l => l.getD t default) h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_take, ht, List.getElem?_drop] using this

/-- The same box on the same input bands has the same expansion. -/
lemma BGenB.boxExp_congr (a : kˣ) (ν : L → ℕ) {g h : BGenB L} (hs : g.sameBox h = true) {bs bs' : List L}
    (hb : (bs.drop g.pos).take g.nIns = (bs'.drop h.pos).take h.nIns) :
    (g.boxExp a ν bs : SPoly k) = h.boxExp a ν bs' := by
  obtain ⟨-, hn, -⟩ := BGenB.sameBox_spec hs
  rw [← hn] at hb
  cases g <;> cases h <;> simp only [BGenB.sameBox, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hs <;>
    dsimp only [BGenB.pos, BGenB.nIns] at hb
  · have e0 := getD_of_drop_take hb (t := 0) (by norm_num)
    simp only [add_zero, List.getD_eq_getElem?_getD] at e0
    simp [BGenB.boxExp, e0]
  · obtain ⟨rfl, rfl⟩ := hs
    have e0 := getD_of_drop_take hb (t := 0) (by norm_num)
    simp only [add_zero, List.getD_eq_getElem?_getD] at e0
    simp [BGenB.boxExp, e0]
  · subst hs
    have e0 := getD_of_drop_take hb (t := 0) (by norm_num)
    have e1 := getD_of_drop_take hb (t := 1) (by norm_num)
    simp only [add_zero, List.getD_eq_getElem?_getD] at e0
    simp only [List.getD_eq_getElem?_getD] at e1
    simp [BGenB.boxExp, e0, e1]
  · subst hs
    have e0 := getD_of_drop_take hb (t := 0) (by norm_num)
    have e1 := getD_of_drop_take hb (t := 1) (by norm_num)
    simp only [add_zero, List.getD_eq_getElem?_getD] at e0
    simp only [List.getD_eq_getElem?_getD] at e1
    simp [BGenB.boxExp, e0, e1]

/-- The band ports of the boxes of a band word: `(j, p)` for the box `j` and each of its input and output bands. -/
def BWord.ports (w : BWord L) : List (ℕ × ℕ) :=
  (List.range w.length).flatMap fun j => (List.range ((w.genAt j).nIns + (w.genAt j).nOuts)).map fun p => (j, p)

omit [Inhabited L] [DecidableEq L] in
lemma BWord.mem_ports {w : BWord L} {j p : ℕ} :
    (j, p) ∈ w.ports ↔ j < w.length ∧ p < (w.genAt j).nIns + (w.genAt j).nOuts := by
  simp [BWord.ports]

/-- **The band-run certificate** of two band words `w`, `w'`, the box `j'` of `w'` named `nm' j'` (the box `j` of `w`
is named `j`): both words close; the names of `w'` are distinct; the boxes of `w'` are boxes of `w` with the same
generator on the same input and output bands, and every box of `w` is one; the loops of bends carry the same labels;
and at one strand per band both wiring runs close with the same classes of the ports of the boxes. -/
def bandRunCert (w w' : BWord L) (nm' : ℕ → ℕ) : Bool :=
  BWord.bands w == some [] && BWord.bands w' == some [] &&
  ((List.range w'.length).all fun i => (List.range w'.length).all fun j => !(nm' i == nm' j) || i == j) &&
  ((List.range w'.length).all fun j => (w'.genAt j).isBend ||
    (decide (nm' j < w.length) && (w.genAt (nm' j)).sameBox (w'.genAt j) && w.insAt (nm' j) == w'.insAt j &&
      w.outsAt (nm' j) == w'.outsAt j)) &&
  ((List.range w.length).all fun j => (w.genAt j).isBend ||
    (List.range w'.length).any fun j' => !(w'.genAt j').isBend && nm' j' == j) &&
  (bLoopLabels w.spec1 id w).isPerm (bLoopLabels w.spec1 nm' w') &&
  match oRun w.spec1 (BWord.toBox (fun _ => 1) id w), oRun w.spec1 (BWord.toBox (fun _ => 1) nm' w') with
  | some o, some o' => o.ends.isEmpty && o'.ends.isEmpty &&
      w.ports.all (fun P => (o.marks.lookup P).isSome && (o'.marks.lookup P).isSome) &&
      w.ports.all fun P => w.ports.all fun Q =>
        (o.marks.lookup P == o.marks.lookup Q) == (o'.marks.lookup P == o'.marks.lookup Q)
  | _, _ => false

end Cert

lemma CabM.ends_nil {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {isOut : ℕ × ℕ → Bool} {ws : List ℕ} {E₁ E : List OKey}
    {M₁ M : List ((ℕ × ℕ) × OKey)} {m J : ℕ} (h : CabM pws nm isOut ws E₁ E M₁ M m J) (hw : ws = []) : E = [] := by
  obtain ⟨Fr, ds, pm, -, h2, h3, -⟩ := h
  obtain rfl : ds = [] := List.map_eq_nil_iff.1 (h2.trans hw)
  simpa using h3

lemma mem_of_lookup_isSome {β : Type*} {d : ℕ × ℕ} : ∀ {l : List ((ℕ × ℕ) × β)}, (l.lookup d).isSome →
    d ∈ l.map (·.1)
  | [], h => by simp at h
  | (d', x) :: l, h => by
    by_cases e : d = d'
    · subst e; simp
    · simp only [List.lookup, beq_false_of_ne e] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_isSome h)

/-- A sum of widths splits a position below it into a port `k` and a strand `s` of that port. -/
lemma exists_prefix_sum : ∀ (ws : List ℕ) {p : ℕ}, p < ws.sum →
    ∃ k < ws.length, ∃ s < ws.getD k 0, p = (ws.take k).sum + s
  | [], p, h => by simp at h
  | x :: ws, p, h => by
    by_cases hp : p < x
    · exact ⟨0, by simp, p, by simpa using hp, by simp⟩
    · obtain ⟨k, hk, s, hs, he⟩ := exists_prefix_sum ws (p := p - x) (by simp at h; omega)
      exact ⟨k + 1, by simp; omega, s, by simpa using hs, by simp; omega⟩

/-- **Strand classes from band classes**: in two closed cabled runs with the same port widths and port kinds, two
strands of marked ports share a class in one run exactly when they do in the other, if the ports do. -/
lemma CabM.lookup_iff_of_band {pws : ℕ → List ℕ} {nm nm' : ℕ → ℕ} {isOut : ℕ × ℕ → Bool}
    {M₁ M M₁' M' : List ((ℕ × ℕ) × OKey)} {m J m' J' : ℕ} (h : CabM pws nm isOut [] [] [] M₁ M m J)
    (h' : CabM pws nm' isOut [] [] [] M₁' M' m' J') {P P' : ℕ × ℕ} (hP : P ∈ M₁.map (·.1))
    (hP' : P' ∈ M₁.map (·.1)) (hQ : P ∈ M₁'.map (·.1)) (hQ' : P' ∈ M₁'.map (·.1))
    (hband : M₁.lookup P = M₁.lookup P' ↔ M₁'.lookup P = M₁'.lookup P') {s s' : ℕ}
    (hs : s < (pws P.1).getD P.2 0) (hs' : s' < (pws P'.1).getD P'.2 0) :
    M.lookup (P.1, ((pws P.1).take P.2).sum + s) = M.lookup (P'.1, ((pws P'.1).take P'.2).sum + s') ↔
      M'.lookup (P.1, ((pws P.1).take P.2).sum + s) = M'.lookup (P'.1, ((pws P'.1).take P'.2).sum + s') := by
  by_cases hne : P = P'
  · subst hne
    rw [h.closed_lookup_same hP hs hs', h'.closed_lookup_same hQ hs hs']
  · rw [h.closed_lookup hP hP' hne hs hs', h'.closed_lookup hQ hQ' hne hs hs', hband]


/-! ### Soundness -/

/-- **Soundness of the band-run certificate**: two band words that pass `bandRunCert` have the same closed value, for
every field, every `a`, and all widths `ν` admissible on both words. The certificate is checked at one strand per band,
so it does not depend on `ν`. -/
theorem closedVal_eval_eq_of_bandRunCert [DecidableEq L] (a : kˣ) (ν : L → ℕ) {w w' : BWord L} {nm' : ℕ → ℕ}
    (hc : bandRunCert w w' nm' = true) (hA : BWord.WidthAdm ν w) (hA' : BWord.WidthAdm ν w') :
    closedVal (BWord.eval a ν w : Module.End k (ModelSpace k)) = closedVal (BWord.eval a ν w') := by
  simp only [bandRunCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hb, hb'⟩, hinj⟩, hinto⟩, hhit⟩, hperm⟩, hrun⟩ := hc
  split at hrun
  case h_2 => exact absurd hrun (by simp)
  rename_i o₁ o₁' ho₁ ho₁'
  simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hrun
  obtain ⟨⟨⟨he₁, he₁'⟩, hall⟩, hpart₀⟩ := hrun
  have hpart : ∀ x ∈ w.ports, ∀ y ∈ w.ports,
      (o₁.marks.lookup x = o₁.marks.lookup y ↔ o₁'.marks.lookup x = o₁'.marks.lookup y) := fun x hx y hy => by
    have := hpart₀ x hx y hy
    rw [beq_iff_eq, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq] at this
    exact this
  have hnm₁ : ∀ i j, i < w.length → j < w.length → (id i : ℕ) = id j → i = j := fun _ _ _ _ h => h
  have hnm₂ : ∀ i j, i < w'.length → j < w'.length → nm' i = nm' j → i = j := fun i j hi hj he => by
    have := hinj i (List.mem_range.2 hi) j (List.mem_range.2 hj)
    simpa [he] using this
  have hinto' : ∀ j < w'.length, (w'.genAt j).isBend = false → nm' j < w.length ∧
      (w.genAt (nm' j)).sameBox (w'.genAt j) = true ∧ w.insAt (nm' j) = w'.insAt j ∧
        w.outsAt (nm' j) = w'.outsAt j := fun j hj hg => by
    have := hinto j (List.mem_range.2 hj)
    simpa [hg, and_assoc] using this
  have hhit' : ∀ j < w.length, (w.genAt j).isBend = false →
      ∃ j' < w'.length, (w'.genAt j').isBend = false ∧ nm' j' = j := fun j hj hg => by
    have := hhit j (List.mem_range.2 hj)
    simpa [hg] using this
  have hbW : (BWord.bands w).isSome := by rw [hb]; rfl
  have hbW' : (BWord.bands w').isSome := by rw [hb']; rfl
  have hbox : ∀ b, b ∈ boxesW (BWord.toBox ν id w) ↔ b ∈ boxesW (BWord.toBox ν nm' w') := fun b => by
    rw [boxesW_toBox_iff, boxesW_toBox_iff]
    constructor
    · rintro ⟨j, hj, hg, rfl⟩
      exact hhit' j hj hg
    · rintro ⟨j', hj', hg', rfl⟩
      obtain ⟨hlt, hs, -, -⟩ := hinto' j' hj' hg'
      exact ⟨nm' j', hlt, (BGenB.sameBox_spec hs).1, rfl⟩
  have nd₁ := boxesW_toBox_nodup ν id w hnm₁
  have nd₂ := boxesW_toBox_nodup ν nm' w' hnm₂
  rw [BWord.eval_eq_boxOp a ν id w hnm₁ hbW, BWord.eval_eq_boxOp a ν nm' w' hnm₂ hbW']
  have hcont : ∀ b ∈ boxesW (BWord.toBox ν nm' w'),
      SPoly.eval (a ^ 2) (BWord.boxContent a ν nm' w' b : SPoly k) =
        SPoly.eval (a ^ 2) (BWord.boxContent a ν id w b) := fun b hbm => by
    obtain ⟨j', hj', hg', rfl⟩ := (boxesW_toBox_iff ν nm' w').1 hbm
    obtain ⟨hlt, hs, hi, -⟩ := hinto' j' hj' hg'
    rw [BWord.boxContent_genAt a ν nm' w' hnm₂ hj' hg',
      show nm' j' = id (nm' j') from rfl, BWord.boxContent_genAt a ν id w hnm₁ hlt (BGenB.sameBox_spec hs).1,
      BGenB.boxExp_congr a ν hs hi]
  rw [boxOp_congr (a ^ 2) (BWord.toBox ν nm' w') hcont]
  -- the strands of the box `j`: of its input bands, and of its output bands
  let nI : ℕ → ℕ := fun b => ((w.insAt b).map ν).sum
  let nO : ℕ → ℕ := fun b => ((w.outsAt b).map ν).sum
  refine closedVal_boxOp_eq_of_words (a ^ 2) nd₁ nd₂ hbox (fun b x => validW (nI b) x = some (nO b)) ?_ _ ?_
  · intro D hD
    classical
    let G : ℕ → Prop := fun b => validW (nI b) (D b) = some (nO b)
    let σ : BoxSpec := ⟨fun b => if G b then nI b else 0, fun b => if G b then nO b else 0,
      fun b => if G b then D b else []⟩
    have hσ : σ.Valid := BoxSpec.valid_of σ fun b => by
      by_cases h : G b
      · simp only [σ, h, ite_true]; exact h
      · simp [σ, h, validW]
    have hW : ∀ b ∈ boxesW (BWord.toBox ν id w),
        (sWordEval (a ^ 2) (D b) : Module.End k (ModelSpace k)) = sWordEval (a ^ 2) (σ.word b) :=
      fun b hb => by simp [σ, G, hD b hb]
    rw [boxOp_congr _ _ hW, boxOp_congr _ (BWord.toBox ν nm' w') fun b hb => hW b ((hbox b).2 hb),
      ← sWordEval_substW, ← sWordEval_substW]
    have hG : ∀ j < w.length, (w.genAt j).isBend = false → G j :=
      fun j hj hg => hD j ((boxesW_toBox_iff ν id w).2 ⟨j, hj, hg, rfl⟩)
    have hcab₁ : BWord.CableOK w.spec1 σ (w.pws ν) ν id w :=
      BWord.cableOK_of _ _ _ ν id w hbW fun j hj hg => ⟨rfl, rfl, rfl, by simp [σ, hG j hj hg, nI],
        by simp [σ, hG j hj hg, nO]⟩
    have hcab₂ : BWord.CableOK w.spec1 σ (w.pws ν) ν nm' w' :=
      BWord.cableOK_of _ _ _ ν nm' w' hbW' fun j hj hg => by
        obtain ⟨hlt, hs, hi, ho⟩ := hinto' j hj hg
        obtain ⟨hgb, hn, hno⟩ := BGenB.sameBox_spec hs
        exact ⟨hn, hno, by simp [BWord.pws, hi, ho], by simp [σ, hG _ hlt hgb, nI, hi],
          by simp [σ, hG _ hlt hgb, nO, ho]⟩
    obtain ⟨o, ho, hol, hcm⟩ := oRun_cable _ σ (w.pws ν) ν id w [] o₁ hnm₁ hcab₁ hA hb ho₁
    obtain ⟨o', ho', hol', hcm'⟩ := oRun_cable _ σ (w.pws ν) ν nm' w' [] o₁' hnm₂ hcab₂ hA' hb' ho₁'
    rw [he₁] at hcm
    rw [he₁'] at hcm'
    have hf : fitsW σ (BWord.toBox ν id w) = some 0 := by
      rw [fitsW_of_oRun σ _ ho, hcm.ends_nil (by simp)]; rfl
    have hf' : fitsW σ (BWord.toBox ν nm' w') = some 0 := by
      rw [fitsW_of_oRun σ _ ho', hcm'.ends_nil (by simp)]; rfl
    rw [hcm.ends_nil (by simp)] at hcm
    rw [hcm'.ends_nil (by simp)] at hcm'
    obtain ⟨st, hst, -⟩ := substW_run σ hσ _ 0 hf
    obtain ⟨st', hst', -⟩ := substW_run σ hσ _ 0 hf'
    have hl : o.loops = o'.loops := by
      rw [hol, hol', bLoops_eq, bLoops_eq]
      exact ((List.isPerm_iff.1 hperm).map ν).sum_eq
    have hm : ∀ d e, IsPort σ d → IsPort σ e → d.1 ∈ boxesW (BWord.toBox ν id w) →
        e.1 ∈ boxesW (BWord.toBox ν id w) →
          (o.marks.lookup d = o.marks.lookup e ↔ o'.marks.lookup d = o'.marks.lookup e) := by
      rintro ⟨b, p⟩ ⟨b', p'⟩ hd he hdb heb
      obtain ⟨j, hj, hgj, rfl⟩ := (boxesW_toBox_iff ν id w).1 hdb
      obtain ⟨j₂, hj₂, hgj₂, rfl⟩ := (boxesW_toBox_iff ν id w).1 heb
      have hsum : ∀ {i q}, i < w.length → (w.genAt i).isBend = false → IsPort σ (id i, q) →
          q < (w.pws ν i).sum := fun hi hg h => by
        simpa [IsPort, σ, hG _ hi hg, nI, nO, BWord.pws, List.sum_append] using h
      have hport : ∀ {i q}, i < w.length → q < (w.pws ν i).length → (i, q) ∈ w.ports := fun hi hq => by
        rw [BWord.mem_ports]
        refine ⟨hi, lt_of_lt_of_le hq ?_⟩
        simp only [BWord.pws, List.length_map, List.length_append, BWord.insAt, BWord.outsAt, List.length_take]
        omega
      obtain ⟨kk, hkk, s, hs, rfl⟩ := exists_prefix_sum _ (hsum hj hgj hd)
      obtain ⟨kk', hkk', s', hs', rfl⟩ := exists_prefix_sum _ (hsum hj₂ hgj₂ he)
      have m1 := hport hj hkk
      have m2 := hport hj₂ hkk'
      exact CabM.lookup_iff_of_band hcm hcm' (mem_of_lookup_isSome (hall _ m1).1)
        (mem_of_lookup_isSome (hall _ m2).1) (mem_of_lookup_isSome (hall _ m1).2)
        (mem_of_lookup_isSome (hall _ m2).2) (hpart _ m1 _ m2) hs hs'
    obtain ⟨hho, hhu⟩ := ho_hu_of_lookup hσ hf hf' nd₁ nd₂ hst hst' ho ho' hl hm
    exact closedVal_substW_eq (a ^ 2) σ hσ hf hf' nd₁ nd₂ hbox hst hst' hho hhu
  · intro b hbm x hx
    obtain ⟨j, hj, hgj, rfl⟩ := (boxesW_toBox_iff ν id w).1 hbm
    rw [BWord.boxContent_genAt a ν id w hnm₁ hj hgj] at hx
    exact BGenB.boxExp_valid a ν hgj (BWord.widthAdm_genAt ν w hA hbW hj) (BWord.bands_genAt w hbW hj) x hx


/-! ### Trust checks -/

/-- Two loops of width-`5` bands, each through one projector. -/
private def twoLoops : BWord ℕ := [.cap 0, .cap 2, .jw 2, .jw 1, .cup 2 5, .cup 0 5]

/-- The same, with the two projectors applied in the other order. -/
private def twoLoopsSwapped : BWord ℕ := [.cap 0, .cap 2, .jw 1, .jw 2, .cup 2 5, .cup 0 5]

/-- The same projectors on the same bands, with the caps joining the two cups into one loop. -/
private def oneLoop : BWord ℕ := [.cap 0, .cap 1, .jw 2, .jw 1, .cup 2 5, .cup 0 5]

/-- The renaming of the boxes of the swapped word: its projectors are the generators `2` and `3`, in the other
order. -/
private def swapNm (j : ℕ) : ℕ := if j = 2 then 3 else if j = 3 then 2 else j

/-- The certificate accepts two drawings that differ by commuting two boxes. -/
example : bandRunCert twoLoops twoLoopsSwapped swapNm = true := by decide +kernel

/-- It rejects a word with the same boxes on the same bands but another wiring (one loop through both projectors
instead of two loops). -/
example : bandRunCert twoLoops oneLoop id = false := by decide +kernel

/-- It rejects a word whose box sits on a band of another label. -/
example : bandRunCert twoLoops [.cap 0, .cap 2, .jw 2, .jw 1, .cup 2 5, .cup 0 6] id = false := by decide +kernel

/-- Non-vacuity of `closedVal_eval_eq_of_bandRunCert`: the two orders of the projectors have the same closed value,
for all widths on which the caps join bands of equal width. -/
example {k : Type*} [Field k] (a : kˣ) (ν : ℕ → ℕ) :
    closedVal (BWord.eval a ν twoLoops : Module.End k (ModelSpace k)) = closedVal (BWord.eval a ν twoLoopsSwapped) :=
  closedVal_eval_eq_of_bandRunCert a ν (nm' := swapNm) (by decide +kernel)
    (by simp [twoLoops, BWord.WidthAdm, BWord.bands, BGenB.bands, BGenB.WidthAdm])
    (by simp [twoLoopsSwapped, BWord.WidthAdm, BWord.bands, BGenB.bands, BGenB.WidthAdm])

end Lightlike.TemperleyLieb
