import Lightlike.TuraevViro.CraneYetterGlueBand
import Lightlike.Diagram.LongCompleteness

/-!
# The glued word of an edge star is label-consistent

`BWord.bandsFrom` and `BWord.eval` do not read labels where two band ends are identified: a cap closes any two bands.
The long completeness walk reasons about labels, so it needs the word to be consistent as a diagram: every cap closes
two bands of one label (`BWord.bandsStrictFrom`). This holds for the glued band word of every edge-star tree
(`StarTree.bandsStrict_glueBand_toGlue`): inside a node, every cap closes two bands of one triangle; between a node and
its child the legs meet face by face (`StarTree.toGlue_legsAligned`).

The proof follows the band computation of `CraneYetterGlueBand.lean` step by step, with the label check added: words
without caps check nothing (`BWord.bandsStrictFrom_eq_of_noCap`), a word moved up checks what it checked
(`BWord.bandsStrictFrom_shiftPos`), and the rainbows close each band with its mirror image.

The label check is what the walk of the long completeness argument needs of its input word. That argument rests on
the named hypothesis `hMM` of `BWord.closedVal_longCompleteness_core`, which this file does not prove. On the computed
walks the legs meet in reversed order at the stop: on the edge-star words of two cores, the join of the tetrahedron
0235 along the triangle 235 (core 0145) and that of 0345 along 345 (core 0123), walked from either end, brings the legs
as `x`, `y` to a vertex that reads them as `y`, `x` (a computation on a transcription of the words, not a Lean proof),
so `hMM` as stated fails on those words.
-/

open Finset

namespace Lightlike.TemperleyLieb

variable {L : Type*} [Inhabited L] [DecidableEq L]

/-- A generator that is not a cap checks no label. -/
theorem BGenB.bandsStrict_eq_bands {g : BGenB L} (h : ∀ i, g ≠ .cap i) (bs : List L) :
    g.bandsStrict bs = g.bands bs := by
  cases g with
  | cap i => exact absurd rfl (h i)
  | _ => rfl

/-- **A word without caps checks no label.** -/
theorem BWord.bandsStrictFrom_eq_of_noCap {bs : List L} :
    ∀ {w : BWord L}, (∀ g ∈ w, ∀ i, g ≠ .cap i) → BWord.bandsStrictFrom bs w = BWord.bandsFrom bs w
  | [], _ => rfl
  | g :: w, h => by
    simp only [BWord.bandsStrictFrom, BWord.bandsFrom,
      BWord.bandsStrictFrom_eq_of_noCap (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    congr 1
    funext b
    exact BGenB.bandsStrict_eq_bands (h g (by simp)) b

/-- A word moved up passes the label check where it passes it. -/
theorem BWord.bandsStrictFrom_shiftPos' (pre post : List L) {bs bs' : List L} {u : BWord L}
    (hb : BWord.bandsFrom bs u = some bs') (hs : BWord.bandsStrictFrom bs u = some bs') :
    BWord.bandsStrictFrom (pre ++ bs ++ post) (u.shiftPos pre.length) = some (pre ++ bs' ++ post) := by
  rw [BWord.bandsStrictFrom_shiftPos pre post hb, hs]
  rfl

/-- A word passes the label check with bands added on top. -/
theorem BWord.bandsStrictFrom_append_post (post : List L) {bs bs' : List L} {u : BWord L}
    (hs : BWord.bandsStrictFrom bs u = some bs') : BWord.bandsStrictFrom (bs ++ post) u = some (bs' ++ post) := by
  simpa using BWord.bandsStrictFrom_shiftPos' [] post (BWord.bandsFrom_of_bandsStrictFrom hs) hs

end Lightlike.TemperleyLieb

open Lightlike.TemperleyLieb

namespace Lightlike.TV

section openBandStrict

variable {L : Type*} [Inhabited L] [DecidableEq L]

omit [Inhabited L] [DecidableEq L] in
/-- A rainbow of cups has no cap. -/
lemma noCap_cupsRainbowW (P : List L) : ∀ j, ∀ g ∈ (cupsRainbowW j P : BWord L), ∀ i, g ≠ .cap i := by
  induction P with
  | nil => intro j g hg; simp [cupsRainbowW] at hg
  | cons p P ih =>
    intro j g hg i
    simp only [cupsRainbowW, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact ih (j + 1) g hg i
    · simp

omit [Inhabited L] [DecidableEq L] in
/-- The leg crossings have no cap. -/
lemma noCap_legsUpW (n : ℕ) (d : Bool) : ∀ g ∈ (legsUpW n d : BWord L), ∀ i, g ≠ .cap i := by
  intro g hg i
  simp only [legsUpW, List.mem_append, BWord.crossUp, List.mem_reverse, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ <;> simp

omit [Inhabited L] [DecidableEq L] in
/-- The leg crossings have no cap. -/
lemma noCap_legsDownW (n : ℕ) (d : Bool) : ∀ g ∈ (legsDownW n d : BWord L), ∀ i, g ≠ .cap i := by
  intro g hg i
  simp only [legsDownW, List.mem_append, BWord.crossDown, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ <;> simp

/-- **A rainbow of caps closes each band with its mirror image**, so it passes the label check. -/
lemma bandsStrict_capsRainbowW (P : List L) : ∀ pre post : List L,
    BWord.bandsStrictFrom (pre ++ P ++ P.reverse ++ post) (capsRainbowW pre.length P) = some (pre ++ post) := by
  induction P with
  | nil => intro pre post; simp [capsRainbowW, BWord.bandsStrictFrom]
  | cons p P ih =>
    intro pre post
    have e : pre ++ p :: P ++ (p :: P).reverse ++ post = (pre ++ [p]) ++ P ++ P.reverse ++ ([p] ++ post) := by simp
    have h2 := ih (pre ++ [p]) ([p] ++ post)
    simp only [List.length_append, List.length_singleton] at h2
    rw [e, capsRainbowW, BWord.bandsStrictFrom, h2, Option.bind_some]
    have e2 : pre ++ [p] ++ ([p] ++ post) = pre ++ p :: p :: post := by simp
    rw [e2]
    simp only [BGenB.bandsStrict, getD_length_append, getD_length_add_append, List.getD_cons_zero,
      List.getD_cons_succ, ↓reduceIte]
    simp [BGenB.bands]

/-- **The opened network passes the label check** when its closing and creating words do. -/
theorem bandsStrict_openBandW (u₁ u₂ l₁ l₂ : L) (P Q : List L) (Tw Bw : BWord L)
    (hT : BWord.bandsStrictFrom (P ++ u₁ :: u₂ :: Q) Tw = some [])
    (hB : BWord.bandsStrictFrom [] Bw = some (P ++ l₁ :: l₂ :: Q)) :
    BWord.bandsStrictFrom [u₁, u₂] (openBandW P Q Tw Bw) = some [l₁, l₂] := by
  have b1 : BWord.bandsStrictFrom [u₁, u₂] (cupsRainbowW 2 P) = some (u₁ :: u₂ :: (P ++ P.reverse)) := by
    rw [BWord.bandsStrictFrom_eq_of_noCap (noCap_cupsRainbowW P 2)]
    simpa using bandsFrom_cupsRainbowW P [u₁, u₂] []
  have b2 : BWord.bandsStrictFrom (u₁ :: u₂ :: (P ++ P.reverse)) (legsUpW P.length false) =
      some (P ++ u₁ :: u₂ :: P.reverse) := by
    rw [BWord.bandsStrictFrom_eq_of_noCap (noCap_legsUpW _ _)]
    exact bandsFrom_legsUpW u₁ u₂ false P P.reverse
  have b3 : BWord.bandsStrictFrom (P ++ u₁ :: u₂ :: P.reverse) (cupsRainbowW (P.length + 2) Q) =
      some (P ++ u₁ :: u₂ :: (Q ++ Q.reverse ++ P.reverse)) := by
    rw [BWord.bandsStrictFrom_eq_of_noCap (noCap_cupsRainbowW Q _)]
    simpa using bandsFrom_cupsRainbowW Q (P ++ [u₁, u₂]) P.reverse
  have b4 : BWord.bandsStrictFrom (P ++ u₁ :: u₂ :: (Q ++ Q.reverse ++ P.reverse)) Tw =
      some (Q.reverse ++ P.reverse) := by
    simpa using BWord.bandsStrictFrom_append_post (Q.reverse ++ P.reverse) hT
  have b5 : BWord.bandsStrictFrom (Q.reverse ++ P.reverse) Bw =
      some (P ++ l₁ :: l₂ :: (Q ++ Q.reverse ++ P.reverse)) := by
    simpa using BWord.bandsStrictFrom_append_post (Q.reverse ++ P.reverse) hB
  have b6 : BWord.bandsStrictFrom (P ++ l₁ :: l₂ :: (Q ++ Q.reverse ++ P.reverse)) (capsRainbowW (P.length + 2) Q) =
      some (P ++ l₁ :: l₂ :: P.reverse) := by
    simpa using bandsStrict_capsRainbowW Q (P ++ [l₁, l₂]) P.reverse
  have b7 : BWord.bandsStrictFrom (P ++ l₁ :: l₂ :: P.reverse) (legsDownW P.length true) =
      some (l₁ :: l₂ :: (P ++ P.reverse)) := by
    rw [BWord.bandsStrictFrom_eq_of_noCap (noCap_legsDownW _ _)]
    exact bandsFrom_legsDownW l₁ l₂ true P P.reverse
  have b8 : BWord.bandsStrictFrom (l₁ :: l₂ :: (P ++ P.reverse)) (capsRainbowW 2 P) = some [l₁, l₂] := by
    simpa using bandsStrict_capsRainbowW P [l₁, l₂] []
  simp only [openBandW, BWord.bandsStrictFrom_append, b1, Option.bind_some, b2, b3, b4, b5, b6, b7, b8]

end openBandStrict

section strictQ

variable {L : Type*} [Inhabited L] [DecidableEq L]

set_option maxHeartbeats 1600000 in
/-- The opened word at the slot `0̂` passes the label check between the legs of the slot. -/
theorem bandsStrict_openAtBandQ_0 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m))
    (hSs : ∀ m, BWord.bandsStrictFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.bandsStrictFrom (slotUpBands f 0) (openWordQ f d S 0) = some (slotLowBands f 0) := by
  have tq0 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1) (hSs 1)
  have tq1 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have tq2 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2) (hSs 2)
  have tq3 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4) (hSs 4)
  have tq4 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] [.cap 0, .cap 2, .cap 1, .cap 2] = some [] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6)) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, tv1, Option.bind_some, tq2]
  have tv3 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6)))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, tv2, Option.bind_some, tq3]
  have tv4 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6))))) = some [] := by
    rw [BWord.bandsStrictFrom_append, tv3, Option.bind_some, tq4]
  have bq0 : BWord.bandsStrictFrom [] [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})] = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have bq1 : BWord.bandsStrictFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3) (hSs 3)
  have bv0 := bq0
  have bv1 : BWord.bandsStrictFrom [] ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, bv0, Option.bind_some, bq1]
  exact bandsStrict_openBandW (f {1, 2, 3}) (f {1, 3, 4}) (f {1, 2, 4}) (f {2, 3, 4}) [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] _ _ tv4 bv1

set_option maxHeartbeats 1600000 in
/-- The opened word at the slot `1̂` passes the label check between the legs of the slot. -/
theorem bandsStrict_openAtBandQ_1 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m))
    (hSs : ∀ m, BWord.bandsStrictFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.bandsStrictFrom (slotUpBands f 1) (openWordQ f d S 1) = some (slotLowBands f 1) := by
  have tq0 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have tq1 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2) (hSs 2)
  have tq2 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4) (hSs 4)
  have tq3 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] [.cap 0, .cap 2, .cap 1, .cap 2] = some [] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0])) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0]))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, tv1, Option.bind_some, tq2]
  have tv3 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0])))) = some [] := by
    rw [BWord.bandsStrictFrom_append, tv2, Option.bind_some, tq3]
  have bq0 : BWord.bandsStrictFrom [] [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})] = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have bq1 : BWord.bandsStrictFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3) (hSs 3)
  have bq2 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0) (hSs 0)
  have bv0 := bq0
  have bv1 : BWord.bandsStrictFrom [] ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsStrictFrom [] ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, bv1, Option.bind_some, bq2]
  exact bandsStrict_openBandW (f {0, 3, 4}) (f {0, 2, 3}) (f {2, 3, 4}) (f {0, 2, 4}) [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] _ _ tv3 bv2

set_option maxHeartbeats 1600000 in
/-- The opened word at the slot `2̂` passes the label check between the legs of the slot. -/
theorem bandsStrict_openAtBandQ_2 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m))
    (hSs : ∀ m, BWord.bandsStrictFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.bandsStrictFrom (slotUpBands f 2) (openWordQ f d S 2) = some (slotLowBands f 2) := by
  have tq0 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4) (hSs 4)
  have tq1 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] [.cap 0, .cap 2, .cap 1, .cap 2] = some [] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5)) = some [] := by
    rw [BWord.bandsStrictFrom_append, tv0, Option.bind_some, tq1]
  have bq0 : BWord.bandsStrictFrom [] [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})] = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have bq1 : BWord.bandsStrictFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3) (hSs 3)
  have bq2 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0) (hSs 0)
  have bq3 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1) (hSs 1)
  have bq4 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have bv0 := bq0
  have bv1 : BWord.bandsStrictFrom [] ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsStrictFrom [] ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, bv1, Option.bind_some, bq2]
  have bv3 : BWord.bandsStrictFrom [] ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, bv2, Option.bind_some, bq3]
  have bv4 : BWord.bandsStrictFrom [] ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, bv3, Option.bind_some, bq4]
  exact bandsStrict_openBandW (f {0, 1, 3}) (f {0, 3, 4}) (f {0, 1, 4}) (f {1, 3, 4}) [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] _ _ tv1 bv4

set_option maxHeartbeats 1600000 in
/-- The opened word at the slot `3̂` passes the label check between the legs of the slot. -/
theorem bandsStrict_openAtBandQ_3 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m))
    (hSs : ∀ m, BWord.bandsStrictFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.bandsStrictFrom (slotUpBands f 3) (openWordQ f d S 3) = some (slotLowBands f 3) := by
  have tq0 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0) (hSs 0)
  have tq1 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1) (hSs 1)
  have tq2 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have tq3 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2) (hSs 2)
  have tq4 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4) (hSs 4)
  have tq5 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] [.cap 0, .cap 2, .cap 1, .cap 2] = some [] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4)) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, tv1, Option.bind_some, tq2]
  have tv3 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4)))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, tv2, Option.bind_some, tq3]
  have tv4 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4))))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, tv3, Option.bind_some, tq4]
  have tv5 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4)))))) = some [] := by
    rw [BWord.bandsStrictFrom_append, tv4, Option.bind_some, tq5]
  have bq0 : BWord.bandsStrictFrom [] [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})] = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have bv0 := bq0
  exact bandsStrict_openBandW (f {0, 2, 4}) (f {0, 1, 2}) (f {1, 2, 4}) (f {0, 1, 4}) [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] _ _ tv5 bv0

set_option maxHeartbeats 1600000 in
/-- The opened word at the slot `4̂` passes the label check between the legs of the slot. -/
theorem bandsStrict_openAtBandQ_4 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m))
    (hSs : ∀ m, BWord.bandsStrictFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.bandsStrictFrom (slotUpBands f 4) (openWordQ f d S 4) = some (slotLowBands f 4) := by
  have tq0 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] [.cap 0, .cap 2, .cap 1, .cap 2] = some [] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have tv0 := tq0
  have bq0 : BWord.bandsStrictFrom [] [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})] = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have bq1 : BWord.bandsStrictFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3) (hSs 3)
  have bq2 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0) (hSs 0)
  have bq3 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1) (hSs 1)
  have bq4 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have bq5 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2) (hSs 2)
  have bv0 := bq0
  have bv1 : BWord.bandsStrictFrom [] ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsStrictFrom [] ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, bv1, Option.bind_some, bq2]
  have bv3 : BWord.bandsStrictFrom [] ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, bv2, Option.bind_some, bq3]
  have bv4 : BWord.bandsStrictFrom [] ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, bv3, Option.bind_some, bq4]
  have bv5 : BWord.bandsStrictFrom [] ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])))))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, bv4, Option.bind_some, bq5]
  exact bandsStrict_openBandW (f {0, 1, 2}) (f {0, 2, 3}) (f {0, 1, 3}) (f {1, 2, 3}) [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] _ _ tv0 bv5

/-- **The opened word of a plain node passes the label check** between the legs of its slot. -/
theorem bandsStrict_openWordQ (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m))
    (hSs : ∀ m, BWord.bandsStrictFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) (m : Fin 5) :
    BWord.bandsStrictFrom (slotUpBands f m) (openWordQ f d S m) = some (slotLowBands f m) := by
  match m with
  | 0 => exact bandsStrict_openAtBandQ_0 f d S hS hSs
  | 1 => exact bandsStrict_openAtBandQ_1 f d S hS hSs
  | 2 => exact bandsStrict_openAtBandQ_2 f d S hS hSs
  | 3 => exact bandsStrict_openAtBandQ_3 f d S hS hSs
  | 4 => exact bandsStrict_openAtBandQ_4 f d S hS hSs

set_option maxHeartbeats 1600000 in
/-- **The closed 15j band word passes the label check**: every cap closes two bands of one triangle. -/
theorem bandsStrict_net15jBandQ (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotLowBands f m) (S m) = some (slotUpBands f m))
    (hSs : ∀ m, BWord.bandsStrictFrom (slotLowBands f m) (S m) = some (slotUpBands f m)) :
    BWord.bandsStrictFrom [] (net15jBandQ f d S) = some [] := by
  have cq0 : BWord.bandsStrictFrom [] [.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})] = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have cq1 : BWord.bandsStrictFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3) (hSs 3)
  have cq2 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0) (hSs 0)
  have cq3 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1) (hSs 1)
  have cq4 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] [.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have cq5 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2) (hSs 2)
  have cq6 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4) (hSs 4)
  have cq7 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] [.cap 0, .cap 2, .cap 1, .cap 2] = some [] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have cv0 := cq0
  have cv1 : BWord.bandsStrictFrom [] ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, cv0, Option.bind_some, cq1]
  have cv2 : BWord.bandsStrictFrom [] ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, cv1, Option.bind_some, cq2]
  have cv3 : BWord.bandsStrictFrom [] ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, cv2, Option.bind_some, cq3]
  have cv4 : BWord.bandsStrictFrom [] ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, cv3, Option.bind_some, cq4]
  have cv5 : BWord.bandsStrictFrom [] ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])))))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, cv4, Option.bind_some, cq5]
  have cv6 : BWord.bandsStrictFrom [] ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})]))))))) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, cv5, Option.bind_some, cq6]
  have cv7 : BWord.bandsStrictFrom [] ([.cap 0, .cap 2, .cap 1, .cap 2] ++ ((S 4).shiftPos 5 ++ ((S 2).shiftPos 1 ++ ([.cup 4 (f {0, 1, 3}), .X 3 d, .X 2 d, .cap 0] ++ ((S 1).shiftPos 6 ++ ((S 0).shiftPos 4 ++ ((S 3).shiftPos 1 ++ ([.cup 2 (f {0, 1, 4}), .cup 3 (f {2, 3, 4}), .cup 1 (f {1, 2, 4}), .cup 0 (f {0, 2, 4})])))))))) = some [] := by
    rw [BWord.bandsStrictFrom_append, cv6, Option.bind_some, cq7]
  exact cv7

end strictQ

section strictR

variable {L : Type*} [Inhabited L] [DecidableEq L]

set_option maxHeartbeats 1600000 in
/-- The opened word at the slot `0̂` passes the label check between the legs of the slot. -/
theorem bandsStrict_openAtBandR_0 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m))
    (hSs : ∀ m, BWord.bandsStrictFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.bandsStrictFrom (slotLowBands f 0) (openWordR f d S 0) = some (slotUpBands f 0) := by
  have tq0 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3) (hSs 3)
  have tq1 : BWord.bandsStrictFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] [.cap 0, .cap 1, .cap 3, .cap 2] = some [] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1)) = some [] := by
    rw [BWord.bandsStrictFrom_append, tv0, Option.bind_some, tq1]
  have bq0 : BWord.bandsStrictFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})] = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have bq1 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4) (hSs 4)
  have bq2 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2) (hSs 2)
  have bq3 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] [.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have bq4 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1) (hSs 1)
  have bv0 := bq0
  have bv1 : BWord.bandsStrictFrom [] ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsStrictFrom [] ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, bv1, Option.bind_some, bq2]
  have bv3 : BWord.bandsStrictFrom [] ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, bv2, Option.bind_some, bq3]
  have bv4 : BWord.bandsStrictFrom [] ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, bv3, Option.bind_some, bq4]
  exact bandsStrict_openBandW (f {1, 2, 4}) (f {2, 3, 4}) (f {1, 2, 3}) (f {1, 3, 4}) [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] _ _ tv1 bv4

set_option maxHeartbeats 1600000 in
/-- The opened word at the slot `1̂` passes the label check between the legs of the slot. -/
theorem bandsStrict_openAtBandR_1 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m))
    (hSs : ∀ m, BWord.bandsStrictFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.bandsStrictFrom (slotLowBands f 1) (openWordR f d S 1) = some (slotUpBands f 1) := by
  have tq0 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0) (hSs 0)
  have tq1 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3) (hSs 3)
  have tq2 : BWord.bandsStrictFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] [.cap 0, .cap 1, .cap 3, .cap 2] = some [] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4)) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4))) = some [] := by
    rw [BWord.bandsStrictFrom_append, tv1, Option.bind_some, tq2]
  have bq0 : BWord.bandsStrictFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})] = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have bq1 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4) (hSs 4)
  have bq2 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2) (hSs 2)
  have bq3 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] [.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have bv0 := bq0
  have bv1 : BWord.bandsStrictFrom [] ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsStrictFrom [] ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, bv1, Option.bind_some, bq2]
  have bv3 : BWord.bandsStrictFrom [] ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, bv2, Option.bind_some, bq3]
  exact bandsStrict_openBandW (f {2, 3, 4}) (f {0, 2, 4}) (f {0, 3, 4}) (f {0, 2, 3}) [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] _ _ tv2 bv3

set_option maxHeartbeats 1600000 in
/-- The opened word at the slot `2̂` passes the label check between the legs of the slot. -/
theorem bandsStrict_openAtBandR_2 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m))
    (hSs : ∀ m, BWord.bandsStrictFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.bandsStrictFrom (slotLowBands f 2) (openWordR f d S 2) = some (slotUpBands f 2) := by
  have tq0 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] [.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have tq1 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1) (hSs 1)
  have tq2 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0) (hSs 0)
  have tq3 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3) (hSs 3)
  have tq4 : BWord.bandsStrictFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] [.cap 0, .cap 1, .cap 3, .cap 2] = some [] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4])) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4]))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, tv1, Option.bind_some, tq2]
  have tv3 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4])))) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, tv2, Option.bind_some, tq3]
  have tv4 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4]))))) = some [] := by
    rw [BWord.bandsStrictFrom_append, tv3, Option.bind_some, tq4]
  have bq0 : BWord.bandsStrictFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})] = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have bq1 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4) (hSs 4)
  have bv0 := bq0
  have bv1 : BWord.bandsStrictFrom [] ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, bv0, Option.bind_some, bq1]
  exact bandsStrict_openBandW (f {0, 1, 4}) (f {1, 3, 4}) (f {0, 1, 3}) (f {0, 3, 4}) [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] _ _ tv4 bv1

set_option maxHeartbeats 1600000 in
/-- The opened word at the slot `3̂` passes the label check between the legs of the slot. -/
theorem bandsStrict_openAtBandR_3 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m))
    (hSs : ∀ m, BWord.bandsStrictFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.bandsStrictFrom (slotLowBands f 3) (openWordR f d S 3) = some (slotUpBands f 3) := by
  have tq0 : BWord.bandsStrictFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] [.cap 0, .cap 1, .cap 3, .cap 2] = some [] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have tv0 := tq0
  have bq0 : BWord.bandsStrictFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})] = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have bq1 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4) (hSs 4)
  have bq2 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2) (hSs 2)
  have bq3 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] [.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have bq4 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1) (hSs 1)
  have bq5 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0) (hSs 0)
  have bv0 := bq0
  have bv1 : BWord.bandsStrictFrom [] ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, bv0, Option.bind_some, bq1]
  have bv2 : BWord.bandsStrictFrom [] ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, bv1, Option.bind_some, bq2]
  have bv3 : BWord.bandsStrictFrom [] ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, bv2, Option.bind_some, bq3]
  have bv4 : BWord.bandsStrictFrom [] ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, bv3, Option.bind_some, bq4]
  have bv5 : BWord.bandsStrictFrom [] ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, bv4, Option.bind_some, bq5]
  exact bandsStrict_openBandW (f {1, 2, 4}) (f {0, 1, 4}) (f {0, 2, 4}) (f {0, 1, 2}) [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] _ _ tv0 bv5

set_option maxHeartbeats 1600000 in
/-- The opened word at the slot `4̂` passes the label check between the legs of the slot. -/
theorem bandsStrict_openAtBandR_4 (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m))
    (hSs : ∀ m, BWord.bandsStrictFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.bandsStrictFrom (slotLowBands f 4) (openWordR f d S 4) = some (slotUpBands f 4) := by
  have tq0 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2) (hSs 2)
  have tq1 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] [.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have tq2 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1) (hSs 1)
  have tq3 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0) (hSs 0)
  have tq4 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3) (hSs 3)
  have tq5 : BWord.bandsStrictFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] [.cap 0, .cap 1, .cap 3, .cap 2] = some [] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have tv0 := tq0
  have tv1 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1)) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, tv0, Option.bind_some, tq1]
  have tv2 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, tv1, Option.bind_some, tq2]
  have tv3 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1)))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, tv2, Option.bind_some, tq3]
  have tv4 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1))))) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, tv3, Option.bind_some, tq4]
  have tv5 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1)))))) = some [] := by
    rw [BWord.bandsStrictFrom_append, tv4, Option.bind_some, tq5]
  have bq0 : BWord.bandsStrictFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})] = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have bv0 := bq0
  exact bandsStrict_openBandW (f {0, 1, 3}) (f {1, 2, 3}) (f {0, 1, 2}) (f {0, 2, 3}) [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] _ _ tv5 bv0

/-- **The opened word of a reflected node passes the label check** between the legs of its slot. -/
theorem bandsStrict_openWordR (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m))
    (hSs : ∀ m, BWord.bandsStrictFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) (m : Fin 5) :
    BWord.bandsStrictFrom (slotLowBands f m) (openWordR f d S m) = some (slotUpBands f m) := by
  match m with
  | 0 => exact bandsStrict_openAtBandR_0 f d S hS hSs
  | 1 => exact bandsStrict_openAtBandR_1 f d S hS hSs
  | 2 => exact bandsStrict_openAtBandR_2 f d S hS hSs
  | 3 => exact bandsStrict_openAtBandR_3 f d S hS hSs
  | 4 => exact bandsStrict_openAtBandR_4 f d S hS hSs

set_option maxHeartbeats 1600000 in
/-- **The closed 15j band word passes the label check**: every cap closes two bands of one triangle. -/
theorem bandsStrict_net15jBandR (f : Finset (Fin 5) → L) (d : Bool) (S : Fin 5 → BWord L)
    (hS : ∀ m, BWord.bandsFrom (slotUpBands f m) (S m) = some (slotLowBands f m))
    (hSs : ∀ m, BWord.bandsStrictFrom (slotUpBands f m) (S m) = some (slotLowBands f m)) :
    BWord.bandsStrictFrom [] (net15jBandR f d S) = some [] := by
  have cq0 : BWord.bandsStrictFrom [] [.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})] = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have cq1 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 2}, f {0, 2, 3}, f {0, 2, 3}] ((S 4).shiftPos 5) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}] [f {0, 2, 3}] (hS 4) (hSs 4)
  have cq2 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] ((S 2).shiftPos 1) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 1, 2}] [f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] (hS 2) (hSs 2)
  have cq3 : BWord.bandsStrictFrom [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] [.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have cq4 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] ((S 1).shiftPos 6) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}] [] (hS 1) (hSs 1)
  have cq5 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 0).shiftPos 4) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}] [f {2, 3, 4}, f {0, 2, 4}] (hS 0) (hSs 0)
  have cq6 : BWord.bandsStrictFrom [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] ((S 3).shiftPos 1) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] :=
    BWord.bandsStrictFrom_shiftPos' [f {0, 2, 4}] [f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] (hS 3) (hSs 3)
  have cq7 : BWord.bandsStrictFrom [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] [.cap 0, .cap 1, .cap 3, .cap 2] = some [] := by
    simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  have cv0 := cq0
  have cv1 : BWord.bandsStrictFrom [] ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])) = some [f {0, 1, 2}, f {0, 1, 3}, f {0, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, cv0, Option.bind_some, cq1]
  have cv2 : BWord.bandsStrictFrom [] ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))) = some [f {0, 1, 2}, f {0, 1, 4}, f {1, 3, 4}, f {0, 3, 4}, f {0, 1, 3}, f {0, 1, 3}, f {1, 2, 3}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, cv1, Option.bind_some, cq2]
  have cv3 : BWord.bandsStrictFrom [] ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
    rw [BWord.bandsStrictFrom_append, cv2, Option.bind_some, cq3]
  have cv4 : BWord.bandsStrictFrom [] ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 3}, f {1, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, cv3, Option.bind_some, cq4]
  have cv5 : BWord.bandsStrictFrom [] ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))))) = some [f {0, 2, 4}, f {0, 2, 4}, f {0, 1, 2}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, cv4, Option.bind_some, cq5]
  have cv6 : BWord.bandsStrictFrom [] ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]))))))) = some [f {0, 2, 4}, f {1, 2, 4}, f {0, 1, 4}, f {0, 1, 4}, f {1, 2, 4}, f {2, 3, 4}, f {2, 3, 4}, f {0, 2, 4}] := by
    rw [BWord.bandsStrictFrom_append, cv5, Option.bind_some, cq6]
  have cv7 : BWord.bandsStrictFrom [] ([.cap 0, .cap 1, .cap 3, .cap 2] ++ ((S 3).shiftPos 1 ++ ((S 0).shiftPos 4 ++ ((S 1).shiftPos 6 ++ ([.cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4] ++ ((S 2).shiftPos 1 ++ ((S 4).shiftPos 5 ++ ([.cup 2 (f {0, 3, 4}), .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})])))))))) = some [] := by
    rw [BWord.bandsStrictFrom_append, cv6, Option.bind_some, cq7]
  exact cv7

end strictR

section glueTreeStrict

variable {L : Type*} [Inhabited L] [DecidableEq L] {N : ℕ}

namespace GlueTree

variable {G : GlueTree N} {lab : Fin N → Finset (Fin 5) → L} {tet : Fin N → Fin 5 → L}

omit [Inhabited L] [DecidableEq L] in
/-- The end legs of a slot are two bands. -/
lemma tgtBands_pair (n : Fin N) (m : Fin 5) : ∃ t₁ t₂, G.tgtBands lab n m = [t₁, t₂] := by
  unfold tgtBands
  split_ifs <;> fin_cases m <;> exact ⟨_, _, rfl⟩

omit [Inhabited L] [DecidableEq L] in
/-- The start legs of a slot are two bands. -/
lemma srcBands_pair (n : Fin N) (m : Fin 5) : ∃ s₁ s₂, G.srcBands lab n m = [s₁, s₂] := by
  unfold srcBands
  split_ifs <;> fin_cases m <;> exact ⟨_, _, rfl⟩

/-- The projector pair checks no label. -/
lemma bandsStrict_jwPair (b₁ b₂ : L) : BWord.bandsStrictFrom [b₁, b₂] ([.jw 0, .jw 1] : BWord L) = some [b₁, b₂] := by
  simp [BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]

/-- A leg crossing checks no label. -/
lemma bandsStrict_legXW (x d : Bool) (b₁ b₂ : L) :
    BWord.bandsStrictFrom [b₁, b₂] (legXW x d : BWord L) = some (if x then [b₁, b₂].reverse else [b₁, b₂]) := by
  cases x <;> simp [legXW, BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]

/-- **The slot words of the glued tree pass the label check** between the legs of their slots, when the legs of every
glued slot meet. -/
theorem bandsStrict_glueBandD (hA : G.LegsAligned lab) : ∀ d n m,
    BWord.bandsStrictFrom (G.srcBands lab n m) (G.glueBandD lab tet d n m) = some (G.tgtBands lab n m) := by
  have dumb : ∀ n m, BWord.bandsStrictFrom (G.srcBands lab n m) (dumbW (G.tgtBands lab n m) (tet n m)) =
      some (G.tgtBands lab n m) := fun n m => by
    obtain ⟨s₁, s₂, hs⟩ := G.srcBands_pair (lab := lab) n m
    obtain ⟨t₁, t₂, ht⟩ := G.tgtBands_pair (lab := lab) n m
    rw [hs, ht]
    simp [dumbW, BWord.bandsStrictFrom, BGenB.bandsStrict, BGenB.bands]
  intro d
  induction d with
  | zero => intro n m; exact dumb n m
  | succ d ih =>
    intro n m
    cases hk : G.kid n m with
    | none => simp only [glueBandD, hk]; exact dumb n m
    | some x =>
      obtain ⟨c, m', xl, xu⟩ := x
      obtain ⟨hal, hau⟩ := hA n m c m' xl xu hk
      obtain ⟨s₁, s₂, hs⟩ := G.srcBands_pair (lab := lab) n m
      obtain ⟨p₁, p₂, hp⟩ := G.srcBands_pair (lab := lab) c m'
      have hOb : BWord.bandsStrictFrom (G.tgtBands lab c m') (if (G.kind c).refl then
          openWordR (lab c) (!(G.kind c).inv) (G.glueBandD lab tet d c) m' else
          openWordQ (lab c) (!(G.kind c).inv) (G.glueBandD lab tet d c) m') = some (G.srcBands lab c m') := by
        cases hr : (G.kind c).refl
        · have hSs : ∀ m, BWord.bandsStrictFrom (slotLowBands (lab c) m) (G.glueBandD lab tet d c m) =
              some (slotUpBands (lab c) m) := fun m => by simpa [srcBands, tgtBands, hr] using ih c m
          simp only [tgtBands, srcBands, hr, Bool.false_eq_true, ↓reduceIte]
          exact bandsStrict_openWordQ _ _ _ (fun m => BWord.bandsFrom_of_bandsStrictFrom (hSs m)) hSs m'
        · have hSs : ∀ m, BWord.bandsStrictFrom (slotUpBands (lab c) m) (G.glueBandD lab tet d c m) =
              some (slotLowBands (lab c) m) := fun m => by simpa [srcBands, tgtBands, hr] using ih c m
          simp only [tgtBands, srcBands, hr, ↓reduceIte]
          exact bandsStrict_openWordR _ _ _ (fun m => BWord.bandsFrom_of_bandsStrictFrom (hSs m)) hSs m'
      rw [hs] at hal ⊢
      rw [hp] at hau hOb
      simp only [glueBandD, hk]
      have bC : BWord.bandsStrictFrom [s₁, s₂] (legXW xl true ++ [.jw 0, .jw 1]) = some (G.tgtBands lab c m') := by
        rw [BWord.bandsStrictFrom_append, bandsStrict_jwPair, Option.bind_some, bandsStrict_legXW, hal]
      have bO : BWord.bandsStrictFrom [s₁, s₂] ((if (G.kind c).refl then
          openWordR (lab c) (!(G.kind c).inv) (G.glueBandD lab tet d c) m' else
          openWordQ (lab c) (!(G.kind c).inv) (G.glueBandD lab tet d c) m') ++
            (legXW xl true ++ [.jw 0, .jw 1])) = some [p₁, p₂] := by
        rw [BWord.bandsStrictFrom_append, bC, Option.bind_some, hOb]
      have bB : BWord.bandsStrictFrom [s₁, s₂] (legXW xu false ++ ((if (G.kind c).refl then
          openWordR (lab c) (!(G.kind c).inv) (G.glueBandD lab tet d c) m' else
          openWordQ (lab c) (!(G.kind c).inv) (G.glueBandD lab tet d c) m') ++
            (legXW xl true ++ [.jw 0, .jw 1]))) = some (G.tgtBands lab n m) := by
        rw [BWord.bandsStrictFrom_append, bO, Option.bind_some, bandsStrict_legXW, hau]
      obtain ⟨t₁, t₂, ht⟩ := G.tgtBands_pair (lab := lab) n m
      rw [BWord.bandsStrictFrom_append, bB, Option.bind_some, ht, bandsStrict_jwPair]

/-- **The glued word of the tree passes the label check** and closes, when the legs of every glued slot meet. -/
theorem bandsStrict_glueBand (hA : G.LegsAligned lab) (d : ℕ) (root : Fin N) :
    BWord.bandsStrictFrom [] (G.glueBand lab tet d root) = some [] := by
  have hs := bandsStrict_glueBandD (tet := tet) hA d root
  unfold glueBand
  cases hr : (G.kind root).refl
  · have hSs : ∀ m, BWord.bandsStrictFrom (slotLowBands (lab root) m) (G.glueBandD lab tet d root m) =
        some (slotUpBands (lab root) m) := fun m => by simpa [srcBands, tgtBands, hr] using hs m
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact bandsStrict_net15jBandQ _ _ _ (fun m => BWord.bandsFrom_of_bandsStrictFrom (hSs m)) hSs
  · have hSs : ∀ m, BWord.bandsStrictFrom (slotUpBands (lab root) m) (G.glueBandD lab tet d root m) =
        some (slotLowBands (lab root) m) := fun m => by simpa [srcBands, tgtBands, hr] using hs m
    simp only [↓reduceIte]
    exact bandsStrict_net15jBandR _ _ _ (fun m => BWord.bandsFrom_of_bandsStrictFrom (hSs m)) hSs

end GlueTree

end glueTreeStrict

variable {V : Type*} [LinearOrder V] {S : Finset (Finset V)} (T : StarTree S) (hS : ∀ s ∈ S, #s = 5)
  (col : Finset V → ℕ) (o : Finset V → ℤ)

/-- **The glued word of an edge star is label-consistent**: with the faces and tetrahedra of the complex as labels,
every cap of `glueBand` closes two bands of one face, and the word is closed. -/
theorem StarTree.bandsStrict_glueBand_toGlue (d : ℕ) (root : Fin #S) :
    BWord.bandsStrictFrom []
      ((T.toGlue hS col o).glueBand (StarTree.faceLabs hS) (StarTree.tetLabs hS) d root) = some [] :=
  GlueTree.bandsStrict_glueBand (T.toGlue_legsAligned hS col o) d root

/-! ### Checks -/

/-- Control: the label check rejects a cap of two different labels, which the bands accept. -/
example : BWord.bandsFrom ([1, 2] : List ℕ) [.cap 0] = some [] ∧ BWord.bandsStrictFrom ([1, 2] : List ℕ) [.cap 0] = none := by
  decide

/-- Non-vacuity: the glued word of the star of two 4-simplices, whose second simplex is glued to the first, passes the
label check at every depth. -/
example (d : ℕ) (root : Fin #twoStar) :
    BWord.bandsStrictFrom [] ((twoStarTree.toGlue twoStar_card twoStarCol (fun _ => 1)).glueBand
      (StarTree.faceLabs twoStar_card) (StarTree.tetLabs twoStar_card) d root) = some [] :=
  twoStarTree.bandsStrict_glueBand_toGlue twoStar_card twoStarCol (fun _ => 1) d root

end Lightlike.TV
