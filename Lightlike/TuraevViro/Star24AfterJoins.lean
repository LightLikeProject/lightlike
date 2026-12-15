import Lightlike.TuraevViro.Star24AfterGlue
import Lightlike.TuraevViro.Star24BeforeOut
import Lightlike.TuraevViro.Star24AfterWords
import Lightlike.TuraevViro.Star24AfterRelabel
import Lightlike.TuraevViro.Star24AfterPhase
import Lightlike.Diagram.LongCompleteness
import Lightlike.Diagram.LongCompletenessTwisted
import Lightlike.TemperleyLieb.TwistDual
import Lightlike.TuraevViro.Hexagon
import Lightlike.TuraevViro.FreeLoop

/-!
# The 2-4 move at `0123`: the three joins, the free loop and the case identity (statements; QU2 case 0123, steps 3 to 6)

Statements, compiled to check their types. The lemmas that carry the mathematics are stated without proof; the glue is proved from them
(`star24Sum_after_eq_sum_term`, `chain_sum_eq` from the plain and twisted cores, `cyN_ne_zero`, `phase45_eq_split`, and the
case theorem `star24_0123_case`). The route (after `star24Sum_after_eq_glueBand`, which writes the after side as the closed
value of one glued band word `word45`, summed over the colours of the inner triangles `045, 145, 245, 345` and the cotree
tetrahedra `0145, 0245, 0345`):

* **(a) three joins.** A join of the cotree tetrahedron `t` along the inner triangle `f` is two applications of long
  completeness (each a channel sum of the glued word over the colour of a run with the weight `κ⁻¹`, equal to the word
  with the two end vertices replaced by a 2-cable). Case `0123`: `J1` = tetrahedron `0345` along `345`, `J2` = `0245`
  along `245`, `J3` = `0145` along `145`. The stops of `J1` and `J3` have their legs reversed (the cable passed the one
  crossed slot): `J1` uses the inverse twisted core (`X p false`), `J3` the twisted core (`X p true`), `J2` is matched
  (plain core). **All the words are concrete** (`Star24AfterWords`): `word45c` and the six stops (`stepJ1a`, ..., `stepJ3b`:
  the cut `T`, `B`, the position `p`, the legs and the run), computed by the vertex walk on `word45c`; the mirror match
  `stop = T ++ [V p x y, W p e₀] ++ B` and the static facts of the cores are decided there. The only hypothesis a step
  keeps is the walk (`JoinStep`: per channel, the closed value of the input word is that of the stop word).
* **(b) the phases.** The crossed slot's phase `phase45` equals the product of the twist eigenvalues the twisted joins
  need, times a remainder free of the joined colours (`phase45_eq_J1`, `phaseJ1_eq_J3`).
* **(c) the free loop**: the loop of the inner triangle `045`, left after `J3`, is a free loop (`loopWord_loop`,
  `join_loop`).
* **(d) P5**: the isotopy of the closed word left by the joins (`finalWord`) to the glued word of the before side
  (`wordBeforeC`; `closedVal_final_iso`, with the before-side bridge `star24Sum_before_eq_glueBand`).
* **(e) P6**: the normalisation `cyN` and the phases.
* **(f) the case theorem** `star33Sum r {0,1,2,3} 1 c = (cyN r)⁻¹ * star33Sum r {4,5} (-1) c`
  (`star24_0123_case`), assembled from (a) to (e).

The degenerate colourings (a leg of colour `0`, a channel at which the input word is not admissible) are not restricted
out of the sums: they are the lemmas `chain_zero_leg` and `chain_term_vanish`, `chain_joined_vanish`.
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

/-! ### The glued word, the colourings and the summand -/
/-- **The glued band word of the star of `45`**: `glueBand` of `tree45.toGlue`. It does not read the colouring (the kinds
and the glued slots of `toGlue` are independent of it), so the colouring at which it is evaluated is free. -/
noncomputable def word45 : BWord Lab :=
  (tree45.toGlue star45_card (fun _ => 0) (o33 (-1))).glueBand (StarTree.faceLabs star45_card)
    (StarTree.tetLabs star45_card) 2 root45

/-- The word of `toGlue` at any colouring is `word45`. -/
lemma glueBand_tree45 (C : Finset (Fin 6) → ℕ) :
    (tree45.toGlue star45_card C (o33 (-1))).glueBand (StarTree.faceLabs star45_card)
      (StarTree.tetLabs star45_card) 2 root45 = word45 := rfl

/-- **`word45` is the glued band word of the table tree `tab45`** (the kind and kid data of `tree45.toGlue` at `o33 (-1)`,
the labels `faceLab`, `slotTet` of the sorted vertices of each 4-simplex): the data of `toGlue` is the table `tab45`
(`Star24AfterWords`), up to the numbering of the nodes. **The part of the check that is not decided**: `word45c_eq_tab`
(the word of the table tree is `word45c`, generator by generator) is a kernel computation; this lemma is the identification
of `toGlue` with the table. -/
theorem word45_eq_tab : word45 = word45Tab := glueBand_tree45_eq_tab

/-- `word45` is the concrete word `word45c`. -/
theorem word45_eq_word45c : word45 = word45c := word45_eq_tab.trans word45c_eq_tab

/-- The orientations of the four 4-simplices of the star of `45` at `o33 (-1)` (the kinds of `tab45`: `inv` where the
orientation is not `1`): `-1, 1, -1, 1` for the simplices omitting `0, 1, 2, 3`. -/
theorem o33_star45 : (o33 (-1) {1, 2, 3, 4, 5}, o33 (-1) {0, 2, 3, 4, 5}, o33 (-1) {0, 1, 3, 4, 5}, o33 (-1) {0, 1, 2, 4, 5}) =
    (-1, 1, -1, 1) := by
  decide +kernel

/-- The colouring of the star of `45` with the tree tetrahedra at `0`: the boundary `c`, the inner triangles
`045, 145, 245, 345` at `a, b, d, e` and the cotree tetrahedra `0145, 0245, 0345` at `t₁, t₂, t₃`. -/
def sc45 (c : Finset (Fin 6) → ℕ) (a b d e t₁ t₂ t₃ : ℕ) : Finset (Fin 6) → ℕ :=
  star24Col c a b d e t₁ t₂ t₃ 0 0 0

/-- **The summand of the after side**, as in `star24Sum_after_eq_glueBand`: the weights of the inner triangles and of the
cotree tetrahedra, the inverse phase of the crossed slot, and the closed value of the glued word at `θ₀ = -π/r`. -/
noncomputable def star45Term (r : ℕ) (c : Finset (Fin 6) → ℕ) (a b d e t₁ t₂ t₃ : ℕ) : ℂ :=
  (tlDelta r a : ℂ) * (tlDelta r b : ℂ) * (tlDelta r d : ℂ) * (tlDelta r e : ℂ) *
    (cyTetWeight r (sc45 c a b d e t₁ t₂ t₃) {0, 1, 4, 5} : ℂ) *
    (cyTetWeight r (sc45 c a b d e t₁ t₂ t₃) {0, 2, 4, 5} : ℂ) *
    (cyTetWeight r (sc45 c a b d e t₁ t₂ t₃) {0, 3, 4, 5} : ℂ) *
    (phase45 (-(Real.pi / r)) (sc45 c a b d e t₁ t₂ t₃))⁻¹ *
    closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c a b d e t₁ t₂ t₃) word45)

/-- **The after side as a sum of `star45Term`**: the bridge `star24Sum_after_eq_glueBand`, restated with the summand and
the word `word45`. -/
theorem star24Sum_after_eq_sum_term {r : ℕ} (hr3 : 3 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hout : star45OutAdm r c) :
    star33Sum r {4, 5} (-1) c =
      ∑ t₃ ∈ range (r - 1), ∑ t₂ ∈ range (r - 1), ∑ t₁ ∈ range (r - 1),
      ∑ e ∈ range (r - 1), ∑ d ∈ range (r - 1), ∑ b ∈ range (r - 1), ∑ a ∈ range (r - 1),
        star45Term r c a b d e t₁ t₂ t₃ := by
  rw [star24Sum_after_eq_glueBand hr3 c hc hout]
  simp only [star45Term, sc45, glueBand_tree45]

/-- **The sum of seven colours in the order of the joins**: the order of the bridge (`t₃, t₂, t₁, e, d, b, a`, outermost
first) to `a, t₁, b, t₂, d, t₃, e`, so that the joins `(t₃, e)`, `(t₂, d)`, `(t₁, b)` and the loop `a` are innermost in
turn. -/
lemma sum7_reorder (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    ∑ t₃ ∈ range n, ∑ t₂ ∈ range n, ∑ t₁ ∈ range n, ∑ e ∈ range n, ∑ d ∈ range n, ∑ b ∈ range n, ∑ a ∈ range n,
        f a b d e t₁ t₂ t₃ =
      ∑ a ∈ range n, ∑ t₁ ∈ range n, ∑ b ∈ range n, ∑ t₂ ∈ range n, ∑ d ∈ range n, ∑ t₃ ∈ range n,
        ∑ e ∈ range n, f a b d e t₁ t₂ t₃ := by
  -- move each variable to the front of the remaining ones, one transposition at a time
  conv_lhs =>
    enter [2, t₃, 2, t₂, 2, t₁, 2, e, 2, d]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, t₃, 2, t₂, 2, t₁, 2, e]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, t₃, 2, t₂, 2, t₁]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, t₃, 2, t₂]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, t₃]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs =>
    enter [2, t₃]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  conv_lhs =>
    enter [2, t₃, 2, t₂, 2, e]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, t₃, 2, t₂]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, t₃]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  conv_lhs =>
    enter [2, t₃]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]

/-- The faces read by `star45OutAdm`, in the local frames of the four 4-simplices of the star of `45` (the sets `univ.erase p`
for `p ∈ {0, 1, 2, 3}`): the triangles of the four triads at the slots `0` and `1` and the tetrahedra `4` and `3` (reversed
slots `0` and `1`), none of which contains the edge `45`. -/
lemma outFaces_not_subset : ∀ p : Fin 6, p.val < 4 →
    (∀ G ∈ ({{1, 2, 4}, {2, 3, 4}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}, {0, 3, 4}, {0, 2, 3}} : Finset (Finset (Fin 5))),
      ¬ ({4, 5} : Finset (Fin 6)) ⊆ (G.map Fin.revPerm.toEmbedding).image p.succAbove) ∧
    (∀ m ∈ ({0, 1} : Finset (Fin 5)),
      ¬ ({4, 5} : Finset (Fin 6)) ⊆ ((univ : Finset (Fin 5)).erase (Fin.rev m)).image p.succAbove) := by
  decide +kernel

/-- **`star45OutAdm` reads only faces that do not contain `45`**: two colourings that agree on the faces not containing the
edge `45` have the same outer triads. -/
lemma star45OutAdm_congr_of_not_subset {r : ℕ} {col col' : Finset (Fin 6) → ℕ}
    (h : ∀ F : Finset (Fin 6), ¬ ({4, 5} : Finset (Fin 6)) ⊆ F → col F = col' F) :
    star45OutAdm r col ↔ star45OutAdm r col' := by
  have hp : ∀ s ∈ star45, ∃ p : Fin 6, p.val < 4 ∧ s = univ.erase p := by
    intro s hs
    simp only [star45, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
  have keyJ : ∀ s ∈ star45, ∀ hs : #s = 5,
      ∀ G ∈ ({{1, 2, 4}, {2, 3, 4}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}, {0, 3, 4}, {0, 2, 3}} : Finset (Finset (Fin 5))),
        revJ (vertJ col s hs) G = revJ (vertJ col' s hs) G := by
    intro s hs' hs G hG
    obtain ⟨p, hp4, rfl⟩ := hp s hs'
    rw [vertJ_univ_erase col p rfl hs, vertJ_univ_erase col' p rfl hs]
    exact h _ ((outFaces_not_subset p hp4).1 G hG)
  have keyI : ∀ s ∈ star45, ∀ hs : #s = 5, ∀ m ∈ ({0, 1} : Finset (Fin 5)),
      revI (vertI col s hs) m = revI (vertI col' s hs) m := by
    intro s hs' hs m hm
    obtain ⟨p, hp4, rfl⟩ := hp s hs'
    rw [vertI_univ_erase col p rfl hs, vertI_univ_erase col' p rfl hs]
    exact h _ ((outFaces_not_subset p hp4).2 m hm)
  unfold star45OutAdm
  refine forall₂_congr fun s hs => ?_
  have hc := star45_card s hs
  rw [keyJ s hs hc {1, 2, 4} (by decide), keyJ s hs hc {2, 3, 4} (by decide), keyJ s hs hc {1, 2, 3} (by decide),
    keyJ s hs hc {1, 3, 4} (by decide), keyJ s hs hc {0, 2, 4} (by decide), keyJ s hs hc {0, 3, 4} (by decide),
    keyJ s hs hc {0, 2, 3} (by decide), keyI s hs hc 0 (by decide), keyI s hs hc 1 (by decide)]

/-- **The vertex vanishes off an admissible triad**: if the ten triads of the coloured 4-simplex `s` are not all
admissible, its vertex (plain or conjugated) is `0`. -/
lemma cyVertexAt_eq_zero_of_not_qAdm {r : ℕ} (col : Finset (Fin 6) → ℕ) (s : Finset (Fin 6)) (h : #s = 5) (o : ℤ)
    (hn : ¬ Net15jQAdm r (vertJ col s h) (vertI col s h)) : cyVertexAt r col s o = 0 := by
  have hz : cyVertexLoc r (fun F => col (F.map (s.orderEmbOfFin h).toEmbedding))
      (fun m => col (s.erase (s.orderEmbOfFin h m))) = 0 := cyVertexLoc_eq_zero_of_not_qAdm hn
  unfold cyVertexAt
  simp only [h, ↓reduceDIte, hz, map_zero, ite_self]

/-- **The four outer triads of a 4-simplex from its ten triads**: in the reversed frame, the triads at the slots `0` and `1`
of an admissible 4-simplex. -/
lemma outClause_of_net15jQAdm {r : ℕ} {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ} (h : Net15jQAdm r J I) :
    qAdm r (revJ J {1, 2, 4}) (revJ J {2, 3, 4}) (revI I 0) ∧ qAdm r (revJ J {1, 2, 3}) (revJ J {1, 3, 4}) (revI I 0) ∧
      qAdm r (revJ J {2, 3, 4}) (revJ J {0, 2, 4}) (revI I 1) ∧ qAdm r (revJ J {0, 3, 4}) (revJ J {0, 2, 3}) (revI I 1) := by
  obtain ⟨-, b, c, -, e, f, -⟩ := net15jQAdm_rev h
  exact ⟨b, e, c, f⟩

/-- **The vanishing of the after side off the outer triads**: where `star45OutAdm r c` fails, a vertex of every term of
the star of `45` has an inadmissible triad at the slots `0` or `1` (these triads read only the boundary), so the local sum
vanishes (the statement `star24Sum_before_eq_zero_of_not_outAdm` for the after side). -/
theorem star24Sum_after_eq_zero_of_not_outAdm {r : ℕ} (c : Finset (Fin 6) → ℕ) (hout : ¬ star45OutAdm r c) :
    star33Sum r {4, 5} (-1) c = 0 := by
  rw [star24Sum_after_unfold]
  refine sum_eq_zero fun t₆ _ => sum_eq_zero fun t₅ _ => sum_eq_zero fun t₄ _ => sum_eq_zero fun t₃ _ =>
    sum_eq_zero fun t₂ _ => sum_eq_zero fun t₁ _ => sum_eq_zero fun e _ => sum_eq_zero fun d _ =>
    sum_eq_zero fun b _ => sum_eq_zero fun a _ => ?_
  have hc' : ¬ star45OutAdm r (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) := fun H =>
    hout ((star45OutAdm_congr_of_not_subset fun F hF => star24Col_of_not_subset c a b d e t₁ t₂ t₃ t₄ t₅ t₆ hF).1 H)
  unfold cyStarW
  refine mul_eq_zero_of_right _ ?_
  rw [union_compl_fin6]
  by_contra hne
  apply hc'
  intro s hs
  obtain ⟨v, hv, rfl⟩ : ∃ v ∈ ({4, 5} : Finset (Fin 6))ᶜ, s = univ.erase v := by
    simp only [star45, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
  have hne' := (prod_ne_zero_iff.1 hne) v hv
  have hN : Net15jQAdm r (vertJ (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) (univ.erase v) (star45_card _ hs))
      (vertI (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) (univ.erase v) (star45_card _ hs)) := by
    by_contra hn
    exact hne' (cyVertexAt_eq_zero_of_not_qAdm _ _ _ _ hn)
  exact outClause_of_net15jQAdm hN


/-! ### (a) A step of a join -/

/-- The channels of two legs of colours `x, y` at level `r`: the numbers `i` of arcs with `x + y - i ≤ r - 2`; the channel
colour is `x + y - 2 i`. -/
def joinChans (r x y : ℕ) : Finset ℕ := (range (min x y + 1)).filter (fun i => x + y - i ≤ r - 2)

/-- The weight of the twisted channel sum: none for the matched stop, the twist eigenvalue (`some true`) or its inverse
(`some false`) for the reversed stop. -/
noncomputable def stepWt (θ₀ : ℝ) (x y i : ℕ) : Option Bool → ℂ
  | none => 1
  | some true => twistEig (aHalf θ₀) x y i
  | some false => (twistEig (aHalf θ₀) x y i)⁻¹

/-- **A word is admissible and within the level at the colouring `ν`** (the hypothesis of the walk
`BWord.closedVal_longCompleteness_walk` on its input word). -/
def ChanOK (r : ℕ) (ν : Lab → ℕ) (w : BWord Lab) : Prop :=
  BWord.AdmFrom ν [] w ∧ BWord.BoundFrom ν (r - 2) [] w

/-- **The colouring side conditions of a stop** (`T`, `B` admissible and within the level, from the bands the stop
delivers); the static ones (the run is fresh, `B` delivers the legs, the joined word is closed) are `StepData.Static`. -/
def StopCol (r : ℕ) (ν : Lab → ℕ) (s : StepData) : Prop :=
  BWord.AdmFrom ν s.bsT s.T ∧ BWord.AdmFrom ν [] s.B ∧ BWord.BoundFrom ν (r - 2) s.bsT s.T ∧
    BWord.BoundFrom ν (r - 2) [] s.B

/-- **One step of a join**, over the family of colourings `ν i` (`i` in the sum's range `dom`): the input word `w` and the
stop `s` (concrete data: the run, the legs, the cut `T`, `B`). The only hypothesis is **`hwalk`, the walk**: at every
channel colour of the run at which the input word is admissible, the closed value of `w` is that of the stop word (it is
`Walk.closedVal_eq` of a walk, `BWord.closedVal_longCompleteness_walk`; the numeric runs are not proofs). The mirror
match `stop = T ++ [V p x y, W p e₀] ++ B` is the definition of `StepData.stop`. -/
structure JoinStep (r : ℕ) {ι : Type} (dom : ι → Prop) (ν : ι → Lab → ℕ) (w : BWord Lab) (s : StepData) : Prop where
  hwalk : ∀ i, dom i → (∀ F, ν i F ≤ r - 2) → ∀ k ∈ joinChans r (ν i s.x) (ν i s.y),
    ChanOK r (Function.update (ν i) s.e₀ (ν i s.x + ν i s.y - 2 * k)) w →
    closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update (ν i) s.e₀ (ν i s.x + ν i s.y - 2 * k)) w) =
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update (ν i) s.e₀ (ν i s.x + ν i s.y - 2 * k)) s.stop)

/-- The static facts of the six stops, decided in `Star24AfterWords`. -/
theorem chain_static (k : Fin 6) : (chainData k).Static := by
  fin_cases k
  · exact stepJ1a_static
  · exact stepJ1b_static
  · exact stepJ2a_static
  · exact stepJ2b_static
  · exact stepJ3a_static
  · exact stepJ3b_static

lemma stepJ1a_tw : stepJ1a.tw = some false := rfl
lemma stepJ1b_tw : stepJ1b.tw = some false := rfl
lemma stepJ2a_tw : stepJ2a.tw = none := rfl
lemma stepJ2b_tw : stepJ2b.tw = none := rfl
lemma stepJ3a_tw : stepJ3a.tw = some true := rfl
lemma stepJ3b_tw : stepJ3b.tw = some true := rfl

/-- **The colouring side conditions of the stops**: at a colouring within the level, with legs
of colour at least `1` and the input word admissible at some channel, `T`, `B` are admissible and within the level (the
walk keeps admissibility, and `T`, `B` are the two sides of the stop). **PROXY**: not derivable from `hwalk`; it is a fact
about the six concrete walks (an admissibility invariant of the walk rules). -/
theorem chain_stopCol (r : ℕ) (k : Fin 6) (ν : Lab → ℕ) (hlev : ∀ F, ν F ≤ r - 2) (hx : 1 ≤ ν (chainData k).x)
    (hy : 1 ≤ ν (chainData k).y)
    (hch : ∃ n ∈ joinChans r (ν (chainData k).x) (ν (chainData k).y),
      ChanOK r (Function.update ν (chainData k).e₀ (ν (chainData k).x + ν (chainData k).y - 2 * n)) (chainIn k)) :
    StopCol r ν (chainData k) := by
  sorry

/-- **Term vanishing at the channels where the input word is not admissible**: at a channel colour `c` of the run `e₀` for which the input word is not admissible (or leaves the level), both the closed
value of the input word and that of the stop word vanish (a vertex of the word has an inadmissible triad). The sums are
unchanged. **PROXY**: the vanishing of a closed band word at an inadmissible triad is not in the library. -/
theorem chain_term_vanish (r : ℕ) (k : Fin 6) (ν : Lab → ℕ) (hlev : ∀ F, ν F ≤ r - 2) (c : ℕ)
    (hc : ¬ ChanOK r (Function.update ν (chainData k).e₀ c) (chainIn k)) :
    closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update ν (chainData k).e₀ c) (chainIn k)) = 0 ∧
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update ν (chainData k).e₀ c) (chainData k).stop) = 0 := by
  sorry

/-- **The joined word vanishes when no channel is admissible**: with legs of colour at least `1` and the input word
inadmissible at every channel colour, the closed value of the joined word is `0`, the value of the (empty) channel sum. -/
theorem chain_joined_vanish (r : ℕ) (k : Fin 6) (ν : Lab → ℕ) (hlev : ∀ F, ν F ≤ r - 2) (hx : 1 ≤ ν (chainData k).x)
    (hy : 1 ≤ ν (chainData k).y)
    (hno : ∀ n ∈ joinChans r (ν (chainData k).x) (ν (chainData k).y),
      ¬ ChanOK r (Function.update ν (chainData k).e₀ (ν (chainData k).x + ν (chainData k).y - 2 * n)) (chainIn k)) :
    closedVal (BWord.eval (aHalf (-(Real.pi / r))) ν (chainData k).out) = 0 := by
  sorry

/-- **The zero-leg step** (cf. `closedVal_mid_band_Qab_zero_leg`): when a leg of
the stop has colour `0` the stop has one channel and the channel idempotent is the pair projector, so the channel sum is
the closed value of the joined word. The walk equality at the one channel is the hypothesis `hw` (an instance of
`JoinStep.hwalk`); the sum is not restricted. -/
theorem chain_zero_leg {r : ℕ} (hr : 2 ≤ r) (k : Fin 6) (ν : Lab → ℕ) (hlev : ∀ F, ν F ≤ r - 2)
    (h0 : ν (chainData k).x = 0 ∨ ν (chainData k).y = 0)
    (hw : ∀ n ∈ joinChans r (ν (chainData k).x) (ν (chainData k).y),
      ChanOK r (Function.update ν (chainData k).e₀ (ν (chainData k).x + ν (chainData k).y - 2 * n)) (chainIn k) →
      closedVal (BWord.eval (aHalf (-(Real.pi / r)))
          (Function.update ν (chainData k).e₀ (ν (chainData k).x + ν (chainData k).y - 2 * n)) (chainIn k)) =
        closedVal (BWord.eval (aHalf (-(Real.pi / r)))
          (Function.update ν (chainData k).e₀ (ν (chainData k).x + ν (chainData k).y - 2 * n)) (chainData k).stop)) :
    ∑ n ∈ joinChans r (ν (chainData k).x) (ν (chainData k).y),
        (kapRec (Lightlike.TV.qE (-(Real.pi / r))) (ν (chainData k).x) (ν (chainData k).y) n)⁻¹ *
          stepWt (-(Real.pi / r)) (ν (chainData k).x) (ν (chainData k).y) n (chainData k).tw *
          closedVal (BWord.eval (aHalf (-(Real.pi / r)))
            (Function.update ν (chainData k).e₀ (ν (chainData k).x + ν (chainData k).y - 2 * n)) (chainIn k)) =
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) ν (chainData k).out) := by
  sorry

/-- **The core at a stop**: at a colouring within the level, with legs of colour at least `1`, the static facts of the stop
and its colouring side conditions, and the walk at every channel, the weighted channel sum is the closed value of the joined
word (the plain core for a matched stop, the twisted core for `X p true`, its inverse for `X p false`). -/
theorem step_core {r : ℕ} (hr : 2 ≤ r) (ν : Lab → ℕ) (w : BWord Lab) (s : StepData) (hst : s.Static)
    (hcol : StopCol r ν s) (hx : 1 ≤ ν s.x) (hy : 1 ≤ ν s.y) (hlev : ∀ F, ν F ≤ r - 2)
    (hw : ∀ n ∈ joinChans r (ν s.x) (ν s.y),
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update ν s.e₀ (ν s.x + ν s.y - 2 * n)) w) =
        closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update ν s.e₀ (ν s.x + ν s.y - 2 * n)) s.stop)) :
    ∑ n ∈ joinChans r (ν s.x) (ν s.y),
        (kapRec (Lightlike.TV.qE (-(Real.pi / r))) (ν s.x) (ν s.y) n)⁻¹ * stepWt (-(Real.pi / r)) (ν s.x) (ν s.y) n s.tw *
          closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update ν s.e₀ (ν s.x + ν s.y - 2 * n)) w) =
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) ν s.out) := by
  obtain ⟨hfresh, hB, hm, hrv, hcl⟩ := hst
  obtain ⟨hadmT, hadmB, hbndT, hbndB⟩ := hcol
  rcases htw : s.tw with _ | d
  · obtain ⟨hpx, hpy⟩ := hm htw
    simp only [StepData.out, joinedWord, htw] at hcl
    simp only [StepData.bsT, htw] at hadmT hbndT
    have := BWord.closedVal_longCompleteness_core (Or.inr rfl) hr ν w s.stop s.T s.B hfresh hx hy (hlev _) (hlev _) hB
      hpx hpy hcl hadmT hadmB hbndT hbndB hw rfl
    simpa [stepWt, StepData.out, joinedWord, joinChans, htw] using this
  · obtain ⟨hpy, hpx⟩ := hrv (by simp [htw])
    simp only [StepData.out, joinedWord, htw] at hcl
    simp only [StepData.bsT, htw] at hadmT hbndT
    cases d
    · have := BWord.closedVal_longCompleteness_core_twisted_inv (Or.inr rfl) hr ν w s.stop s.T s.B hfresh hx hy (hlev _)
        (hlev _) hB hpy hpx hcl hadmT hadmB hbndT hbndB hw rfl
      simpa [stepWt, StepData.out, joinedWord, joinChans, htw] using this
    · have := BWord.closedVal_longCompleteness_core_twisted (Or.inr rfl) hr ν w s.stop s.T s.B hfresh hx hy (hlev _)
        (hlev _) hB hpy hpx hcl hadmT hadmB hbndT hbndB hw rfl
      simpa [stepWt, StepData.out, joinedWord, joinChans, htw] using this

/-- **A step is the core**: the channel sum of the input word with the weight `κ⁻¹` (times the twist eigenvalue, its
inverse, or nothing) is the closed value of the joined word, at every colouring of the family within the level. From the
plain core, the twisted core and its inverse (at colourings with legs `≥ 1` and an admissible channel), and the lemmas
`chain_zero_leg`, `chain_term_vanish`, `chain_joined_vanish` at the others. -/
theorem chain_sum_eq {r : ℕ} (hr : 2 ≤ r) (k : Fin 6) {ι : Type} {dom : ι → Prop} {ν : ι → Lab → ℕ}
    (js : JoinStep r dom ν (chainIn k) (chainData k)) {i : ι} (hi : dom i) (hlev : ∀ F, ν i F ≤ r - 2) :
    ∑ n ∈ joinChans r (ν i (chainData k).x) (ν i (chainData k).y),
        (kapRec (Lightlike.TV.qE (-(Real.pi / r))) (ν i (chainData k).x) (ν i (chainData k).y) n)⁻¹ *
          stepWt (-(Real.pi / r)) (ν i (chainData k).x) (ν i (chainData k).y) n (chainData k).tw *
          closedVal (BWord.eval (aHalf (-(Real.pi / r)))
            (Function.update (ν i) (chainData k).e₀ (ν i (chainData k).x + ν i (chainData k).y - 2 * n)) (chainIn k)) =
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) (ν i) (chainData k).out) := by
  have hst := chain_static k
  have hw := js.hwalk i hi hlev
  by_cases h0 : ν i (chainData k).x = 0 ∨ ν i (chainData k).y = 0
  · exact chain_zero_leg hr k (ν i) hlev h0 hw
  push Not at h0
  have hx : 1 ≤ ν i (chainData k).x := Nat.one_le_iff_ne_zero.2 h0.1
  have hy : 1 ≤ ν i (chainData k).y := Nat.one_le_iff_ne_zero.2 h0.2
  by_cases hex : ∃ n ∈ joinChans r (ν i (chainData k).x) (ν i (chainData k).y),
      ChanOK r (Function.update (ν i) (chainData k).e₀ (ν i (chainData k).x + ν i (chainData k).y - 2 * n)) (chainIn k)
  swap
  · push Not at hex
    rw [chain_joined_vanish r k (ν i) hlev hx hy hex]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [(chain_term_vanish r k (ν i) hlev _ (hex n hn)).1, mul_zero]
  have hcol := chain_stopCol r k (ν i) hlev hx hy hex
  refine step_core hr (ν i) (chainIn k) (chainData k) hst hcol hx hy hlev fun n hn => ?_
  by_cases hok : ChanOK r (Function.update (ν i) (chainData k).e₀ (ν i (chainData k).x + ν i (chainData k).y - 2 * n))
      (chainIn k)
  · exact hw n hn hok
  · have := chain_term_vanish r k (ν i) hlev _ hok
    rw [this.1, this.2]


/-! ### The colourings of the steps and the weights left by each join -/

/-- The colours of a step are all within `0, …, r - 2`. -/
def inR (r : ℕ) {n : ℕ} (i : Fin n → ℕ) : Prop := ∀ k, i k < r - 1

/-- The colourings of the steps of `J1` (`a, b, d, t₁, t₂, t₃` = `045, 145, 245, 0145, 0245, 0345`; the face `345` and the
tree tetrahedra at `0`). -/
def nuA (c : Finset (Fin 6) → ℕ) (i : Fin 6 → ℕ) : Finset (Fin 6) → ℕ := sc45 c (i 0) (i 1) (i 2) 0 (i 3) (i 4) (i 5)

/-- The colourings of the second step of `J1` and the steps of `J2` (`a, b, d, t₁, t₂`; `345` and `0345` at `0`). -/
def nuB (c : Finset (Fin 6) → ℕ) (i : Fin 5 → ℕ) : Finset (Fin 6) → ℕ := sc45 c (i 0) (i 1) (i 2) 0 (i 3) (i 4) 0

/-- The colourings of the second step of `J2` and the steps of `J3` (`a, b, t₁`; `245, 345, 0245, 0345` at `0`). -/
def nuC (c : Finset (Fin 6) → ℕ) (i : Fin 3 → ℕ) : Finset (Fin 6) → ℕ := sc45 c (i 0) (i 1) 0 0 (i 2) 0 0

/-- The colourings of the second step of `J3` (`a`; every other inner colour at `0`). -/
def nuD (c : Finset (Fin 6) → ℕ) (i : Fin 1 → ℕ) : Finset (Fin 6) → ℕ := sc45 c (i 0) 0 0 0 0 0 0

/-- **The phase left by `J1`**: the phase of the crossed slot over the two twist eigenvalues `J1` takes, `a^{…}(-1)^{…}`
with the colours `u = c(134)`, `v = c(145)`, `p₁ = c(135)`, `x = c(035)`, `x₂ = c(034)`, `y₂ = c(045)`:
`(-1)^((u + v - p₁ - x - x₂ - y₂)/2) a^((p₁' + x' + x₂' + y₂' - u' - v')/2)`, `n' = n (n + 2)`. It does not read `345` or
`0345`. -/
noncomputable def phaseJ1 (θ : ℝ) (C : Finset (Fin 6) → ℕ) : ℂ :=
  (-1 : ℂ) ^ ((((C {1, 3, 4} + C {1, 4, 5} : ℕ) : ℤ) -
      ((C {1, 3, 5} + C {0, 3, 5} + C {0, 3, 4} + C {0, 4, 5} : ℕ) : ℤ)) / 2) *
    ((aHalf θ : ℂˣ) : ℂ) ^ ((((C {1, 3, 5} * (C {1, 3, 5} + 2) + C {0, 3, 5} * (C {0, 3, 5} + 2) +
        C {0, 3, 4} * (C {0, 3, 4} + 2) + C {0, 4, 5} * (C {0, 4, 5} + 2) : ℕ) : ℤ) -
      ((C {1, 3, 4} * (C {1, 3, 4} + 2) + C {1, 4, 5} * (C {1, 4, 5} + 2) : ℕ) : ℤ)) / 2)

/-- **The phase left by `J3`**: `phaseJ1` over the two twist eigenvalues `J3` takes, a function of the boundary colours
only: `(-1)^((u + x₃ + y₄ - p₁ - x - x₂)/2) a^((p₁' + x' + x₂' - u' - x₃' - y₄')/2)` with `u = c(134)`, `p₁ = c(135)`,
`x = c(035)`, `x₂ = c(034)`, `x₃ = c(015)`, `y₄ = c(014)`. -/
noncomputable def phaseK3 (θ : ℝ) (C : Finset (Fin 6) → ℕ) : ℂ :=
  (-1 : ℂ) ^ ((((C {1, 3, 4} + C {0, 1, 5} + C {0, 1, 4} : ℕ) : ℤ) -
      ((C {1, 3, 5} + C {0, 3, 5} + C {0, 3, 4} : ℕ) : ℤ)) / 2) *
    ((aHalf θ : ℂˣ) : ℂ) ^ ((((C {1, 3, 5} * (C {1, 3, 5} + 2) + C {0, 3, 5} * (C {0, 3, 5} + 2) +
        C {0, 3, 4} * (C {0, 3, 4} + 2) : ℕ) : ℤ) -
      ((C {1, 3, 4} * (C {1, 3, 4} + 2) + C {0, 1, 5} * (C {0, 1, 5} + 2) + C {0, 1, 4} * (C {0, 1, 4} + 2) : ℕ) : ℤ)) / 2)

lemma phaseJ1_ne_zero (θ : ℝ) (C : Finset (Fin 6) → ℕ) : phaseJ1 θ C ≠ 0 := by
  unfold phaseJ1
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (Units.ne_zero _))

lemma phaseK3_ne_zero (θ : ℝ) (C : Finset (Fin 6) → ℕ) : phaseK3 θ C ≠ 0 := by
  unfold phaseK3
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (Units.ne_zero _))

/-- **After `J1`**: the weights of the other triangles and tetrahedra, the inverse phase left by `J1`, and the closed value
of the word `w` that `J1` leaves, at the colouring with `345` and `0345` gone. -/
noncomputable def afterJ1 (r : ℕ) (c : Finset (Fin 6) → ℕ) (w : BWord Lab) (a b d t₁ t₂ : ℕ) : ℂ :=
  (tlDelta r a : ℂ) * (tlDelta r b : ℂ) * (tlDelta r d : ℂ) *
    (cyTetWeight r (sc45 c a b d 0 t₁ t₂ 0) {0, 1, 4, 5} : ℂ) * (cyTetWeight r (sc45 c a b d 0 t₁ t₂ 0) {0, 2, 4, 5} : ℂ) *
    (phaseJ1 (-(Real.pi / r)) (sc45 c a b d 0 t₁ t₂ 0))⁻¹ *
    closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c a b d 0 t₁ t₂ 0) w)

/-- **After `J2`**: the weights of `a`, `b`, `0145`, the inverse phase left by `J1`, and the closed value of the word `J2`
leaves. -/
noncomputable def afterJ2 (r : ℕ) (c : Finset (Fin 6) → ℕ) (w : BWord Lab) (a b t₁ : ℕ) : ℂ :=
  (tlDelta r a : ℂ) * (tlDelta r b : ℂ) * (cyTetWeight r (sc45 c a b 0 0 t₁ 0 0) {0, 1, 4, 5} : ℂ) *
    (phaseJ1 (-(Real.pi / r)) (sc45 c a b 0 0 t₁ 0 0))⁻¹ *
    closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c a b 0 0 t₁ 0 0) w)

/-- **After `J3`**: the weight of `a`, the inverse boundary phase `phaseK3`, and the closed value of the word `J3` leaves. -/
noncomputable def afterJ3 (r : ℕ) (c : Finset (Fin 6) → ℕ) (w : BWord Lab) (a : ℕ) : ℂ :=
  (tlDelta r a : ℂ) * (phaseK3 (-(Real.pi / r)) c)⁻¹ *
    closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c a 0 0 0 0 0 0) w)

/-! ### (b) Where the twist eigenvalues go -/

/-- **The weights of a join are the bubble coefficients** (`κ⁻¹ κ⁻¹`): the triangle weight `Δ_f` times the tetrahedron weight
`Δ_t / (θ(t, f, x) θ(t, y, z))` is `κ(x, t; f)⁻¹ κ(y, z; t)⁻¹`, the weights of the first and the second step of a join, at an
admissible pair of triads, at the angles `±π/r`. -/
theorem tlDelta_mul_tetWeight_eq_kap {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {f t x y z : ℕ}
    (h₁ : qAdm r x t f) (h₂ : qAdm r y z t) :
    (tlDelta r f : ℂ) * ((tlDelta r t / (tlTheta r t f x * tlTheta r t y z) : ℝ) : ℂ) =
      (kapRec (Lightlike.TV.qE θ₀) x t ((x + t - f) / 2))⁻¹ * (kapRec (Lightlike.TV.qE θ₀) y z ((y + z - t) / 2))⁻¹ := by
  have hΘ : ∀ {a b c : ℕ}, qAdm r a b c → thetaKL (Lightlike.TV.qE θ₀) a b c = (tlTheta r a b c : ℂ) := by
    intro a b c h
    rcases hθ₀ with rfl | rfl
    · exact (thetaKL_qE_neg (Real.pi / r) a b c).symm.trans (thetaKL_root_tl h)
    · exact thetaKL_root_tl h
  have hΔ : ∀ n : ℕ, deltaKL (Lightlike.TV.qE θ₀) n = (tlDelta r n : ℂ) := by
    intro n
    rcases hθ₀ with rfl | rfl
    · exact (deltaKL_qE_neg (Real.pi / r) n).symm.trans (deltaKL_root_tl n)
    · exact deltaKL_root_tl n
  have hx := h₁
  have hy := h₂
  unfold qAdm Lightlike.Pentagon.Tri at hx hy
  have k1 : kapRec (Lightlike.TV.qE θ₀) x t ((x + t - f) / 2) = (tlTheta r x t f : ℂ) / (tlDelta r f : ℂ) := by
    have h := kapRec_root hθ₀ hr (i := (x + t - f) / 2) (a := x) (b := t) (by omega) (by omega)
      (by rwa [show x + t - 2 * ((x + t - f) / 2) = f by omega])
    rw [show x + t - 2 * ((x + t - f) / 2) = f by omega] at h
    rwa [hΘ h₁, hΔ] at h
  have k2 : kapRec (Lightlike.TV.qE θ₀) y z ((y + z - t) / 2) = (tlTheta r y z t : ℂ) / (tlDelta r t : ℂ) := by
    have h := kapRec_root hθ₀ hr (i := (y + z - t) / 2) (a := y) (b := z) (by omega) (by omega)
      (by rwa [show y + z - 2 * ((y + z - t) / 2) = t by omega])
    rw [show y + z - 2 * ((y + z - t) / 2) = t by omega] at h
    rwa [hΘ h₂, hΔ] at h
  have e1 : tlTheta r t f x = tlTheta r x t f := by
    rw [tlTheta_swap12 r f t x, tlTheta_swap23 r f x t, tlTheta_swap12 r x f t, tlTheta_swap23 r x t f]
  have e2 : tlTheta r t y z = tlTheta r y z t := by
    rw [tlTheta_swap12 r y t z, tlTheta_swap23 r y z t]
  rw [k1, k2, e1, e2, inv_div, inv_div]
  push_cast
  rw [div_mul_div_comm, mul_div_assoc]

/-- **P3a, the twist eigenvalues of `J1`** (this is where the weights `λ` go): the phase of the crossed slot is the twist
eigenvalue of the first step (legs `x = c(035)`, `y = c(0345)`, channel `c(345)`) times that of the second (legs `c(034)`,
`c(045)`, channel `c(0345)`) times `phaseJ1`, which does not read `345` or `0345`:
`phase45 = λ¹ λ² phaseJ1`. The state sum carries `phase45⁻¹`, so the twist eigenvalues enter inverted: `J1` takes the
inverse sense (`some false`). -/
theorem phase45_eq_J1 (r : ℕ) (θ : ℝ) (C : Finset (Fin 6) → ℕ) (h₁ : qAdm r (C {0, 3, 5}) (C {0, 3, 4, 5}) (C {3, 4, 5}))
    (h₂ : qAdm r (C {0, 3, 4}) (C {0, 4, 5}) (C {0, 3, 4, 5}))
    (hpar : Even (C {1, 3, 4} + C {1, 4, 5} + C {1, 3, 5} + C {3, 4, 5})) :
    phase45 θ C =
      twistEig (aHalf θ) (C {0, 3, 5}) (C {0, 3, 4, 5}) ((C {0, 3, 5} + C {0, 3, 4, 5} - C {3, 4, 5}) / 2) *
        twistEig (aHalf θ) (C {0, 3, 4}) (C {0, 4, 5}) ((C {0, 3, 4} + C {0, 4, 5} - C {0, 3, 4, 5}) / 2) *
          phaseJ1 θ C := by
  unfold qAdm Lightlike.Pentagon.Tri at h₁ h₂
  obtain ⟨⟨hp1, h11, h12, h13⟩, -⟩ := h₁
  obtain ⟨⟨hp2, h21, h22, h23⟩, -⟩ := h₂
  have hq := Nat.even_iff.1 hpar
  rw [twistEig_tri (aHalf θ) hp1 h11 h12 h13, twistEig_tri (aHalf θ) hp2 h21 h22 h23]
  unfold phase45 phaseJ1
  exact sign_pow_mul_three _ (Units.ne_zero _) (phase_sign_J1 hp1 h11 hp2 h21 hq) (phase_exp_J1 hp1 hp2 hq)

/-- **The twist eigenvalues of `J3`**: `phaseJ1 = (λ³ λ⁴)⁻¹ phaseK3`, with `λ³` the eigenvalue of the first step of `J3`
(legs `c(0145)`, `c(015)`, channel `c(145)`), `λ⁴` of the second (legs `c(045)`, `c(014)`, channel `c(0145)`). The remainder
`phaseK3` reads the boundary only, so `J3` takes the sense `some true` (the eigenvalues enter once). -/
theorem phaseJ1_eq_J3 (r : ℕ) (θ : ℝ) (C : Finset (Fin 6) → ℕ) (h₃ : qAdm r (C {0, 1, 4, 5}) (C {0, 1, 5}) (C {1, 4, 5}))
    (h₄ : qAdm r (C {0, 4, 5}) (C {0, 1, 4}) (C {0, 1, 4, 5}))
    (hpar : Even (C {1, 3, 4} + C {1, 4, 5} + C {1, 3, 5} + C {0, 3, 5} + C {0, 3, 4} + C {0, 4, 5})) :
    phaseJ1 θ C =
      (twistEig (aHalf θ) (C {0, 1, 4, 5}) (C {0, 1, 5}) ((C {0, 1, 4, 5} + C {0, 1, 5} - C {1, 4, 5}) / 2) *
        twistEig (aHalf θ) (C {0, 4, 5}) (C {0, 1, 4}) ((C {0, 4, 5} + C {0, 1, 4} - C {0, 1, 4, 5}) / 2))⁻¹ *
          phaseK3 θ C := by
  unfold qAdm Lightlike.Pentagon.Tri at h₃ h₄
  obtain ⟨⟨hp3, h31, h32, h33⟩, -⟩ := h₃
  obtain ⟨⟨hp4, h41, h42, h43⟩, -⟩ := h₄
  have hq := Nat.even_iff.1 hpar
  rw [twistEig_tri (aHalf θ) hp3 h31 h32 h33, twistEig_tri (aHalf θ) hp4 h41 h42 h43]
  unfold phaseK3 phaseJ1
  exact sign_pow_mul_inv _ (Units.ne_zero _) (phase_sign_J3 hp3 h31 hp4 h41 hq) (phase_exp_J3 hp3 hp4 hq)


/-! ### (a) The three joins -/

/-- **J1 (twisted, inverse sense, through the crossed slot)**: join the tetrahedron `0345` along the triangle `345`.
Step 1 (`stepJ1a`) sums the run `345` with legs `(035, 0345)`, step 2 (`stepJ1b`) the run `0345` with legs `(034, 045)`; both
stops reversed (the cable passed the crossed slot), both closed by `X false` (`stepJ1a_tw`, `stepJ1b_tw`). The state-sum
weights `Δ_e W(0345) phase45⁻¹` are `κ⁻¹ κ⁻¹ (λ¹ λ²)⁻¹ phaseJ1⁻¹` (`tlDelta_mul_tetWeight_eq_kap`, `phase45_eq_J1`). The
hypotheses are the two walks (`JoinStep`: the words and the cuts are concrete). -/
theorem join1 {r : ℕ} (hr3 : 3 ≤ r) {c : Finset (Fin 6) → ℕ} (hc : ∀ F, c F ≤ r - 2) (hout : star45OutAdm r c)
    (s₁ : JoinStep r (inR r) (nuA c) word45c stepJ1a) (s₂ : JoinStep r (inR r) (nuB c) stepJ1a.out stepJ1b)
    (a b d t₁ t₂ : ℕ) (ha : a < r - 1) (hb : b < r - 1) (hd : d < r - 1) (ht₁ : t₁ < r - 1) (ht₂ : t₂ < r - 1) :
    ∑ t₃ ∈ range (r - 1), ∑ e ∈ range (r - 1), star45Term r c a b d e t₁ t₂ t₃ = afterJ1 r c stepJ1b.out a b d t₁ t₂ := by
  sorry

/-- **J2 (matched, plain core)**: join the tetrahedron `0245` along the triangle `245`. Step 1 (`stepJ2a`) sums the run `245`
with legs `(025, 0245)`, step 2 (`stepJ2b`) the run `0245` with legs `(024, 045)`; both stops matched, the joined words carry
no crossing. The weights `Δ_d W(0245)` are `κ⁻¹ κ⁻¹` and `phase45` does not read `245` or `0245`. The hypotheses are the two
walks. -/
theorem join2 {r : ℕ} (hr3 : 3 ≤ r) {c : Finset (Fin 6) → ℕ} (hc : ∀ F, c F ≤ r - 2) (hout : star45OutAdm r c)
    (s₃ : JoinStep r (inR r) (nuB c) stepJ1b.out stepJ2a) (s₄ : JoinStep r (inR r) (nuC c) stepJ2a.out stepJ2b)
    (a b t₁ : ℕ) (ha : a < r - 1) (hb : b < r - 1) (ht₁ : t₁ < r - 1) :
    ∑ t₂ ∈ range (r - 1), ∑ d ∈ range (r - 1), afterJ1 r c stepJ1b.out a b d t₁ t₂ = afterJ2 r c stepJ2b.out a b t₁ := by
  sorry

/-- **J3 (twisted, through the crossed slot)**: join the tetrahedron `0145` along the triangle `145`. Step 1 (`stepJ3a`) sums
the run `145` with legs `(0145, 015)`, step 2 (`stepJ3b`) the run `0145` with legs `(045, 014)`; both stops reversed, both
closed by `X true` (`stepJ3a_tw`, `stepJ3b_tw`). The remaining weights `Δ_b W(0145) phaseJ1⁻¹` are
`κ⁻¹ κ⁻¹ λ³ λ⁴ phaseK3⁻¹` (`phaseJ1_eq_J3`). The leg `045` of step 2 is the cable that closes on itself: the loop of
`join_loop`. The hypotheses are the two walks. -/
theorem join3 {r : ℕ} (hr3 : 3 ≤ r) {c : Finset (Fin 6) → ℕ} (hc : ∀ F, c F ≤ r - 2) (hout : star45OutAdm r c)
    (s₅ : JoinStep r (inR r) (nuC c) stepJ2b.out stepJ3a) (s₆ : JoinStep r (inR r) (nuD c) stepJ3a.out stepJ3b)
    (a : ℕ) (ha : a < r - 1) :
    ∑ t₁ ∈ range (r - 1), ∑ b ∈ range (r - 1), afterJ2 r c stepJ2b.out a b t₁ = afterJ3 r c stepJ3b.out a := by
  sorry

/-! ### (c) The loop of `045` left by `J3` -/

/-- **The `045` loop of `J3`**: if the word `w` that `J3` leaves has the loop of the colour of `045` through a projector
free (`hloop`: its closed value at the colour `a` is `Δ_a` times that of the word `w'` without the loop), the sum over
`a` with the weight `Δ_a` is `N` times the word without the loop (`sum_tlDelta_mul_closedVal_of_loop`). -/
theorem join_loop {r : ℕ} (hr : 2 ≤ r) (c : Finset (Fin 6) → ℕ) (w w' : BWord Lab)
    (hloop : ∀ a ∈ range (r - 1),
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update (sc45 c 0 0 0 0 0 0 0) {0, 4, 5} a) w) =
        (tlDelta r a : ℂ) * closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c 0 0 0 0 0 0 0) w')) :
    ∑ a ∈ range (r - 1), afterJ3 r c w a =
      (cyN r : ℂ) * (phaseK3 (-(Real.pi / r)) c)⁻¹ *
        closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c 0 0 0 0 0 0 0) w') := by
  sorry

/-- **The loop of `045` in the word `J3` leaves is free** (the hypothesis `hloop` of `join_loop` at the concrete words):
the closed component of the cups of `045` in `loopWord` (3 projectors, 37 non-crossing generators) crosses the rest of the
word 108 times (54 over, 54 under) and itself 18 times; `finalWord` is `loopWord` with that component and its crossings
deleted. The statement is that the isotopy lifting the loop off the rest of the word exists: it is a planar isotopy of the
word (opposite crossings cancelling in pairs, framing of the self-crossings), not a definitional fact. **PROXY**: not
checked beyond the closedness of `finalWord` and the signed crossing count. -/
theorem loopWord_loop (r : ℕ) (c : Finset (Fin 6) → ℕ) :
    ∀ a ∈ range (r - 1),
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update (sc45 c 0 0 0 0 0 0 0) {0, 4, 5} a) loopWord) =
        (tlDelta r a : ℂ) * closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c 0 0 0 0 0 0 0) finalWord) := by
  sorry

/-- **The six steps, as hypotheses: the walks.** Everything else (the words, the cuts, the legs, the senses, the loop and
the word without it) is concrete: the structure has no free word or cut, so it is not vacuous by type; each field is a
statement about the closed values of two fixed words at every colouring of the family within the level.
**Satisfiability is not proved and not computed here** (the walk equality of a step at one colouring is a numeric
identity of two closed band words; the frozen numeric runs covered the first step of `J1` at `r = 4` on the words of
the other orientation frame, not these words): `JoinChain` is the one place where the case theorem still assumes the
walks. -/
structure JoinChain (r : ℕ) (c : Finset (Fin 6) → ℕ) : Prop where
  s₁ : JoinStep r (inR r) (nuA c) word45c stepJ1a
  s₂ : JoinStep r (inR r) (nuB c) stepJ1a.out stepJ1b
  s₃ : JoinStep r (inR r) (nuB c) stepJ1b.out stepJ2a
  s₄ : JoinStep r (inR r) (nuC c) stepJ2a.out stepJ2b
  s₅ : JoinStep r (inR r) (nuC c) stepJ2b.out stepJ3a
  s₆ : JoinStep r (inR r) (nuD c) stepJ3a.out stepJ3b

/-! ### (d) P5: the before side's glued word, and the isotopy -/

/-- The star of the tetrahedron `0123` in `Δ⁵`: the 4-simplices `01234`, `01235`. -/
def star0123 : Finset (Finset (Fin 6)) := {{0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}}

lemma star0123_card : ∀ s ∈ star0123, #s = 5 := by decide

/-- The star tree of `0123`: root `01234`, child `01235`. -/
def tree0123 : StarTree star0123 where
  root := {0, 1, 2, 3, 4}
  parent _ := {0, 1, 2, 3, 4}
  rank s := if s = {0, 1, 2, 3, 4} then 0 else 1
  root_mem := by decide
  parent_mem := by decide
  parent_tet := by decide
  rank_lt := by decide

/-- The node of the root `01234`. -/
noncomputable def root0123 : Fin #star0123 := star0123.equivFin ⟨{0, 1, 2, 3, 4}, by decide⟩

/-- **The glued band word of the before side**: `glueBand` of `tree0123.toGlue` at the orientation `o33 1`. The tetrahedron
`0123` is the one glued slot (slot `0` in both 4-simplices, uncrossed); its colour is summed inside the word. -/
noncomputable def wordBefore : BWord Lab :=
  (tree0123.toGlue star0123_card (fun _ => 0) (o33 1)).glueBand (StarTree.faceLabs star0123_card)
    (StarTree.tetLabs star0123_card) 2 root0123

/-! #### The star of `0123` -/

/-- Each row of `vertsBefore` is strictly increasing. -/
lemma vertsBefore_strictMono (n : Fin 2) : StrictMono (vertsBefore n) := by
  have h : ∀ n : Fin 2, ∀ a b : Fin 5, a < b → vertsBefore n a < vertsBefore n b := by decide +kernel
  exact fun a b hab => h n a b hab

/-- The 4-simplex of each row of `vertsBefore` is in the star of `0123`. -/
lemma vertsBefore_mem (n : Fin 2) : Finset.univ.image (vertsBefore n) ∈ star0123 := by
  have h : ∀ n : Fin 2, Finset.univ.image (vertsBefore n) ∈ star0123 := by decide +kernel
  exact h n

/-- **The node of the table tree `tabBefore` in the numbering of `star0123`.** -/
noncomputable def num0123 : Fin 2 → Fin #star0123 := starNum vertsBefore vertsBefore_mem

/-- The 4-simplex of the node `num0123 n` is the one with the sorted vertices `vertsBefore n`. -/
lemma starNode_num0123 (n : Fin 2) : starNode star0123 (num0123 n) = Finset.univ.image (vertsBefore n) :=
  starNode_starNum vertsBefore vertsBefore_mem n

/-- The numbering `num0123` of the two 4-simplices of the star is injective. -/
lemma num0123_injective : Function.Injective num0123 := by
  intro a b h
  have h' := congrArg (starNode star0123) h
  rw [starNode_num0123, starNode_num0123] at h'
  have key : ∀ a b : Fin 2, Finset.univ.image (vertsBefore a) = Finset.univ.image (vertsBefore b) → a = b := by
    decide +kernel
  exact key a b h'

/-- The root `01234` of the numbering is the node `0` of the table. -/
lemma root0123_eq_num0123 : root0123 = num0123 0 :=
  starNode_injective star0123 (by
    have : starNode star0123 root0123 = {0, 1, 2, 3, 4} := by simp [starNode, root0123]
    rw [this, starNode_num0123]; decide +kernel)

/-- The tetrahedron of a slot of a numbered node is the table one. -/
lemma slotTet_num0123 (n : Fin 2) (m : Fin 5) :
    slotTet (starNode star0123 (num0123 n)) (star0123_card _ (starNode_mem _ (num0123 n))) m = tetT vertsBefore n m :=
  congrFun (tetLabs_starNum star0123_card vertsBefore vertsBefore_mem vertsBefore_strictMono n) m

/-- Every node of the star of `0123` is `01234` or `01235`. -/
lemma node_cases0123 (n : Fin #star0123) :
    starNode star0123 n = {0, 1, 2, 3, 4} ∨ starNode star0123 n = {0, 1, 2, 3, 5} := by
  have h := starNode_mem star0123 n
  simp only [star0123, Finset.mem_insert, Finset.mem_singleton] at h
  exact h

/-- The depth of the root of `tree0123` is `0`. -/
lemma depth0123_root : tree0123.depth {0, 1, 2, 3, 4} = 0 := by
  rw [StarTree.depth]
  simp [tree0123]

/-- The child `01235` of `tree0123` is at depth `1`. -/
lemma depth0123_child : tree0123.depth {0, 1, 2, 3, 5} = 1 := by
  rw [tree0123.depth_of_ne_root (by decide) (by decide)]
  show tree0123.depth {0, 1, 2, 3, 4} + 1 = 1
  rw [depth0123_root]

/-- **The kinds of `tree0123.toGlue` are the kinds of the table `tabBefore`.** -/
lemma kind0123 (n : Fin 2) :
    (tree0123.toGlue star0123_card (fun _ => 0) (o33 1)).kind (num0123 n) = tabBefore.kind n := by
  have hn : n = 0 ∨ n = 1 := by revert n; decide
  have e0 : Finset.univ.image (vertsBefore 0) = {0, 1, 2, 3, 4} := by decide +kernel
  have e1 : Finset.univ.image (vertsBefore 1) = {0, 1, 2, 3, 5} := by decide +kernel
  have o : (o33 1 {0, 1, 2, 3, 4}, o33 1 {0, 1, 2, 3, 5}) = (-1, 1) := by decide +kernel
  simp only [Prod.mk.injEq] at o
  obtain ⟨o0, o1⟩ := o
  simp only [StarTree.toGlue, starNode_num0123]
  rcases hn with rfl | rfl
  · rw [e0, depth0123_root, o0]
    try rfl
  · rw [e1, depth0123_child, o1]
    try rfl

/-- The children of the numbered nodes of `tree0123`, in the table. -/
lemma isKid0123 (n : Fin 2) (m : Fin 5) (c : Fin #star0123) :
    tree0123.IsKid star0123_card (num0123 n) m c ↔
      (starNode star0123 c ≠ {0, 1, 2, 3, 4} ∧ {0, 1, 2, 3, 4} = Finset.univ.image (vertsBefore n) ∧
        starNode star0123 c ∩ Finset.univ.image (vertsBefore n) = tetT vertsBefore n m) := by
  unfold StarTree.IsKid
  rw [slotTet_num0123 n m, starNode_num0123 n]
  rfl

/-- **The glued children of `tree0123.toGlue` are those of the table `tabBefore`** (up to the numbering of the nodes). -/
lemma kid0123 (n : Fin 2) (m : Fin 5) :
    (tree0123.toGlue star0123_card (fun _ => 0) (o33 1)).kid (num0123 n) m =
      (tabBefore.kid n m).map fun p => (num0123 p.1, p.2.1, p.2.2.1, p.2.2.2) := by
  by_cases hnm : n = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := hnm
    have hk : tree0123.IsKid star0123_card (num0123 0) 0 (num0123 1) := by
      rw [isKid0123, starNode_num0123]; decide +kernel
    refine (tree0123.toGlue_kid_some star0123_card _ _ (m' := 0) hk ?_ ?_).trans rfl
    · intro c' hc'
      rw [isKid0123] at hc'
      have key : ∀ s ∈ star0123, (s ≠ {0, 1, 2, 3, 4} ∧ {0, 1, 2, 3, 4} = Finset.univ.image (vertsBefore 0) ∧
          s ∩ Finset.univ.image (vertsBefore 0) = tetT vertsBefore 0 0) → s = Finset.univ.image (vertsBefore 1) := by
        decide +kernel
      apply starNode_injective star0123
      rw [starNode_num0123]
      exact key _ (starNode_mem _ c') hc'
    · rw [slotTet_num0123, slotTet_num0123]
      decide +kernel
  · refine (tree0123.toGlue_kid_none star0123_card _ _ ?_).trans ?_
    · rintro ⟨c, hc⟩
      rw [isKid0123] at hc
      have key : ∀ (n : Fin 2) (m : Fin 5) (s : Finset (Fin 6)), s ∈ star0123 → ¬ (n = 0 ∧ m = 0) →
          ¬ (s ≠ {0, 1, 2, 3, 4} ∧ {0, 1, 2, 3, 4} = Finset.univ.image (vertsBefore n) ∧
            s ∩ Finset.univ.image (vertsBefore n) = tetT vertsBefore n m) := by decide +kernel
      exact key n m _ (starNode_mem _ c) hnm hc
    · have key : ∀ n : Fin 2, ∀ m : Fin 5, ¬ (n = 0 ∧ m = 0) → tabBefore.kid n m = none := by decide +kernel
      simp only [key n m hnm, Option.map_none]

/-- **`wordBefore` is the glued band word of the table tree `tabBefore`** (the data of `tree0123.toGlue` at `o33 1`):
the identification of `toGlue` with the table, as `word45_eq_tab`; the word of the table tree is `wordBeforeC`
(`wordBeforeC_eq_tab`, a kernel computation). -/
theorem wordBefore_eq_tab : wordBefore = wordBeforeTab := by
  unfold wordBefore wordBeforeTab
  have h := GlueTree.glueBand_relabel (tree0123.toGlue star0123_card (fun _ => 0) (o33 1)) tabBefore
    (StarTree.faceLabs star0123_card) (labT vertsBefore) (StarTree.tetLabs star0123_card) (tetT vertsBefore) num0123
    kind0123 (faceLabs_starNum star0123_card vertsBefore vertsBefore_mem vertsBefore_strictMono)
    (fun n m => congrFun (tetLabs_starNum star0123_card vertsBefore vertsBefore_mem vertsBefore_strictMono n) m)
    kid0123 2 0
  rw [root0123_eq_num0123]
  exact h

/-- `wordBefore` is the concrete word `wordBeforeC`. -/
theorem wordBefore_eq_wordBeforeC : wordBefore = wordBeforeC := wordBefore_eq_tab.trans wordBeforeC_eq_tab

/-- The orientations of the two 4-simplices of the star of `0123` at `o33 1` (the kinds of `tabBefore`): `-1` for `01234`
(the root, inverse crossings) and `1` for `01235`. -/
theorem o33_star0123 : (o33 1 {0, 1, 2, 3, 4}, o33 1 {0, 1, 2, 3, 5}) = (-1, 1) := by
  decide +kernel

/-- **The before side as a glued band word** (new: the before-side analogue of `star24Sum_after_eq_glueBand`; not on the
route list): the local sum of the star of `0123` is the closed value of `wordBefore` at `θ₀ = -π/r`. The glued slot is
uncrossed, so there is no phase. `hout` is assumed as in the after bridge (the vanishing case is
`star24Sum_before_eq_zero_of_not_outAdm`). -/
theorem star24Sum_before_eq_glueBand {r : ℕ} (hr3 : 3 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hout : star45OutAdm r c) :
    star33Sum r {0, 1, 2, 3} 1 c =
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) c wordBefore) := by
  sorry

/-- **P5, the isotopy of the closed words**: the word left by the three joins and the loop (`finalWord`, concrete) and the
glued word of the before side (`wordBeforeC`, concrete) have the same closed value up to `phaseK3`, a function of the
boundary colours. The statement is what the case identity forces once the joins and the weights are fixed (**PROXY**: it is
not computed anywhere). Both words are literal lists (`Star24AfterWords`), so the statement is about two fixed words: it
does not follow from the identity it serves. The library has no isotopy relation on band words: the proof is a planar
isotopy of the cables the joins laid (crossings of opposite sense cancelling in pairs) plus the framing of the curls it
leaves. -/
theorem closedVal_final_iso {r : ℕ} (hr3 : 3 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hout : star45OutAdm r c) :
    closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c 0 0 0 0 0 0 0) finalWord) =
      phaseK3 (-(Real.pi / r)) c * closedVal (BWord.eval (aHalf (-(Real.pi / r))) c wordBeforeC) := by
  sorry


/-! ### (e) P6: the normalisation -/

/-- The normalisation `N = cyN r` is nonzero. -/
lemma cyN_ne_zero {r : ℕ} (hr : 2 ≤ r) : (cyN r : ℂ) ≠ 0 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hs : 0 < Real.sin (Real.pi / r) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hr') (by
      rw [div_lt_iff₀ hr']
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left (by exact_mod_cast hr : (2 : ℝ) ≤ r) Real.pi_pos.le])
  have : cyN r ≠ 0 := by
    unfold cyN
    exact div_ne_zero hr'.ne' (mul_ne_zero two_ne_zero (pow_ne_zero 2 hs.ne'))
  exact_mod_cast this

/-- **The exponent of the phases** (the generator's `a_s` of case `0123`, to be compared with `case_numbers.py`): the
phase of the crossed slot splits into the twist eigenvalues of the three twisted joins and the boundary phase `phaseK3`,
`phase45 = λ¹ λ² (λ³ λ⁴)⁻¹ phaseK3`. From `phase45_eq_J1` and `phaseJ1_eq_J3`. -/
theorem phase45_eq_split (r : ℕ) (θ : ℝ) (C : Finset (Fin 6) → ℕ) (h₁ : qAdm r (C {0, 3, 5}) (C {0, 3, 4, 5}) (C {3, 4, 5}))
    (h₂ : qAdm r (C {0, 3, 4}) (C {0, 4, 5}) (C {0, 3, 4, 5}))
    (h₃ : qAdm r (C {0, 1, 4, 5}) (C {0, 1, 5}) (C {1, 4, 5})) (h₄ : qAdm r (C {0, 4, 5}) (C {0, 1, 4}) (C {0, 1, 4, 5}))
    (hpar : Even (C {1, 3, 4} + C {1, 4, 5} + C {1, 3, 5} + C {3, 4, 5}))
    (hpar' : Even (C {1, 3, 4} + C {1, 4, 5} + C {1, 3, 5} + C {0, 3, 5} + C {0, 3, 4} + C {0, 4, 5})) :
    phase45 θ C =
      twistEig (aHalf θ) (C {0, 3, 5}) (C {0, 3, 4, 5}) ((C {0, 3, 5} + C {0, 3, 4, 5} - C {3, 4, 5}) / 2) *
        twistEig (aHalf θ) (C {0, 3, 4}) (C {0, 4, 5}) ((C {0, 3, 4} + C {0, 4, 5} - C {0, 3, 4, 5}) / 2) *
        (twistEig (aHalf θ) (C {0, 1, 4, 5}) (C {0, 1, 5}) ((C {0, 1, 4, 5} + C {0, 1, 5} - C {1, 4, 5}) / 2) *
          twistEig (aHalf θ) (C {0, 4, 5}) (C {0, 1, 4}) ((C {0, 4, 5} + C {0, 1, 4} - C {0, 1, 4, 5}) / 2))⁻¹ *
        phaseK3 θ C := by
  rw [phase45_eq_J1 r θ C h₁ h₂ hpar, phaseJ1_eq_J3 r θ C h₃ h₄ hpar']
  ring

/-! ### (f) The case theorem -/

/-- **The 2-4 move at `0123`**, every colouring `c` within the level, `r ≥ 3`, at the angle `-π/r` of the library's case
statements: the before side is `(cyN r)⁻¹` times the after side. Assembled from the bridge, the three joins, the loop, the
isotopy (P5) and the normalisation (P6). The hypothesis `ch : JoinChain r c` carries the six walks (`hwalk` of each step); the words, the
loop and the word without it are concrete. Where `star45OutAdm r c` fails both sides
vanish. -/
theorem star24_0123_case {r : ℕ} (hr3 : 3 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2) (ch : JoinChain r c) :
    star33Sum r {0, 1, 2, 3} 1 c = (cyN r : ℂ)⁻¹ * star33Sum r {4, 5} (-1) c := by
  by_cases hout : star45OutAdm r c
  · have hafter : star33Sum r {4, 5} (-1) c =
        (cyN r : ℂ) * (phaseK3 (-(Real.pi / r)) c)⁻¹ *
          closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c 0 0 0 0 0 0 0) finalWord) := by
      rw [star24Sum_after_eq_sum_term hr3 c hc hout, sum7_reorder (r - 1) (star45Term r c)]
      calc _ = ∑ a ∈ range (r - 1), ∑ t₁ ∈ range (r - 1), ∑ b ∈ range (r - 1), ∑ t₂ ∈ range (r - 1),
            ∑ d ∈ range (r - 1), afterJ1 r c stepJ1b.out a b d t₁ t₂ := by
            refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun t₁ h₁ =>
              Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun t₂ h₂ =>
              Finset.sum_congr rfl fun d hd => ?_
            exact join1 hr3 hc hout ch.s₁ ch.s₂ a b d t₁ t₂ (mem_range.1 ha) (mem_range.1 hb) (mem_range.1 hd)
              (mem_range.1 h₁) (mem_range.1 h₂)
        _ = ∑ a ∈ range (r - 1), ∑ t₁ ∈ range (r - 1), ∑ b ∈ range (r - 1), afterJ2 r c stepJ2b.out a b t₁ := by
            refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun t₁ h₁ =>
              Finset.sum_congr rfl fun b hb => ?_
            exact join2 hr3 hc hout ch.s₃ ch.s₄ a b t₁ (mem_range.1 ha) (mem_range.1 hb) (mem_range.1 h₁)
        _ = ∑ a ∈ range (r - 1), afterJ3 r c stepJ3b.out a := by
            refine Finset.sum_congr rfl fun a ha => ?_
            exact join3 hr3 hc hout ch.s₅ ch.s₆ a (mem_range.1 ha)
        _ = _ := join_loop (by omega) c loopWord finalWord (loopWord_loop r c)
    rw [hafter, closedVal_final_iso hr3 c hc hout, star24Sum_before_eq_glueBand hr3 c hc hout,
      wordBefore_eq_wordBeforeC]
    have h1 : (cyN r : ℂ) ≠ 0 := cyN_ne_zero (by omega)
    have h2 := phaseK3_ne_zero (-(Real.pi / r)) c
    field_simp
  · rw [star24Sum_before_eq_zero_of_not_outAdm c hout, star24Sum_after_eq_zero_of_not_outAdm c hout, mul_zero]

end Lightlike.TV
