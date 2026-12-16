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
import Lightlike.TuraevViro.Star24AfterChan
import Lightlike.TuraevViro.Star24AfterChanQAdm

/-!
# The 2-4 move at `0123`: the three joins, the free loop and the case identity (statements; QU2 case 0123, steps 3 to 6)

Statements, compiled to check their types. The lemmas that carry the mathematics are stated without proof; the glue is proved from them
(`star24Sum_after_eq_sum_term`, `chain_sum_eq_supp` from the plain and twisted cores, `cyN_ne_zero`, `phase45_eq_split`, and the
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
out of the sums: a leg of colour `0` is `chain_zero_leg`; off the source support `Supp45` (no colouring of the tree
tetrahedra `1245, 1345, 2345`, which are summed inside the glued word, makes the star admissible) the words vanish:
`word45c_closedVal_eq_zero_off_support` (V1, proved from `star45_core`) for the input word, and the hypotheses `hin`,
`hout` of `chain_sum_eq_supp` for the words of the later steps (**V2, the open claim**). On the support every channel is
admissible (`chainIn_chanOK_of_qAdm`, the hypothesis `hH`).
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


lemma tlDelta_ne_zero_of_le {r n : ℕ} (hr : 2 ≤ r) (hn : n ≤ r - 2) : (tlDelta r n : ℂ) ≠ 0 := by
  unfold tlDelta
  push_cast
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Complex.ofReal_ne_zero.mpr (qnum_pos hr (by omega) (by omega)).ne')

/-- **The source support of the star of `45`** at the inner colours `a, b, d, e` (triangles `045, 145, 245, 345`) and
`t₁, t₂, t₃` (cotree tetrahedra `0145, 0245, 0345`): some colours `t₄, t₅, t₆ ≤ r - 2` of the tree tetrahedra
`1245, 1345, 2345` make the four 4-simplices of the star admissible within the level. -/
def Supp45 (r : ℕ) (c : Finset (Fin 6) → ℕ) (a b d e t₁ t₂ t₃ : ℕ) : Prop :=
  ∃ t₄ t₅ t₆ : ℕ, t₄ ≤ r - 2 ∧ t₅ ≤ r - 2 ∧ t₆ ≤ r - 2 ∧
    ∀ s (hs : s ∈ star45), Net15jQAdm r (vertJ (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) s (star45_card s hs))
      (vertI (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) s (star45_card s hs))

/-- **The glued word of the star of `45` vanishes off the source support** (V1): with the outer triads admissible, the
inner colours within the level and the three cotree weights nonzero, if no colouring of the tree tetrahedra makes the four
4-simplices admissible, the closed value of `word45c` is `0`. From `star45_core`: the sum over the tree colours of the star
weight is `0` (a vertex of each term is off `qAdm`), and the other factors of the right side are nonzero. -/
theorem word45c_closedVal_eq_zero_off_support {r : ℕ} (hr3 : 3 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hout : star45OutAdm r c) {a b d e t₁ t₂ t₃ : ℕ} (ha : a ≤ r - 2) (hb : b ≤ r - 2) (hd : d ≤ r - 2) (he : e ≤ r - 2)
    (ht₁ : t₁ ≤ r - 2) (ht₂ : t₂ ≤ r - 2) (ht₃ : t₃ ≤ r - 2)
    (hW₁ : cyTetWeight r (sc45 c a b d e t₁ t₂ t₃) {0, 1, 4, 5} ≠ 0)
    (hW₂ : cyTetWeight r (sc45 c a b d e t₁ t₂ t₃) {0, 2, 4, 5} ≠ 0)
    (hW₃ : cyTetWeight r (sc45 c a b d e t₁ t₂ t₃) {0, 3, 4, 5} ≠ 0)
    (hS : ¬ Supp45 r c a b d e t₁ t₂ t₃) :
    closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c a b d e t₁ t₂ t₃) word45c) = 0 := by
  have hr : 2 ≤ r := by omega
  have key := star45_core hr3 c hc hout a b d e t₁ t₂ t₃ ha hb hd he ht₁ ht₂ ht₃
  have hL : ∑ t₆ ∈ range (r - 1), ∑ t₅ ∈ range (r - 1), ∑ t₄ ∈ range (r - 1),
      cyStarW r {4, 5} {4, 5}ᶜ (o33 (-1)) (star24Col c a b d e t₁ t₂ t₃ t₄ t₅ t₆) = 0 := by
    refine sum_eq_zero fun t₆ h₆ => sum_eq_zero fun t₅ h₅ => sum_eq_zero fun t₄ h₄ => ?_
    simp only [mem_range] at h₆ h₅ h₄
    unfold cyStarW
    refine mul_eq_zero_of_right _ ?_
    rw [union_compl_fin6]
    by_contra hne
    apply hS
    refine ⟨t₄, t₅, t₆, by omega, by omega, by omega, fun s hs => ?_⟩
    obtain ⟨v, hv, rfl⟩ : ∃ v ∈ ({4, 5} : Finset (Fin 6))ᶜ, s = univ.erase v := by
      simp only [star45, mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨3, by decide, by decide⟩
    have hne' := (prod_ne_zero_iff.1 hne) v hv
    by_contra hn
    exact hne' (cyVertexAt_eq_zero_of_not_qAdm _ _ _ _ hn)
  rw [hL, glueBand_tree45, word45_eq_word45c] at key
  have hP : (phase45 (-(Real.pi / r)) (star24Col c a b d e t₁ t₂ t₃ 0 0 0))⁻¹ ≠ 0 :=
    inv_ne_zero (phase45_ne_zero _ _)
  have h₁ : (cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 1, 4, 5} : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hW₁
  have h₂ : (cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 2, 4, 5} : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hW₂
  have h₃ : (cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 3, 4, 5} : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hW₃
  have hpre := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (tlDelta_ne_zero_of_le hr ha) (tlDelta_ne_zero_of_le hr hb)) (tlDelta_ne_zero_of_le hr hd))
    (tlDelta_ne_zero_of_le hr he)) h₁) h₂) h₃) hP
  exact (mul_eq_zero.mp key.symm).resolve_left hpre

/-! ### (a) A step of a join -/

/-- The weight of the twisted channel sum: none for the matched stop, the twist eigenvalue (`some true`) or its inverse
(`some false`) for the reversed stop. -/
noncomputable def stepWt (θ₀ : ℝ) (x y i : ℕ) : Option Bool → ℂ
  | none => 1
  | some true => twistEig (aHalf θ₀) x y i
  | some false => (twistEig (aHalf θ₀) x y i)⁻¹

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

/-! ### The colour conditions of a band word, as a list -/

/-- **A colour condition of a generator**: two bands of equal colour (a cap), or a triad `a; x, y` with
`ν a + 2 f = ν x + ν y`, `f ≤ ν x, ν y` (a vertex). -/
inductive Cond where
  /-- the colours of two labels are equal -/
  | eq (a b : Lab)
  /-- a triad: `ν a + 2 f = ν x + ν y` for some `f ≤ ν x, ν y` -/
  | tri (a x y : Lab)
  deriving DecidableEq

/-- The condition holds at the colouring `ν`. -/
def Cond.OK (ν : Lab → ℕ) : Cond → Prop
  | .eq a b => ν a = ν b
  | .tri a x y => ∃ f, f ≤ ν x ∧ f ≤ ν y ∧ ν a + 2 * f = ν x + ν y

/-- The labels a condition names. -/
def Cond.labels : Cond → List Lab
  | .eq a b => [a, b]
  | .tri a x y => [a, x, y]

/-- A condition that holds at every colouring: a cap of two bands with the same label. -/
def Cond.Triv : Cond → Prop
  | .eq a b => a = b
  | .tri _ _ _ => False

instance (c : Cond) : Decidable (Cond.Triv c) := by
  cases c <;> simp only [Cond.Triv] <;> infer_instance

/-- A trivial condition holds at every colouring. -/
lemma Cond.OK_of_triv {ν : Lab → ℕ} {c : Cond} (h : Cond.Triv c) : Cond.OK ν c := by
  cases c with
  | eq a b => simp only [Cond.Triv] at h; subst h; rfl
  | tri a x y => exact h.elim

/-- **Two conditions are the same condition up to the order of the labels** (a triad is symmetric in its three labels). -/
def Cond.Equiv : Cond → Cond → Prop
  | .eq a b, .eq a' b' => (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')
  | .tri a x y, .tri a' x' y' =>
    (a = a' ∧ x = x' ∧ y = y') ∨ (a = a' ∧ x = y' ∧ y = x') ∨ (a = x' ∧ x = a' ∧ y = y') ∨
      (a = x' ∧ x = y' ∧ y = a') ∨ (a = y' ∧ x = a' ∧ y = x') ∨ (a = y' ∧ x = x' ∧ y = a')
  | _, _ => False

instance (c c' : Cond) : Decidable (Cond.Equiv c c') := by
  cases c <;> cases c' <;> simp only [Cond.Equiv] <;> infer_instance

/-- A triad is symmetric: `ν a + 2 f = ν x + ν y` with `f ≤ ν x, ν y` says that `ν a, ν x, ν y` have even sum and obey the
triangle inequalities. -/
lemma tri_ok_iff (ν : Lab → ℕ) (a x y : Lab) :
    Cond.OK ν (.tri a x y) ↔ ((ν a + ν x + ν y) % 2 = 0 ∧ ν a ≤ ν x + ν y ∧ ν x ≤ ν a + ν y ∧ ν y ≤ ν a + ν x) := by
  unfold Cond.OK
  constructor
  · rintro ⟨f, h1, h2, h3⟩
    omega
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨(ν x + ν y - ν a) / 2, by omega, by omega, by omega⟩

/-- A condition holds when an equivalent condition does. -/
lemma Cond.OK_of_equiv {ν : Lab → ℕ} {c c' : Cond} (h : Cond.Equiv c c') (hc : Cond.OK ν c') : Cond.OK ν c := by
  cases c <;> cases c' <;> simp only [Cond.Equiv] at h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc
    · exact hc.symm
  · rw [tri_ok_iff] at hc ⊢
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      omega

/-- The colouring of a label a condition does not name does not matter. -/
lemma Cond.OK_update {ν : Lab → ℕ} {e : Lab} (n : ℕ) {c : Cond} (h : e ∉ c.labels) :
    Cond.OK (Function.update ν e n) c ↔ Cond.OK ν c := by
  cases c with
  | eq a b =>
    simp only [Cond.labels, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [Cond.OK, Function.update_of_ne (Ne.symm h.1), Function.update_of_ne (Ne.symm h.2)]
  | tri a x y =>
    simp only [Cond.labels, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [Cond.OK, Function.update_of_ne (Ne.symm h.1), Function.update_of_ne (Ne.symm h.2.1),
      Function.update_of_ne (Ne.symm h.2.2)]

/-- **The condition of a generator** at the bands it acts on. -/
def genCond (g : BGenB Lab) (bs : List Lab) : Option Cond :=
  match g with
  | .cap i => some (.eq (bs.getD i default) (bs.getD (i + 1) default))
  | .V i x y => some (.tri (bs.getD i default) x y)
  | .W i e => some (.tri e (bs.getD i default) (bs.getD (i + 1) default))
  | _ => none

/-- A generator is admissible exactly when its condition holds. -/
lemma genCond_adm (ν : Lab → ℕ) (g : BGenB Lab) (bs : List Lab) :
    g.Adm ν bs ↔ ∀ c, genCond g bs = some c → Cond.OK ν c := by
  cases g <;> simp [genCond, BGenB.Adm, Cond.OK]

/-- **The conditions of the generators of a word** run from the bands `bs`. -/
def admConds (bs : List Lab) : BWord Lab → List Cond
  | [] => []
  | g :: w => (match BWord.bandsFrom bs w with
      | some bs' => (genCond g bs').toList
      | none => []) ++ admConds bs w

/-- **A word is admissible exactly when all its conditions hold.** -/
lemma admFrom_iff (ν : Lab → ℕ) (bs : List Lab) (w : BWord Lab) :
    BWord.AdmFrom ν bs w ↔ ∀ c ∈ admConds bs w, Cond.OK ν c := by
  induction w with
  | nil => simp [BWord.AdmFrom, admConds]
  | cons g w ih =>
    simp only [BWord.AdmFrom, admConds, ih, List.mem_append]
    constructor
    · rintro ⟨h1, h2⟩ c hc
      rcases hc with hc | hc
      · cases hb : BWord.bandsFrom bs w with
        | none => simp [hb] at hc
        | some bs' =>
          rw [hb] at hc
          exact (genCond_adm ν g bs').1 (h2 bs' hb) c (by simpa using hc)
      · exact h1 c hc
    · intro h
      refine ⟨fun c hc => h c (Or.inr hc), fun bs' hb => ?_⟩
      rw [genCond_adm]
      intro c hc
      exact h c (Or.inl (by rw [hb]; simpa using hc))

/-- Every band of a word is within the level when every label is. -/
lemma boundFrom_of_le {ν : Lab → ℕ} {N : ℕ} (h : ∀ F, ν F ≤ N) (bs : List Lab) :
    ∀ w : BWord Lab, BWord.BoundFrom ν N bs w
  | [] => fun ℓ _ => h ℓ
  | _ :: w => ⟨boundFrom_of_le h bs w, fun _ _ _ _ ℓ _ => h ℓ⟩

/-- **The check of a stop**: every condition of the cut `T`, `B` is trivial (a cap of two bands of one label) or, up to the
order of its labels, a condition of the input word, and names no label of the run. -/
def StopCheck (s : StepData) (inp : BWord Lab) : Prop :=
  ∀ c ∈ admConds s.bsT s.T ++ admConds [] s.B,
    (Cond.Triv c ∨ ∃ c' ∈ admConds [] inp, Cond.Equiv c c') ∧ s.e₀ ∉ c.labels

/-- **The colouring side conditions of a stop follow from the admissibility of the input word at one colour of the run**
when the stop passes the check: the conditions of `T` and `B` are among those of the input and do not name the run, and
the level bound holds for every label. -/
lemma stopCol_of_check {r : ℕ} {ν : Lab → ℕ} (hlev : ∀ F, ν F ≤ r - 2) {s : StepData} {inp : BWord Lab}
    (hchk : StopCheck s inp) {n : ℕ} (hok : BWord.AdmFrom (Function.update ν s.e₀ n) [] inp) : StopCol r ν s := by
  have key : ∀ c ∈ admConds s.bsT s.T ++ admConds [] s.B, Cond.OK ν c := by
    intro c hc
    obtain ⟨hcc, he⟩ := hchk c hc
    rcases hcc with htr | ⟨c', hc', heq⟩
    · exact Cond.OK_of_triv htr
    · have h1 := Cond.OK_of_equiv heq ((admFrom_iff _ _ _).1 hok c' hc')
      exact (Cond.OK_update n he).1 h1
  exact ⟨(admFrom_iff _ _ _).2 fun c hc => key c (List.mem_append_left _ hc),
    (admFrom_iff _ _ _).2 fun c hc => key c (List.mem_append_right _ hc),
    boundFrom_of_le hlev _ _, boundFrom_of_le hlev _ _⟩

/-- **The check of the stop of `J1.1`** (decided: the kernel runs the walk of the words). -/
lemma stepJ1a_check : StopCheck stepJ1a word45c := by
  unfold StopCheck; decide +kernel

/-- **The check of the stop of `J1.2`** (decided). -/
lemma stepJ1b_check : StopCheck stepJ1b stepJ1a.out := by
  unfold StopCheck; decide +kernel

/-- **The check of the stop of `J2.1`** (decided). -/
lemma stepJ2a_check : StopCheck stepJ2a stepJ1b.out := by
  unfold StopCheck; decide +kernel

/-- **The check of the stop of `J2.2`** (decided). -/
lemma stepJ2b_check : StopCheck stepJ2b stepJ2a.out := by
  unfold StopCheck; decide +kernel

/-- **The check of the stop of `J3.1`** (decided). -/
lemma stepJ3a_check : StopCheck stepJ3a stepJ2b.out := by
  unfold StopCheck; decide +kernel

/-- **The check of the stop of `J3.2`** (decided). -/
lemma stepJ3b_check : StopCheck stepJ3b stepJ3a.out := by
  unfold StopCheck; decide +kernel

/-- **The check of the six stops**: each stop passes `StopCheck` against the input word of its step. -/
lemma chain_check (k : Fin 6) : StopCheck (chainData k) (chainIn k) := by
  fin_cases k
  · exact stepJ1a_check
  · exact stepJ1b_check
  · exact stepJ2a_check
  · exact stepJ2b_check
  · exact stepJ3a_check
  · exact stepJ3b_check

/-- **The colouring side conditions of the stops**: at a colouring within the level, with legs
of colour at least `1` and the input word admissible at some channel, `T`, `B` are admissible and within the level (the
walk keeps admissibility, and `T`, `B` are the two sides of the stop). Not derivable from `hwalk`; it is a fact about the
six concrete walks, decided in `chain_check`: every admissibility condition of `T`, `B` is trivial or, up to the order of
its labels, a condition of the input word, and none names the run. -/
theorem chain_stopCol (r : ℕ) (k : Fin 6) (ν : Lab → ℕ) (hlev : ∀ F, ν F ≤ r - 2) (hx : 1 ≤ ν (chainData k).x)
    (hy : 1 ≤ ν (chainData k).y)
    (hch : ∃ n ∈ joinChans r (ν (chainData k).x) (ν (chainData k).y),
      ChanOK r (Function.update ν (chainData k).e₀ (ν (chainData k).x + ν (chainData k).y - 2 * n)) (chainIn k)) :
    StopCol r ν (chainData k) := by
  -- the check does not read the colours of the legs
  have _ := hx
  have _ := hy
  obtain ⟨n, -, hn⟩ := hch
  exact stopCol_of_check hlev (chain_check k) hn.1

/-! ### The zero-leg step -/

section zeroLegStop

variable {L : Type*} [Inhabited L] [DecidableEq L]

/-- **With an empty leg the channel idempotent is the pair projector, the dual vertex reading the legs reversed**:
`V(a, b; 0) W(b, a; 0) = Q(a, b)` when `a = 0` or `b = 0`. -/
theorem Vop_mul_Wop_zero_leg_swap {k : Type*} [Field k] (q : kˣ) {a b : ℕ} (h0 : a = 0 ∨ b = 0)
    (hd : ∀ j, j < a + b → chebD (loopVal q) j ≠ 0) :
    (Vop q a b 0 * Wop q b a 0 : Module.End k (ModelSpace k)) = Qab q a b := by
  have hQ : (Qab q a b : Module.End k (ModelSpace k)) = jwAt q 0 (a + b) := by
    unfold Qab
    rcases h0 with rfl | rfl
    · rw [jwAt_zero_len, one_mul, Nat.zero_add]
    · rw [jwAt_zero_len, mul_one, Nat.add_zero]
  have hQ' : (Qab q b a : Module.End k (ModelSpace k)) = jwAt q 0 (b + a) := by
    unfold Qab
    rcases h0 with rfl | rfl
    · rw [jwAt_zero_len, mul_one, Nat.add_zero]
    · rw [jwAt_zero_len, one_mul, Nat.zero_add]
  have hW : (Wop q b a 0 : Module.End k (ModelSpace k)) = jwAt q 0 (a + b) := by
    unfold Wop
    simp only [nestCap, Nat.mul_zero, Nat.sub_zero, mul_one, hQ', add_comm b a]
    exact jwAt_idem q le_rfl hd
  rw [Vop_zero_arc q a b hd, hW, jwAt_idem q le_rfl hd, hQ]

/-- **The stop pair of a join at a zero-leg colouring is the projector pair** (the matched stop): with `ν x = 0` or
`ν y = 0`, the word `T ++ [V p x y, W p e₀] ++ B` at the one channel colour `ν x + ν y` of the run `e₀` has the same
operator as `T ++ [jw p, jw (p + 1)] ++ B`; the run is fresh, so `T`, `B` do not see its colour. -/
theorem BWord.eval_stop_zero_leg {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ) {e₀ x y : L}
    {p : ℕ} (T B : BWord L) (hfresh : BWord.FreshRun e₀ T B) (h0 : ν x = 0 ∨ ν y = 0)
    (hx' : ν x ≤ r - 2) (hy' : ν y ≤ r - 2) {bs : List L} (hB : BWord.bands B = some bs)
    (hpx : bs.getD p default = x) (hpy : bs.getD (p + 1) default = y)
    (hclosed : BWord.bands (T ++ [.jw p, .jw (p + 1)] ++ B) = some []) :
    BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y)) (T ++ [.V p x y, .W p e₀] ++ B) =
      BWord.eval (aHalf θ₀) ν (T ++ [.jw p, .jw (p + 1)] ++ B) := by
  classical
  set s := strandsBelow ν bs p with hs
  have hB0 : BWord.bandsFrom [] B = some bs := by rw [← BWord.bands_eq_bandsFrom]; exact hB
  have hp1 : p + 1 < bs.length := by
    by_contra hn
    rw [BWord.bands_eq_bandsFrom, BWord.bandsFrom_append, hB0, Option.bind_some, BWord.bandsFrom_append] at hclosed
    simp [BWord.bandsFrom, BGenB.bands, hn] at hclosed
  have hPj : BWord.bandsFrom bs [.jw p, .jw (p + 1)] = some bs := by
    simp [BWord.bandsFrom, BGenB.bands, hp1, show p < bs.length by omega]
  have hS : BWord.bandsFrom bs [.V p x y, .W p e₀] = some bs := (BWord.bandsFrom_stop_eq_jw hp1 hpx hpy).trans hPj
  have he₀ : e₀ ∉ bs := hfresh.2.2 bs hB
  have hp0 : p < bs.length := by omega
  have hd : ∀ j, j < ν x + ν y → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hsb1 : strandsBelow ν bs (p + 1) = ν x + s := by
    have h1 := bandStrands_eq ν bs p
    have h2 := bandStrands_eq ν bs (p + 1)
    have h3 := sum_drop_eq ν bs hp0
    rw [hpx] at h3
    omega
  have hxm : x ∈ bs := by rw [← hpx, List.getD_eq_getElem _ _ hp0]; exact List.getElem_mem hp0
  have hym : y ∈ bs := by rw [← hpy, List.getD_eq_getElem _ _ hp1]; exact List.getElem_mem hp1
  have hxe : x ≠ e₀ := fun h => he₀ (h ▸ hxm)
  have hye : y ≠ e₀ := fun h => he₀ (h ▸ hym)
  have hpair : BWord.evalFrom (aHalf θ₀) ν bs [.jw p, .jw (p + 1)] = sh s (Qab (qE θ₀) (ν x) (ν y)) := by
    simp only [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, Option.bind_some, hp1, ↓reduceIte, Option.map_some,
      Option.getD_some, mul_one, BGenB.op, hpx, hpy, aHalf_sq, Qab, sh_mul, sh_jwAt, ← hs, hsb1, zero_add]
  have hstop : BWord.evalFrom (aHalf θ₀) (Function.update ν e₀ (ν x + ν y)) bs [.V p x y, .W p e₀] =
      sh s (Qab (qE θ₀) (ν x) (ν y)) := by
    obtain ⟨-, htk, -, hget⟩ := fuse_bands_facts hp1 e₀
    have hsb0 : strandsBelow (Function.update ν e₀ (ν x + ν y)) bs p = s := by
      rw [strandsBelow_update_fresh ν _ he₀ p, hs]
    have hsbW : strandsBelow (Function.update ν e₀ (ν x + ν y)) (bs.take p ++ [e₀] ++ bs.drop (p + 2)) p = s := by
      rw [← hsb0]
      unfold strandsBelow
      rw [htk]
    have hch : (ν x + ν y - (ν x + ν y)) / 2 = 0 := by omega
    have := Vop_mul_Wop_zero_leg (k := ℂ) (qE θ₀) h0 hd
    simp only [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, Option.bind_some, hp1, ↓reduceIte, Option.map_some,
      Option.getD_some, mul_one, BGenB.op, hsb0, hsbW, hget, hpx, hpy, Function.update_of_ne hxe,
      Function.update_of_ne hye, Function.update_self, aHalf_sq, hch]
    rw [← sh_mul, this]
  have hT0 : BWord.bandsFrom bs T = some [] := by
    rw [BWord.bands_eq_bandsFrom, BWord.bandsFrom_append, hB0, Option.bind_some, BWord.bandsFrom_append, hPj,
      Option.bind_some] at hclosed
    exact hclosed
  have hTf : BWord.evalFrom (aHalf θ₀) (Function.update ν e₀ (ν x + ν y)) bs T = BWord.evalFrom (aHalf θ₀) ν bs T :=
    (BWord.evalFrom_update_fresh (aHalf θ₀) ν _ bs he₀ T hT0 hfresh.1).2
  have hBf : BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y)) B = BWord.eval (aHalf θ₀) ν B := by
    rw [BWord.eval_eq_evalFrom, BWord.eval_eq_evalFrom]
    exact (BWord.evalFrom_update_fresh (aHalf θ₀) ν _ [] (List.not_mem_nil) B hB0 hfresh.2.1).2
  rw [BWord.eval_append _ _ _ hB, BWord.evalFrom_append _ _ _ hS, BWord.eval_append _ _ _ hB,
    BWord.evalFrom_append _ _ _ hPj, hstop, hpair, hTf, hBf]

/-- **The stop pair of a join at a zero-leg colouring, the legs met in reversed order**: with `ν x = 0` or `ν y = 0` and
the bands `B` delivering `y`, `x` at `p`, `p + 1`, the word `T ++ [V p x y, W p e₀] ++ B` at the one channel colour
`ν x + ν y` of the run `e₀` has the same operator as `T ++ [jw p, jw (p + 1), X p d] ++ B`, either sense `d` of the
crossing: the crossing of a band with an empty band is the identity. -/
theorem BWord.eval_stop_zero_leg_twisted {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ)
    {e₀ x y : L} {p : ℕ} (T B : BWord L) (hfresh : BWord.FreshRun e₀ T B) (h0 : ν x = 0 ∨ ν y = 0)
    {bs : List L} (hB : BWord.bands B = some bs) (hpy : bs.getD p default = y) (hpx : bs.getD (p + 1) default = x)
    (hx' : ν x ≤ r - 2) (hy' : ν y ≤ r - 2) (d : Bool)
    (hclosed : BWord.bands (T ++ [.jw p, .jw (p + 1), .X p d] ++ B) = some []) :
    BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y)) (T ++ [.V p x y, .W p e₀] ++ B) =
      BWord.eval (aHalf θ₀) ν (T ++ [.jw p, .jw (p + 1), .X p d] ++ B) := by
  classical
  set bs' := bs.take p ++ [x, y] ++ bs.drop (p + 2) with hbs'
  set s := strandsBelow ν bs p with hs
  have hB0 : BWord.bandsFrom [] B = some bs := by rw [← BWord.bands_eq_bandsFrom]; exact hB
  have hp1 : p + 1 < bs.length := by
    by_contra hn
    rw [BWord.bands_eq_bandsFrom, BWord.bandsFrom_append, hB0, Option.bind_some, BWord.bandsFrom_append] at hclosed
    simp [BWord.bandsFrom, BGenB.bands, hn] at hclosed
  have hp0 : p < bs.length := by omega
  have hl : (bs.take p).length = p := List.length_take_of_le (by omega)
  have hsplit := eq_take_pair_drop hp1
  rw [hpy, hpx] at hsplit
  have e1 : bs.getD (p + 1) (bs.getD p default) = x := by
    rw [List.getD_eq_getElem _ _ hp1, ← List.getD_eq_getElem _ default hp1]; exact hpx
  have hXb : (BGenB.X p d : BGenB L).bands bs = some bs' := by
    simp only [BGenB.bands, hp1, ↓reduceIte]
    rw [e1, hpy]
  have hB' : BWord.bands (.X p d :: B) = some bs' := by
    simp only [BWord.bands, hB, Option.bind_some, hXb]
  have hbs'eq : bs' = bs.take p ++ (x :: y :: bs.drop (p + 2)) := by simp [hbs']
  have hlen' : p + 1 < bs'.length := by simp [hbs', hl]
  have hpx' : bs'.getD p default = x := by
    rw [hbs'eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]; simp
  have hpy' : bs'.getD (p + 1) default = y := by
    rw [hbs'eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]; simp
  have hsub : ∀ ℓ ∈ bs', ℓ ∈ bs := by
    intro ℓ hℓ
    rw [hsplit]
    rw [hbs'eq] at hℓ
    simp only [List.mem_append, List.mem_cons] at hℓ ⊢
    tauto
  have he₀ : e₀ ∉ bs := hfresh.2.2 bs hB
  have he₀' : e₀ ∉ bs' := fun h => he₀ (hsub _ h)
  have hxm : x ∈ bs := by rw [hsplit]; simp
  have hym : y ∈ bs := by rw [hsplit]; simp
  have hxe : x ≠ e₀ := fun h => he₀ (h ▸ hxm)
  have hye : y ≠ e₀ := fun h => he₀ (h ▸ hym)
  have hd : ∀ j, j < ν x + ν y → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hss : strandsBelow ν bs' p = s := by
    rw [hs]; unfold strandsBelow; rw [hbs'eq, List.take_left' hl]
  have hsb1 : strandsBelow ν bs' (p + 1) = ν x + s := by
    have h1 := bandStrands_eq ν bs' p
    have h2 := bandStrands_eq ν bs' (p + 1)
    have h3 := sum_drop_eq ν bs' (show p < bs'.length by omega)
    rw [hpx'] at h3
    omega
  have hVW : BWord.bandsFrom bs [.V p x y, .W p e₀] = some bs' := by
    obtain ⟨hlen, htk, hdr, -⟩ := fuse_bands_facts hp1 e₀
    simp only [BWord.bandsFrom, BGenB.bands, Option.bind_some, hp1, ↓reduceIte, hlen, htk, hdr, hbs']
  have hPj : BWord.bandsFrom bs' [.jw p, .jw (p + 1)] = some bs' := by
    simp only [BWord.bandsFrom, BGenB.bands, Option.bind_some, hlen', show p < bs'.length by omega, ↓reduceIte]
  have hB'0 : BWord.bandsFrom [] (.X p d :: B) = some bs' := by rw [← BWord.bands_eq_bandsFrom]; exact hB'
  have hRHS : T ++ [.jw p, .jw (p + 1), .X p d] ++ B = T ++ [.jw p, .jw (p + 1)] ++ (.X p d :: B) := by simp
  have hT0 : BWord.bandsFrom bs' T = some [] := by
    have h := hclosed
    rw [hRHS, BWord.bands_eq_bandsFrom, BWord.bandsFrom_append, hB'0, Option.bind_some, BWord.bandsFrom_append, hPj,
      Option.bind_some] at h
    exact h
  -- the pair of the projectors on `bs'`, the stop pair on `bs`
  have hpair : BWord.evalFrom (aHalf θ₀) ν bs' [.jw p, .jw (p + 1)] = sh s (Qab (qE θ₀) (ν x) (ν y)) := by
    simp only [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, Option.bind_some, hlen', ↓reduceIte, Option.map_some,
      Option.getD_some, mul_one, BGenB.op, hpx', hpy', aHalf_sq, Qab, sh_mul, sh_jwAt, hss, hsb1, zero_add]
  have hstop : BWord.evalFrom (aHalf θ₀) (Function.update ν e₀ (ν x + ν y)) bs [.V p x y, .W p e₀] =
      sh s (Qab (qE θ₀) (ν x) (ν y)) := by
    obtain ⟨-, htk, -, hget⟩ := fuse_bands_facts hp1 e₀
    have hsb0 : strandsBelow (Function.update ν e₀ (ν x + ν y)) bs p = s := by
      rw [strandsBelow_update_fresh ν _ he₀ p, hs]
    have hsbW : strandsBelow (Function.update ν e₀ (ν x + ν y)) (bs.take p ++ [e₀] ++ bs.drop (p + 2)) p = s := by
      rw [← hsb0]
      unfold strandsBelow
      rw [htk]
    have hch : (ν x + ν y - (ν x + ν y)) / 2 = 0 := by omega
    have hch' : (ν y + ν x - (ν x + ν y)) / 2 = 0 := by omega
    have := Vop_mul_Wop_zero_leg_swap (k := ℂ) (qE θ₀) h0 hd
    simp only [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, Option.bind_some, hp1, ↓reduceIte, Option.map_some,
      Option.getD_some, mul_one, BGenB.op, hsb0, hsbW, hget, hpx, hpy, Function.update_of_ne hxe,
      Function.update_of_ne hye, Function.update_self, aHalf_sq, hch, hch']
    rw [← sh_mul, this]
  have hTf : BWord.evalFrom (aHalf θ₀) (Function.update ν e₀ (ν x + ν y)) bs' T = BWord.evalFrom (aHalf θ₀) ν bs' T :=
    (BWord.evalFrom_update_fresh (aHalf θ₀) ν _ bs' he₀' T hT0 hfresh.1).2
  have hBf : BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y)) B = BWord.eval (aHalf θ₀) ν B := by
    rw [BWord.eval_eq_evalFrom, BWord.eval_eq_evalFrom]
    exact (BWord.evalFrom_update_fresh (aHalf θ₀) ν _ [] List.not_mem_nil B hB0 hfresh.2.1).2
  -- the crossing of a band with an empty band is the identity
  have hXop : BWord.eval (aHalf θ₀) ν (.X p d :: B) = BWord.eval (aHalf θ₀) ν B := by
    simp only [BWord.eval, hB, Option.map_some, Option.getD_some, BGenB.op, hpy, hpx]
    rcases h0 with h | h
    · rw [h]; simp [bundleX]
    · rw [h, bundleX_zero_block_gen]; simp
  rw [BWord.eval_append _ _ _ hB, BWord.evalFrom_append _ _ _ hVW, hstop, hTf, hBf, hRHS,
    BWord.eval_append _ _ _ hB', BWord.evalFrom_append _ _ _ hPj, hpair, hXop]

end zeroLegStop

/-- **The stop of a zero-leg step is its joined word**: when a leg of the stop has colour `0`, the stop word at the one
channel colour `ν x + ν y` of the run has the operator of the joined word (the pair projector, the crossing of the
reversed stop being the identity on an empty band); `T`, `B` do not see the run. -/
theorem stop_eval_eq_out_zero_leg {r : ℕ} (hr : 2 ≤ r) (ν : Lab → ℕ) (hlev : ∀ F, ν F ≤ r - 2) (s : StepData)
    (hst : s.Static) (h0 : ν s.x = 0 ∨ ν s.y = 0) :
    BWord.eval (aHalf (-(Real.pi / r))) (Function.update ν s.e₀ (ν s.x + ν s.y)) s.stop =
      BWord.eval (aHalf (-(Real.pi / r))) ν s.out := by
  obtain ⟨hfresh, hB, hm, hrv, hcl⟩ := hst
  rcases htw : s.tw with _ | d
  · obtain ⟨hpx, hpy⟩ := hm htw
    simp only [StepData.out, StepData.stop, joinedWord, htw] at hcl ⊢
    exact BWord.eval_stop_zero_leg (Or.inr rfl) hr ν s.T s.B hfresh h0 (hlev _) (hlev _) hB hpx hpy hcl
  · obtain ⟨hpy, hpx⟩ := hrv (by simp [htw])
    simp only [StepData.out, StepData.stop, joinedWord, htw] at hcl ⊢
    exact BWord.eval_stop_zero_leg_twisted (Or.inr rfl) hr ν s.T s.B hfresh h0 hB hpy hpx (hlev _) (hlev _) d hcl

/-- **The zero-leg step at a stop**: with a leg of colour `0` there is the one channel `0`, with weight `1`
(`kapRec .. 0 = 1`, `twistEig .. 0 = 1` on an empty leg), so the weighted channel sum is the closed value of the input
word at that channel; with the walk (`hw`) and the admissibility of the input word at it (`hok`) it is that of the stop,
which is the joined word. -/
theorem step_zero_leg {r : ℕ} (hr : 2 ≤ r) (ν : Lab → ℕ) (hlev : ∀ F, ν F ≤ r - 2) (w : BWord Lab) (s : StepData)
    (hst : s.Static) (h0 : ν s.x = 0 ∨ ν s.y = 0)
    (hw : ∀ n ∈ joinChans r (ν s.x) (ν s.y),
      ChanOK r (Function.update ν s.e₀ (ν s.x + ν s.y - 2 * n)) w →
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update ν s.e₀ (ν s.x + ν s.y - 2 * n)) w) =
        closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update ν s.e₀ (ν s.x + ν s.y - 2 * n)) s.stop))
    (hok : ∀ n ∈ joinChans r (ν s.x) (ν s.y),
      ChanOK r (Function.update ν s.e₀ (ν s.x + ν s.y - 2 * n)) w) :
    ∑ n ∈ joinChans r (ν s.x) (ν s.y),
        (kapRec (Lightlike.TV.qE (-(Real.pi / r))) (ν s.x) (ν s.y) n)⁻¹ *
          stepWt (-(Real.pi / r)) (ν s.x) (ν s.y) n s.tw *
          closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update ν s.e₀ (ν s.x + ν s.y - 2 * n)) w) =
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) ν s.out) := by
  have hmin : min (ν s.x) (ν s.y) = 0 := by omega
  have hset : joinChans r (ν s.x) (ν s.y) = {0} := by
    have h1 := hlev s.x
    have h2 := hlev s.y
    ext i
    simp only [joinChans, hmin, mem_filter, mem_range, mem_singleton]
    constructor <;> intro h <;> omega
  have hmem : (0 : ℕ) ∈ joinChans r (ν s.x) (ν s.y) := by rw [hset]; exact mem_singleton_self 0
  have hw0 := hw 0 hmem (hok 0 hmem)
  have htw0 : twistEig (aHalf (-(Real.pi / r))) (ν s.x) (ν s.y) 0 = 1 := by
    unfold twistEig
    rcases h0 with h | h <;> simp [h]
  have hstw : stepWt (-(Real.pi / r)) (ν s.x) (ν s.y) 0 s.tw = 1 := by
    rcases htw : s.tw with _ | _ | _ <;> simp [stepWt, htw0]
  have hk : kapRec (Lightlike.TV.qE (-(Real.pi / r))) (ν s.x) (ν s.y) 0 = 1 := by simp [kapRec]
  rw [hset, sum_singleton]
  simp only [Nat.mul_zero, Nat.sub_zero] at hw0 ⊢
  rw [hk, hstw, inv_one, one_mul, one_mul, hw0, stop_eval_eq_out_zero_leg hr ν hlev s hst h0]

/-- **The zero-leg step** (cf. `closedVal_mid_band_Qab_zero_leg`): when a leg of
the stop has colour `0` the stop has one channel and the channel idempotent is the pair projector, so the channel sum is
the closed value of the joined word. The walk equality at the one channel is the hypothesis `hw` (an instance of
`JoinStep.hwalk`); `hok` is the admissibility of the input word at the channels (here the one channel), which comes from
the hypothesis `hH` of `chain_sum_eq_supp` on the support. -/
theorem chain_zero_leg {r : ℕ} (hr : 2 ≤ r) (k : Fin 6) (ν : Lab → ℕ) (hlev : ∀ F, ν F ≤ r - 2)
    (h0 : ν (chainData k).x = 0 ∨ ν (chainData k).y = 0)
    (hw : ∀ n ∈ joinChans r (ν (chainData k).x) (ν (chainData k).y),
      ChanOK r (Function.update ν (chainData k).e₀ (ν (chainData k).x + ν (chainData k).y - 2 * n)) (chainIn k) →
      closedVal (BWord.eval (aHalf (-(Real.pi / r)))
          (Function.update ν (chainData k).e₀ (ν (chainData k).x + ν (chainData k).y - 2 * n)) (chainIn k)) =
        closedVal (BWord.eval (aHalf (-(Real.pi / r)))
          (Function.update ν (chainData k).e₀ (ν (chainData k).x + ν (chainData k).y - 2 * n)) (chainData k).stop))
    (hok : ∀ n ∈ joinChans r (ν (chainData k).x) (ν (chainData k).y),
      ChanOK r (Function.update ν (chainData k).e₀ (ν (chainData k).x + ν (chainData k).y - 2 * n)) (chainIn k)) :
    ∑ n ∈ joinChans r (ν (chainData k).x) (ν (chainData k).y),
        (kapRec (Lightlike.TV.qE (-(Real.pi / r))) (ν (chainData k).x) (ν (chainData k).y) n)⁻¹ *
          stepWt (-(Real.pi / r)) (ν (chainData k).x) (ν (chainData k).y) n (chainData k).tw *
          closedVal (BWord.eval (aHalf (-(Real.pi / r)))
            (Function.update ν (chainData k).e₀ (ν (chainData k).x + ν (chainData k).y - 2 * n)) (chainIn k)) =
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) ν (chainData k).out) :=
  step_zero_leg hr ν hlev (chainIn k) (chainData k) (chain_static k) h0 hw hok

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

/-- A step over a family restricts to a smaller domain (used to restrict the steps of `JoinChain` to the colourings
where the pending cotree weights are nonzero). -/
lemma JoinStep.mono {r : ℕ} {ι : Type} {dom dom' : ι → Prop} {ν : ι → Lab → ℕ} {w : BWord Lab} {s : StepData}
    (js : JoinStep r dom ν w s) (h : ∀ i, dom' i → dom i) : JoinStep r dom' ν w s :=
  ⟨fun i hi => js.hwalk i (h i hi)⟩

/-- **A step is the core, with the source support** : `Sp` is a
predicate on the colourings of the family (the source support). On `Sp`, every channel of the input word is admissible
(`hH`, the lemma `chainIn_chanOK_of_qAdm`); off `Sp`, the input word vanishes at every channel (`hin`) and the joined
word vanishes (`hout`); `hin`, `hout` are the open claim V2 (the joined words vanish off the source support), V1 for
the input word `word45c`. Then the weighted channel sum is the closed value of the joined word at every colouring of the
family within the level. -/
theorem chain_sum_eq_supp {r : ℕ} (hr : 2 ≤ r) (k : Fin 6) {ι : Type} {dom : ι → Prop} {ν : ι → Lab → ℕ}
    (js : JoinStep r dom ν (chainIn k) (chainData k)) (Sp : (Lab → ℕ) → Prop)
    (hH : ∀ i, dom i → Sp (ν i) → ∀ n ∈ joinChans r (ν i (chainData k).x) (ν i (chainData k).y),
      ChanOK r (Function.update (ν i) (chainData k).e₀ (ν i (chainData k).x + ν i (chainData k).y - 2 * n)) (chainIn k))
    (hin : ∀ i, dom i → ¬ Sp (ν i) → ∀ n ∈ joinChans r (ν i (chainData k).x) (ν i (chainData k).y),
      closedVal (BWord.eval (aHalf (-(Real.pi / r)))
        (Function.update (ν i) (chainData k).e₀ (ν i (chainData k).x + ν i (chainData k).y - 2 * n)) (chainIn k)) = 0)
    (hout : ∀ i, dom i → ¬ Sp (ν i) → closedVal (BWord.eval (aHalf (-(Real.pi / r))) (ν i) (chainData k).out) = 0)
    {i : ι} (hi : dom i) (hlev : ∀ F, ν i F ≤ r - 2) :
    ∑ n ∈ joinChans r (ν i (chainData k).x) (ν i (chainData k).y),
        (kapRec (Lightlike.TV.qE (-(Real.pi / r))) (ν i (chainData k).x) (ν i (chainData k).y) n)⁻¹ *
          stepWt (-(Real.pi / r)) (ν i (chainData k).x) (ν i (chainData k).y) n (chainData k).tw *
          closedVal (BWord.eval (aHalf (-(Real.pi / r)))
            (Function.update (ν i) (chainData k).e₀ (ν i (chainData k).x + ν i (chainData k).y - 2 * n)) (chainIn k)) =
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) (ν i) (chainData k).out) := by
  by_cases hS : Sp (ν i)
  swap
  · rw [hout i hi hS]
    exact Finset.sum_eq_zero fun n hn => by rw [hin i hi hS n hn, mul_zero]
  have hw := js.hwalk i hi hlev
  by_cases h0 : ν i (chainData k).x = 0 ∨ ν i (chainData k).y = 0
  · exact chain_zero_leg hr k (ν i) hlev h0 hw (hH i hi hS)
  push Not at h0
  have hx : 1 ≤ ν i (chainData k).x := Nat.one_le_iff_ne_zero.2 h0.1
  have hy : 1 ≤ ν i (chainData k).y := Nat.one_le_iff_ne_zero.2 h0.2
  have hmem : min (ν i (chainData k).x) (ν i (chainData k).y) ∈
      joinChans r (ν i (chainData k).x) (ν i (chainData k).y) := by
    have h1 := hlev (chainData k).x
    have h2 := hlev (chainData k).y
    simp only [joinChans, mem_filter, mem_range]
    omega
  have hcol := chain_stopCol r k (ν i) hlev hx hy ⟨_, hmem, hH i hi hS _ hmem⟩
  exact step_core hr (ν i) (chainIn k) (chainData k) (chain_static k) hcol hx hy hlev
    fun n hn => hw n hn (hH i hi hS n hn)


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
hypotheses are the two walks (`JoinStep`: the words and the cuts are concrete).
Proof plan: each step is `chain_sum_eq_supp` on `JoinStep.mono` of the field of `JoinChain`, restricted to the colourings
with the pending cotree weights nonzero (where one vanishes, both sides carry that zero weight); there `Sp` is the
source support, `hin`/`hout` are V2 (open). -/
theorem join1 {r : ℕ} (hr3 : 3 ≤ r) {c : Finset (Fin 6) → ℕ} (hc : ∀ F, c F ≤ r - 2) (hout : star45OutAdm r c)
    (s₁ : JoinStep r (inR r) (nuA c) word45c stepJ1a) (s₂ : JoinStep r (inR r) (nuB c) stepJ1a.out stepJ1b)
    (a b d t₁ t₂ : ℕ) (ha : a < r - 1) (hb : b < r - 1) (hd : d < r - 1) (ht₁ : t₁ < r - 1) (ht₂ : t₂ < r - 1) :
    ∑ t₃ ∈ range (r - 1), ∑ e ∈ range (r - 1), star45Term r c a b d e t₁ t₂ t₃ = afterJ1 r c stepJ1b.out a b d t₁ t₂ := by
  sorry

/-- **J2 (matched, plain core)**: join the tetrahedron `0245` along the triangle `245`. Step 1 (`stepJ2a`) sums the run `245`
with legs `(025, 0245)`, step 2 (`stepJ2b`) the run `0245` with legs `(024, 045)`; both stops matched, the joined words carry
no crossing. The weights `Δ_d W(0245)` are `κ⁻¹ κ⁻¹` and `phase45` does not read `245` or `0245`. The hypotheses are the two
walks.
Proof plan: each step is `chain_sum_eq_supp` on `JoinStep.mono` of the field of `JoinChain`, restricted to the colourings
with the pending cotree weights nonzero (where one vanishes, both sides carry that zero weight); there `Sp` is the
source support, `hin`/`hout` are V2 (open). -/
theorem join2 {r : ℕ} (hr3 : 3 ≤ r) {c : Finset (Fin 6) → ℕ} (hc : ∀ F, c F ≤ r - 2) (hout : star45OutAdm r c)
    (s₃ : JoinStep r (inR r) (nuB c) stepJ1b.out stepJ2a) (s₄ : JoinStep r (inR r) (nuC c) stepJ2a.out stepJ2b)
    (a b t₁ : ℕ) (ha : a < r - 1) (hb : b < r - 1) (ht₁ : t₁ < r - 1) :
    ∑ t₂ ∈ range (r - 1), ∑ d ∈ range (r - 1), afterJ1 r c stepJ1b.out a b d t₁ t₂ = afterJ2 r c stepJ2b.out a b t₁ := by
  sorry

/-- **J3 (twisted, through the crossed slot)**: join the tetrahedron `0145` along the triangle `145`. Step 1 (`stepJ3a`) sums
the run `145` with legs `(0145, 015)`, step 2 (`stepJ3b`) the run `0145` with legs `(045, 014)`; both stops reversed, both
closed by `X true` (`stepJ3a_tw`, `stepJ3b_tw`). The remaining weights `Δ_b W(0145) phaseJ1⁻¹` are
`κ⁻¹ κ⁻¹ λ³ λ⁴ phaseK3⁻¹` (`phaseJ1_eq_J3`). The leg `045` of step 2 is the cable that closes on itself: the loop of
`join_loop`. The hypotheses are the two walks.
Proof plan: each step is `chain_sum_eq_supp` on `JoinStep.mono` of the field of `JoinChain`, restricted to the colourings
with the pending cotree weights nonzero (where one vanishes, both sides carry that zero weight); there `Sp` is the
source support, `hin`/`hout` are V2 (open). -/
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
  have hsc : ∀ a, sc45 c a 0 0 0 0 0 0 = Function.update (sc45 c 0 0 0 0 0 0 0) {0, 4, 5} a := by
    intro a
    simp only [sc45, star24Col, Function.update_idem]
  have hN : ∑ a ∈ range (r - 1), ((tlDelta r a : ℂ) * (tlDelta r a : ℂ)) = (cyN r : ℂ) := by
    rw [← sum_tlDelta_sq hr]
    push_cast
    exact Finset.sum_congr rfl fun a _ => (sq _).symm
  calc ∑ a ∈ range (r - 1), afterJ3 r c w a
      = ∑ a ∈ range (r - 1), ((tlDelta r a : ℂ) * (tlDelta r a : ℂ)) * ((phaseK3 (-(Real.pi / r)) c)⁻¹ *
          closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c 0 0 0 0 0 0 0) w')) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [afterJ3, hsc, hloop a ha]
        ring
    _ = (cyN r : ℂ) * (phaseK3 (-(Real.pi / r)) c)⁻¹ *
          closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c 0 0 0 0 0 0 0) w') := by
        rw [← Finset.sum_mul, hN, mul_assoc]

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

/-! ### The glued tree of the star of `0123`: the nodes and the one glued slot -/

/-- The tetrahedra of the slots of `01234`, in the reversed frame of the glued tree. -/
lemma slotTet_b4 (m : Fin 5) : slotTet ({0, 1, 2, 3, 4} : Finset (Fin 6)) (by decide) m =
    ![({0, 1, 2, 3} : Finset (Fin 6)), {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}] m := by
  rw [slotTet_of_sorted (s := ({0, 1, 2, 3, 4} : Finset (Fin 6))) (by decide) ![0, 1, 2, 3, 4]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)]
  fin_cases m <;> decide

/-- The tetrahedra of the slots of `01235`, in the reversed frame of the glued tree. -/
lemma slotTet_b5 (m : Fin 5) : slotTet ({0, 1, 2, 3, 5} : Finset (Fin 6)) (by decide) m =
    ![({0, 1, 2, 3} : Finset (Fin 6)), {0, 1, 2, 5}, {0, 1, 3, 5}, {0, 2, 3, 5}, {1, 2, 3, 5}] m := by
  rw [slotTet_of_sorted (s := ({0, 1, 2, 3, 5} : Finset (Fin 6))) (by decide) ![0, 1, 2, 3, 5]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)]
  fin_cases m <;> decide

/-- The root of `tree0123` is the node of `01234`. -/
lemma starNode_root0123 : starNode star0123 root0123 = {0, 1, 2, 3, 4} := by simp [starNode, root0123]

/-- The node of `01234` is the root. -/
lemma root0123_unique {n : Fin #star0123} (h : starNode star0123 n = {0, 1, 2, 3, 4}) : n = root0123 :=
  starNode_injective star0123 (h.trans starNode_root0123.symm)

/-- **Slot `0` of both 4-simplices of the star of `0123` is the tetrahedron `0123`, and no other slot is.** -/
lemma slotTet0123_iff (n : Fin #star0123) (m : Fin 5) :
    slotTet (starNode star0123 n) (star0123_card _ (starNode_mem _ n)) m = {0, 1, 2, 3} ↔ m = 0 := by
  rcases node_cases0123 n with e | e <;> rw [slotTet_eq_of_eq e _ (by decide) m]
  · rw [slotTet_b4]; fin_cases m <;> decide
  · rw [slotTet_b5]; fin_cases m <;> decide

/-- The slot `0` of a node is the tetrahedron `0123`. -/
lemma slotTet0123_zero (n : Fin #star0123) :
    slotTet (starNode star0123 n) (star0123_card _ (starNode_mem _ n)) 0 = {0, 1, 2, 3} :=
  (slotTet0123_iff n 0).2 rfl

/-- **The children of `tree0123`**: the nodes whose parent is the node `n` and meet it in the slot `m`. -/
lemma isKid_tree0123 {n c : Fin #star0123} {m : Fin 5} :
    tree0123.IsKid star0123_card n m c ↔ (starNode star0123 c ≠ {0, 1, 2, 3, 4} ∧
      {0, 1, 2, 3, 4} = starNode star0123 n ∧
      starNode star0123 c ∩ starNode star0123 n = slotTet (starNode star0123 n) (star0123_card _ (starNode_mem _ n)) m) :=
  Iff.rfl

/-- **The slots holding a child**: only the slot `0` of the root. -/
lemma kidSet_tree0123 (col : Finset (Fin 6) → ℕ) (o : Finset (Fin 6) → ℤ) (n : Fin #star0123) :
    (tree0123.toGlue star0123_card col o).kidSet n = if n = root0123 then {0} else ∅ := by
  classical
  ext m
  rw [tree0123.toGlue_kidSet star0123_card col o]
  by_cases hn : n = root0123
  · subst hn
    simp only [↓reduceIte, Finset.mem_singleton]
    constructor
    · rintro ⟨c, hc⟩
      rw [isKid_tree0123] at hc
      obtain ⟨h1, -, h3⟩ := hc
      rcases node_cases0123 c with e | e
      · exact absurd e h1
      · have h4 : starNode star0123 c ∩ starNode star0123 root0123 = {0, 1, 2, 3} := by
          rw [e, starNode_root0123]; decide
        exact (slotTet0123_iff root0123 m).1 (h3.symm.trans h4)
    · rintro rfl
      obtain ⟨c, hc⟩ := exists_starNode (S := star0123) (s := {0, 1, 2, 3, 5}) (by decide)
      refine ⟨c, isKid_tree0123.2 ⟨by rw [hc]; decide, by rw [starNode_root0123], ?_⟩⟩
      rw [hc, slotTet0123_zero, starNode_root0123]; decide
  · simp only [hn, ↓reduceIte, Finset.notMem_empty, iff_false]
    rintro ⟨c, hc⟩
    exact hn (root0123_unique (isKid_tree0123.1 hc).2.1.symm)

/-- The slot `m` of `n` holds a child iff `n` is the root and `m = 0`. -/
lemma kid_isSome0123 (col : Finset (Fin 6) → ℕ) (o : Finset (Fin 6) → ℤ) (n : Fin #star0123) (m : Fin 5) :
    ((tree0123.toGlue star0123_card col o).kid n m).isSome ↔ (n = root0123 ∧ m = 0) := by
  have h := kidSet_tree0123 col o n
  have h2 : m ∈ (tree0123.toGlue star0123_card col o).kidSet n ↔
      ((tree0123.toGlue star0123_card col o).kid n m).isSome := by
    simp [GlueTree.kidSet]
  rw [← h2, h]
  by_cases hn : n = root0123 <;> simp [hn]

/-- The slot `m` of `n` holds no child iff it is not slot `0` of the root. -/
lemma kid_eq_none0123 (col : Finset (Fin 6) → ℕ) (o : Finset (Fin 6) → ℤ) (n : Fin #star0123) (m : Fin 5) :
    (tree0123.toGlue star0123_card col o).kid n m = none ↔ ¬ (n = root0123 ∧ m = 0) := by
  rw [← kid_isSome0123 col o]
  cases (tree0123.toGlue star0123_card col o).kid n m <;> simp

/-- Every tetrahedron lies in at most two 4-simplices of the star of `0123` (the hypothesis of the glued-sum theorems). -/
lemma hpm0123 : ∀ t : Finset (Fin 6), ∀ a ∈ star0123, ∀ b ∈ star0123, ∀ c ∈ star0123, t ⊆ a → t ⊆ b → t ⊆ c →
    #t = 4 → a = b ∨ a = c ∨ b = c := by
  intro t a ha b hb c hc _ _ _ _
  simp only [star0123, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp

/-! #### The glued word does not read the colour of `0123` -/

section indep0123

variable (col col' : Finset (Fin 6) → ℕ) (h : ∀ F, F ≠ {0, 1, 2, 3} → col' F = col F)

include h in
/-- Colourings that agree off `0123` agree on the triangles. -/
lemma agree_tri0123 : ∀ F : Finset (Fin 6), #F ≤ 3 → col' F = col F := fun F hF =>
  h F (fun e => by subst e; revert hF; decide)

include h in
/-- Colourings that agree off `0123` agree on the tetrahedron of every slot but `0`. -/
lemma agree_slot0123 (n : Fin #star0123) (m : Fin 5) (hm : m ≠ 0) :
    col' (slotTet (starNode star0123 n) (star0123_card _ (starNode_mem _ n)) m) =
      col (slotTet (starNode star0123 n) (star0123_card _ (starNode_mem _ n)) m) :=
  h _ (fun e => hm ((slotTet0123_iff n m).1 e))

include h in
/-- The tetrahedron colours of the unglued slots of the root do not read the colour of `0123`. -/
lemma indep_h0_0123 (o : Finset (Fin 6) → ℤ) (m : Fin 5)
    (hm : (tree0123.toGlue star0123_card col' o).kid root0123 m = none) :
    (tree0123.toGlue star0123_card col' o).I root0123 m = (tree0123.toGlue star0123_card col o).I root0123 m := by
  rw [kid_eq_none0123] at hm
  exact agree_slot0123 col col' h root0123 m (fun e => hm ⟨rfl, e⟩)

include h in
/-- The child glued into the root has no glued slot, and its tetrahedron colours off its glued slot do not read the
colour of `0123`. -/
lemma indep_h1_0123 (o : Finset (Fin 6) → ℤ) (m : Fin 5) (c : Fin #star0123) (m' : Fin 5) (xl xu : Bool)
    (hk : (tree0123.toGlue star0123_card col' o).kid root0123 m = some (c, m', xl, xu)) :
    (∀ m'', (tree0123.toGlue star0123_card col' o).kid c m'' = none) ∧
      ∀ m'', m'' ≠ m' → (tree0123.toGlue star0123_card col' o).I c m'' =
        (tree0123.toGlue star0123_card col o).I c m'' := by
  have hsome : ((tree0123.toGlue star0123_card col' o).kid root0123 m).isSome := by rw [hk]; rfl
  rw [kid_isSome0123] at hsome
  obtain ⟨-, hm0⟩ := hsome
  obtain ⟨hkid, htet⟩ := tree0123.toGlue_kid star0123_card col' o hk
  have hcr : c ≠ root0123 := fun e => hkid.1 (by rw [e]; exact starNode_root0123)
  have hm' : m' = 0 := by
    refine (slotTet0123_iff c m').1 ?_
    rw [htet, hm0]
    exact slotTet0123_zero root0123
  refine ⟨fun m'' => ?_, fun m'' hm'' => ?_⟩
  · rw [kid_eq_none0123]
    exact fun h' => hcr h'.1
  · exact agree_slot0123 col col' h c m'' (fun e => hm'' (e.trans hm'.symm))

include h in
/-- **The glued word of the star of `0123` does not read the colour of `0123`**: colourings that agree off `0123` give
the same glued word. -/
lemma glueWord_tree0123_indep (o : Finset (Fin 6) → ℤ) (θ : ℝ) :
    (tree0123.toGlue star0123_card col' o).glueWord θ 2 root0123 =
      (tree0123.toGlue star0123_card col o).glueWord θ 2 root0123 := by
  have htri := agree_tri0123 col col' h
  refine GlueTree.glueWord_two_congr (tree0123.toGlue star0123_card col' o) (tree0123.toGlue star0123_card col o)
    (fun n => rfl) (fun n m => rfl)
    (fun n x y z => (StarTree.revJ_vertJ_congr col htri _ (star0123_card _ (starNode_mem _ n)) x y z).symm) θ root0123
    (fun m hm => indep_h0_0123 col col' h o m hm)
    (fun m c m' xl xu hk => indep_h1_0123 col col' h o m c m' xl xu hk)

end indep0123

/-! #### The glued slot of the root and its assignments -/

section glueSlot0123

/-- The one glued slot of `tree0123`: the slot `0` of the root, at `0123`. -/
noncomputable def treeE0123 : Finset (Fin #star0123 × Fin 5) := {(root0123, 0)}

/-- Membership in `treeE0123`. -/
lemma mem_treeE0123 {x : Fin #star0123 × Fin 5} : x ∈ treeE0123 ↔ x = (root0123, 0) := by
  simp [treeE0123]

variable (col : Finset (Fin 6) → ℕ) (o : Finset (Fin 6) → ℤ)

/-- The slots of the root holding a child: `{0}`. -/
lemma kidSet_root0123 : (tree0123.toGlue star0123_card col o).kidSet root0123 = {0} := by
  rw [kidSet_tree0123]; simp

/-- **The glued slots of the glued tree at depth two** are `treeE0123`. -/
lemma subE_tree0123 : (tree0123.toGlue star0123_card col o).subE 2 root0123 = treeE0123 := by
  have hk := kidSet_root0123 col o
  have h1 : ∀ m ∈ ({0} : Finset (Fin 5)),
      (tree0123.toGlue star0123_card col o).subE 1 ((tree0123.toGlue star0123_card col o).child root0123 m) = ∅ := by
    intro m hm
    have hmem : m ∈ (tree0123.toGlue star0123_card col o).kidSet root0123 := by rw [hk]; exact hm
    have hc := (tree0123.toGlue_child star0123_card col o hmem).1
    have hcr : (tree0123.toGlue star0123_card col o).child root0123 m ≠ root0123 := fun e =>
      hc (by rw [e]; exact starNode_root0123)
    simp [GlueTree.subE, kidSet_tree0123, hcr]
  have h2 : (({0} : Finset (Fin 5)).biUnion fun m =>
      (tree0123.toGlue star0123_card col o).subE 1 ((tree0123.toGlue star0123_card col o).child root0123 m)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨m, hm, hx⟩ := hx
    rw [h1 m hm] at hx
    simp at hx
  show (tree0123.toGlue star0123_card col o).subE (1 + 1) root0123 = treeE0123
  rw [GlueTree.subE, hk, h2, Finset.union_empty]
  simp [treeE0123]

/-- The tetrahedron of the glued slot is `0123`. -/
lemma starTet_root0123 : starTet star0123_card (root0123, 0) = {0, 1, 2, 3} := by
  show slotTet (starNode star0123 root0123) (star0123_card _ (starNode_mem _ root0123)) 0 = _
  exact slotTet0123_zero root0123

/-- **The colouring of an assignment to the glued slot**: the assigned colour on `0123`, `col` elsewhere. -/
lemma colE_treeE0123 (e' : Fin #star0123 × Fin 5 → ℕ) (F : Finset (Fin 6)) :
    colE star0123_card col treeE0123 e' F = if F = {0, 1, 2, 3} then e' (root0123, 0) else col F := by
  classical
  unfold colE
  by_cases h : ∃ x ∈ treeE0123, starTet star0123_card x = F
  · simp only [h, ↓reduceDIte]
    have hsp := Classical.choose_spec h
    generalize Classical.choose h = x at hsp ⊢
    obtain ⟨hx, hF⟩ := hsp
    have hx' : x = (root0123, 0) := mem_treeE0123.1 hx
    subst hx'
    rw [starTet_root0123] at hF
    subst hF
    simp
  · simp only [h, ↓reduceDIte]
    have h1 : F ≠ {0, 1, 2, 3} := fun e => h ⟨(root0123, 0), mem_treeE0123.2 rfl, by rw [starTet_root0123, e]⟩
    simp [h1]

/-- The assignment of the colour `t` to the glued slot, `0` elsewhere. -/
noncomputable def gE0 (t : ℕ) : Fin #star0123 × Fin 5 → ℕ := fun x => if x = (root0123, 0) then t else 0

/-- The assignment `gE0 t` at the glued slot. -/
lemma gE0_apply (t : ℕ) : gE0 t (root0123, 0) = t := by simp [gE0]

/-- **A sum over the assignments of colours below the level to the glued slot** is the sum over the colours. -/
lemma sum_asgn_treeE0123 (n : ℕ) (φ : (Fin #star0123 × Fin 5 → ℕ) → ℂ) :
    ∑ e ∈ asgn treeE0123 (fun _ => range n) 0, φ e = ∑ t ∈ range n, φ (gE0 t) := by
  have hleft : ∀ e ∈ asgn treeE0123 (fun _ => range n) 0, gE0 (e (root0123, 0)) = e := by
    intro e he
    funext x
    by_cases hx : x ∈ treeE0123
    · rw [mem_treeE0123.1 hx, gE0_apply]
    · have hx' : x ≠ (root0123, 0) := fun e => hx (mem_treeE0123.2 e)
      have : gE0 (e (root0123, 0)) x = 0 := by simp [gE0, hx']
      rw [this, asgn_off he hx]
  refine Finset.sum_nbij' (fun e => e (root0123, 0)) (fun t => gE0 t) ?_ ?_ hleft ?_ ?_
  · intro e he
    exact asgn_on he (mem_treeE0123.2 rfl)
  · intro t ht
    simp only [asgn, Fintype.mem_piFinset]
    intro x
    by_cases hx : x ∈ treeE0123
    · simp only [hx, ↓reduceIte]
      rw [mem_treeE0123.1 hx, gE0_apply]
      exact ht
    · have hx' : x ≠ (root0123, 0) := fun e => hx (mem_treeE0123.2 e)
      simp only [hx, ↓reduceIte, Finset.mem_singleton]
      simp [gE0, hx']
  · intro t ht
    exact gE0_apply t
  · intro e he
    rw [hleft e he]

end glueSlot0123

/-! ### The triads of the nodes of the star of `0123` -/

/-- **The two triads of a slot of a coloured node** (in the glued frame), at the colour `w` of its tetrahedron. -/
abbrev SlotQ (r : ℕ) (J : Finset (Fin 5) → ℕ) (m : Fin 5) (w : ℕ) : Prop :=
  qAdm r (slotLow J m).1 (slotLow J m).2 w ∧ qAdm r (slotUp J m).1 (slotUp J m).2 w

/-- **The two triads of the tetrahedron of the slot `m` of `s`** at the colour `w`: its faces opposite the first and the
third and the second and the fourth vertex, with `w`. -/
def TetQ (r : ℕ) (col : Finset (Fin 6) → ℕ) (s : Finset (Fin 6)) (h : #s = 5) (m : Fin 5) (w : ℕ) : Prop :=
  qAdm r (col (tetFace s h m 1)) (col (tetFace s h m 3)) w ∧ qAdm r (col (tetFace s h m 0)) (col (tetFace s h m 2)) w

/-- The triads of a slot of the node of a 4-simplex are those of its tetrahedron. -/
lemma slotQ_iff_tetQ {r : ℕ} (col : Finset (Fin 6) → ℕ) (s : Finset (Fin 6)) (h : #s = 5) (m : Fin 5) (w : ℕ) :
    SlotQ r (revJ (vertJ col s h)) m w ↔ TetQ r col s h m w := by
  unfold TetQ SlotQ
  rw [slotLow_vert, slotUp_vert]
  split_ifs
  · exact ⟨fun ⟨a, b⟩ => ⟨qAdm_swap.1 a, qAdm_swap.1 b⟩, fun ⟨a, b⟩ => ⟨qAdm_swap.1 a, qAdm_swap.1 b⟩⟩
  · exact Iff.rfl

/-- The triads of a tetrahedron depend on the tetrahedron alone. -/
lemma tetQ_congr_tet {r : ℕ} {col : Finset (Fin 6) → ℕ} {s s' : Finset (Fin 6)} (h : #s = 5) (h' : #s' = 5)
    {m m' : Fin 5} (hts : slotTet s h m = slotTet s' h' m') (w : ℕ) : TetQ r col s h m w ↔ TetQ r col s' h' m' w := by
  unfold TetQ
  simp only [tetFace_congr h h' hts]

/-- The triads of a tetrahedron read only the colours of the triangles. -/
lemma tetQ_congr_col {r : ℕ} {col col' : Finset (Fin 6) → ℕ} (hc : ∀ F, #F = 3 → col F = col' F) {s : Finset (Fin 6)}
    (h : #s = 5) (m : Fin 5) (w : ℕ) : TetQ r col s h m w ↔ TetQ r col' s h m w := by
  have hf : ∀ j, col (tetFace s h m j) = col' (tetFace s h m j) := fun j => hc _ (card_tetFace' h m j)
  unfold TetQ
  simp only [hf]

/-- The triads of the tetrahedron of the slot `m` of a nonzero weight tetrahedron are admissible. -/
lemma slotQ_of_weight0123 {r : ℕ} (col' : Finset (Fin 6) → ℕ) (n : Fin #star0123) (m : Fin 5)
    (hw0 : cyTetWeight r col' (slotTet (starNode star0123 n) (star0123_card _ (starNode_mem _ n)) m) ≠ 0) :
    SlotQ r (revJ (vertJ col' (starNode star0123 n) (star0123_card _ (starNode_mem _ n)))) m
      (revI (vertI col' (starNode star0123 n) (star0123_card _ (starNode_mem _ n))) m) := by
  have key := tree0123.cyTetWeight_slot (r := r) star0123_card col' (o33 1) n m col' (fun _ _ => rfl)
  have hY : (tlDelta r (col' (slotTet (starNode star0123 n) (star0123_card _ (starNode_mem _ n)) m)) /
      (tlTheta r ((tree0123.toGlue star0123_card col' (o33 1)).src n m).1
          ((tree0123.toGlue star0123_card col' (o33 1)).src n m).2
          (col' (slotTet (starNode star0123 n) (star0123_card _ (starNode_mem _ n)) m)) *
        tlTheta r ((tree0123.toGlue star0123_card col' (o33 1)).tgt n m).1
          ((tree0123.toGlue star0123_card col' (o33 1)).tgt n m).2
          (col' (slotTet (starNode star0123 n) (star0123_card _ (starNode_mem _ n)) m))) : ℝ) ≠ 0 := by
    intro h0
    apply hw0
    have : ((cyTetWeight r col' (slotTet (starNode star0123 n) (star0123_card _ (starNode_mem _ n)) m) : ℝ) : ℂ) = 0 := by
      rw [key, h0]; simp
    exact_mod_cast this
  obtain ⟨-, hth⟩ := div_ne_zero_iff.1 hY
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hth
  have q1 := qAdm_of_tlTheta_ne h1
  have q2 := qAdm_of_tlTheta_ne h2
  simp only [GlueTree.src, GlueTree.tgt, NodeKind.slotSrc, NodeKind.slotTgt] at q1 q2
  by_cases hr : ((tree0123.toGlue star0123_card col' (o33 1)).kind n).refl = true
  · simp only [hr, ↓reduceIte] at q1 q2
    exact ⟨q2, q1⟩
  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at q1 q2
    exact ⟨q1, q2⟩

/-- A slot other than the slot `0` of a node of the star of `0123` is the slot of an outer tetrahedron of the star of
`45`, at one of its slots `0, 1`. -/
lemma before_outer (n : Fin #star0123) (m : Fin 5) (hm : m ≠ 0) :
    ∃ n' : Fin #star45, ∃ m' : Fin 5, (m' : ℕ) < 2 ∧
      slotTet (starNode star45 n') (star45_card _ (starNode_mem _ n')) m' =
        slotTet (starNode star0123 n) (star0123_card _ (starNode_mem _ n)) m := by
  rcases node_cases0123 n with e | e <;> rw [slotTet_eq_of_eq e _ (by decide) m]
  · rw [slotTet_b4]
    fin_cases m
    · exact absurd rfl hm
    · obtain ⟨n', hn'⟩ := exists_starNode (S := star45) (s := {0, 1, 2, 4, 5}) (by decide)
      refine ⟨n', 0, by decide, ?_⟩
      rw [slotTet_eq_of_eq hn' _ (by decide) 0, slotTet_n4]; decide
    · obtain ⟨n', hn'⟩ := exists_starNode (S := star45) (s := {0, 1, 3, 4, 5}) (by decide)
      refine ⟨n', 0, by decide, ?_⟩
      rw [slotTet_eq_of_eq hn' _ (by decide) 0, slotTet_n3]; decide
    · obtain ⟨n', hn'⟩ := exists_starNode (S := star45) (s := {0, 2, 3, 4, 5}) (by decide)
      refine ⟨n', 0, by decide, ?_⟩
      rw [slotTet_eq_of_eq hn' _ (by decide) 0, slotTet_n2]; decide
    · obtain ⟨n', hn'⟩ := exists_starNode (S := star45) (s := {1, 2, 3, 4, 5}) (by decide)
      refine ⟨n', 0, by decide, ?_⟩
      rw [slotTet_eq_of_eq hn' _ (by decide) 0, slotTet_n1]; decide
  · rw [slotTet_b5]
    fin_cases m
    · exact absurd rfl hm
    · obtain ⟨n', hn'⟩ := exists_starNode (S := star45) (s := {0, 1, 2, 4, 5}) (by decide)
      refine ⟨n', 1, by decide, ?_⟩
      rw [slotTet_eq_of_eq hn' _ (by decide) 1, slotTet_n4]; decide
    · obtain ⟨n', hn'⟩ := exists_starNode (S := star45) (s := {0, 1, 3, 4, 5}) (by decide)
      refine ⟨n', 1, by decide, ?_⟩
      rw [slotTet_eq_of_eq hn' _ (by decide) 1, slotTet_n3]; decide
    · obtain ⟨n', hn'⟩ := exists_starNode (S := star45) (s := {0, 2, 3, 4, 5}) (by decide)
      refine ⟨n', 1, by decide, ?_⟩
      rw [slotTet_eq_of_eq hn' _ (by decide) 1, slotTet_n2]; decide
    · obtain ⟨n', hn'⟩ := exists_starNode (S := star45) (s := {1, 2, 3, 4, 5}) (by decide)
      refine ⟨n', 1, by decide, ?_⟩
      rw [slotTet_eq_of_eq hn' _ (by decide) 1, slotTet_n1]; decide

/-- A proper subset of a tetrahedron other than `0123` is not `0123`. -/
lemma ne_0123_of_subset {T F : Finset (Fin 6)} (hT : #T = 4) (hne : T ≠ {0, 1, 2, 3}) (hF : F ⊆ T) :
    F ≠ {0, 1, 2, 3} := by
  intro e
  subst e
  exact hne (Finset.eq_of_subset_of_card_le hF (by rw [hT]; decide)).symm

/-- **The triads of a slot `0` or `1` of the star of `45`** from the outer triads, for a colouring that agrees with the
outer colours on the faces of that tetrahedron. -/
lemma slotQ_lt2' {r : ℕ} {c col' : Finset (Fin 6) → ℕ} (hout : star45OutAdm r c) (n' : Fin #star45) (m' : Fin 5)
    (hm' : (m' : ℕ) < 2)
    (hcol : ∀ F ⊆ slotTet (starNode star45 n') (star45_card _ (starNode_mem _ n')) m', col' F = c F) :
    SlotQ r (revJ (vertJ col' (starNode star45 n') (star45_card _ (starNode_mem _ n')))) m'
      (revI (vertI col' (starNode star45 n') (star45_card _ (starNode_mem _ n'))) m') := by
  obtain ⟨hL, hU, hI⟩ := slot_congr_col (star45_card _ (starNode_mem _ n')) (col := c) (col' := col') m' hcol
  unfold SlotQ
  rw [hL, hU, hI]
  have ho := hout (starNode star45 n') (starNode_mem _ n')
  fin_cases m'
  · exact ⟨ho.1, ho.2.1⟩
  · exact ⟨ho.2.2.1, ho.2.2.2⟩
  all_goals simp at hm'

/-- **The triads of the outer slots of the nodes of the star of `0123`** from the outer triads of the star of `45`. -/
lemma slotQ_outer0123 {r : ℕ} {c col' : Finset (Fin 6) → ℕ} (hout : star45OutAdm r c)
    (hcol : ∀ F, F ≠ {0, 1, 2, 3} → col' F = c F) (n : Fin #star0123) (m : Fin 5) (hm : m ≠ 0) :
    SlotQ r (revJ (vertJ col' (starNode star0123 n) (star0123_card _ (starNode_mem _ n)))) m
      (revI (vertI col' (starNode star0123 n) (star0123_card _ (starNode_mem _ n))) m) := by
  obtain ⟨n', m', hm', ht⟩ := before_outer n m hm
  have hne : slotTet (starNode star45 n') (star45_card _ (starNode_mem _ n')) m' ≠ {0, 1, 2, 3} := by
    rw [ht]; exact fun e => hm ((slotTet0123_iff n m).1 e)
  have h1 := slotQ_lt2' hout n' m' hm'
    (fun F hF => hcol F (ne_0123_of_subset (card_slotTet _ _ m') hne hF))
  have h2 := (slotQ_iff_tetQ col' _ _ m' _).1 h1
  rw [revI_vertI_apply, ht] at h2
  refine (slotQ_iff_tetQ col' _ _ m _).2 ?_
  rw [revI_vertI_apply]
  exact (tetQ_congr_tet _ _ ht.symm _).2 h2

/-- The triads of the slot `0` of a node, from those of the tetrahedron `0123` at the root. -/
lemma slot0_of_rootTetQ {r : ℕ} {c : Finset (Fin 6) → ℕ} {w : ℕ}
    (hq : TetQ r c (starNode star0123 root0123) (star0123_card _ (starNode_mem _ root0123)) 0 w)
    (n : Fin #star0123) :
    SlotQ r (revJ (vertJ (Function.update c {0, 1, 2, 3} w) (starNode star0123 n) (star0123_card _ (starNode_mem _ n)))) 0
      (revI (vertI (Function.update c {0, 1, 2, 3} w) (starNode star0123 n) (star0123_card _ (starNode_mem _ n))) 0) := by
  refine (slotQ_iff_tetQ _ _ _ 0 _).2 ?_
  rw [revI_vertI_apply, slotTet0123_zero, Function.update_self]
  have e0 : slotTet (starNode star0123 n) (star0123_card _ (starNode_mem _ n)) 0 =
      slotTet (starNode star0123 root0123) (star0123_card _ (starNode_mem _ root0123)) 0 := by
    rw [slotTet0123_zero, slotTet0123_zero]
  refine (tetQ_congr_tet _ _ e0 w).2 ?_
  refine (tetQ_congr_col (fun F hF => ?_) _ _ w).2 hq
  refine Function.update_of_ne (fun e => ?_) _ _
  subst e
  revert hF
  decide

/-- **The ten triads of every node of the star of `0123`** from the outer triads and those of the slot `0`. -/
lemma nodeQAdm0123 {r : ℕ} {c col' : Finset (Fin 6) → ℕ} (hout : star45OutAdm r c)
    (hcol : ∀ F, F ≠ {0, 1, 2, 3} → col' F = c F) (n : Fin #star0123)
    (h0 : SlotQ r (revJ (vertJ col' (starNode star0123 n) (star0123_card _ (starNode_mem _ n)))) 0
      (revI (vertI col' (starNode star0123 n) (star0123_card _ (starNode_mem _ n))) 0)) :
    Net15jQAdm r (revJ (vertJ col' (starNode star0123 n) (star0123_card _ (starNode_mem _ n))))
      (revI (vertI col' (starNode star0123 n) (star0123_card _ (starNode_mem _ n)))) := by
  rw [net15jQAdm_iff_slots]
  intro m
  by_cases hm : m = 0
  · subst hm
    exact h0
  · exact slotQ_outer0123 hout hcol n m hm

/-! ### The geometry of the glued tree of `0123` -/

/-- The tetrahedron a node of the star of `0123` shares with its parent. -/
lemma upTet_tree0123 (c : Fin #star0123) : tree0123.upTet c = starNode star0123 c ∩ {0, 1, 2, 3, 4} := rfl

/-- The child `01235` shares `0123` with its parent. -/
lemma upTet_child0123 {c : Fin #star0123} (hc : starNode star0123 c ≠ {0, 1, 2, 3, 4}) :
    tree0123.upTet c = {0, 1, 2, 3} := by
  rw [upTet_tree0123]
  rcases node_cases0123 c with e | e
  · exact absurd e hc
  · rw [e]; decide

/-- The parent of a node other than the root is the root. -/
lemma parentIdx_tree0123 {c : Fin #star0123} (hc : starNode star0123 c ≠ {0, 1, 2, 3, 4}) :
    tree0123.parentIdx c = root0123 :=
  root0123_unique ((tree0123.starNode_parentIdx hc).trans rfl)

/-- The slot of the child at the tetrahedron it shares with its parent is `0`. -/
lemma cslot0123 {c : Fin #star0123} (hc : starNode star0123 c ≠ {0, 1, 2, 3, 4}) :
    tree0123.cslot star0123_card c = 0 := by
  have h := slotTet_slotOf (starNode star0123 c) (star0123_card _ (starNode_mem _ c)) (t := tree0123.upTet c)
    (by rw [upTet_tree0123]; exact Finset.inter_subset_left) (tree0123.parent_tet _ (starNode_mem _ c) hc)
  exact (slotTet0123_iff c (tree0123.cslot star0123_card c)).1 (h.trans (upTet_child0123 hc))

/-- The slot of the parent at the tetrahedron it shares with the child is `0`. -/
lemma pslot0123 {c : Fin #star0123} (hc : starNode star0123 c ≠ {0, 1, 2, 3, 4}) :
    tree0123.pslot star0123_card c = 0 := by
  have hp := parentIdx_tree0123 hc
  have hsub : tree0123.upTet c ⊆ starNode star0123 (tree0123.parentIdx c) := by
    rw [hp, starNode_root0123, upTet_child0123 hc]; decide
  have h := slotTet_slotOf (starNode star0123 (tree0123.parentIdx c))
    (star0123_card _ (starNode_mem _ (tree0123.parentIdx c))) (t := tree0123.upTet c) hsub
    (tree0123.parent_tet _ (starNode_mem _ c) hc)
  exact (slotTet0123_iff (tree0123.parentIdx c) (tree0123.pslot star0123_card c)).1
    (h.trans (upTet_child0123 hc))

/-- **The glued tree of `0123` has no crossing**: both slots at `0123` have the same parity. -/
lemma xUp0123 {c : Fin #star0123} (hc : starNode star0123 c ≠ {0, 1, 2, 3, 4}) :
    tree0123.xUp star0123_card c = false := by
  unfold StarTree.xUp
  rw [pslot0123 hc, cslot0123 hc]
  decide

/-! ### The nodes of the glued tree of `0123` on an assignment -/

/-- **The closed node of the glued tree of `0123` on the assignment of a colouring** is its Crane–Yetter vertex. -/
lemma vVal_node0123 {r : ℕ} (hr : 2 ≤ r) {c : Finset (Fin 6) → ℕ} (hout : star45OutAdm r c)
    (Cw Ct : Finset (Fin 6) → ℕ) (o : Finset (Fin 6) → ℤ)
    (hag : ∀ F, F ≠ {0, 1, 2, 3} → Ct F = Cw F) (hCt : ∀ F, Ct F ≤ r - 2)
    (hcol : ∀ F, F ≠ {0, 1, 2, 3} → Ct F = c F) (hw : cyTetWeight r Ct {0, 1, 2, 3} ≠ 0) (n : Fin #star0123) :
    tree0123.vVal star0123_card Cw o (-(Real.pi / r)) (tree0123.gOf star0123_card Cw o Ct) n =
      cyVertexAt r Ct (starNode star0123 n) (o (starNode star0123 n)) := by
  have hQ : ∀ n : Fin #star0123, Net15jQAdm r
      (revJ (vertJ Ct (starNode star0123 n) (star0123_card _ (starNode_mem _ n))))
      (revI (vertI Ct (starNode star0123 n) (star0123_card _ (starNode_mem _ n)))) := fun n =>
    nodeQAdm0123 hout hcol n (slotQ_of_weight0123 Ct n 0 (by rw [slotTet0123_zero]; exact hw))
  have htri := agree_tri0123 Cw Ct hag
  have hadm : ∀ n : Fin #star0123, Net15jAdmissible ((tree0123.toGlue star0123_card Cw o).J n)
      (revI (vertI Ct (starNode star0123 n) (star0123_card _ (starNode_mem _ n)))) := fun n =>
    (StarTree.net15jAdmissible_congr (StarTree.revJ_vertJ_congr Cw htri (starNode star0123 n)
      (star0123_card _ (starNode_mem _ n)))).2 (net15jAdmissible_of_qAdm (hQ n))
  have hinv : ((tree0123.toGlue star0123_card Cw o).kind n).inv = true ↔ o (starNode star0123 n) ≠ 1 := by
    show decide (o (starNode star0123 n) ≠ 1) = true ↔ _
    exact decide_eq_true_iff
  have hJ : ∀ F, revJ (vertJ Ct (starNode star0123 n) (star0123_card _ (starNode_mem _ n))) F ≤ r - 2 := fun F => by
    rw [revJ_vertJ_apply]; exact hCt _
  have hI : ∀ m, revI (vertI Ct (starNode star0123 n) (star0123_card _ (starNode_mem _ n))) m ≤ r - 2 := fun m => by
    rw [revI_vertI_apply]; exact hCt _
  have hx : starNode star0123 n = tree0123.root ∨ tree0123.xUp star0123_card n = false := by
    rcases node_cases0123 n with e | e
    · exact Or.inl e
    · exact Or.inr (xUp0123 (by rw [e]; decide))
  have hagree : ∀ m, Ct (slotTet (starNode star0123 n) (star0123_card _ (starNode_mem _ n)) m) =
      Cw (slotTet (starNode star0123 n) (star0123_card _ (starNode_mem _ n)) m) ∨
        m ∈ (tree0123.toGlue star0123_card Cw o).kidSet n ∨
          (starNode star0123 n ≠ tree0123.root ∧ m = tree0123.cslot star0123_card n) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      by_cases hn : n = root0123
      · subst hn
        right; left
        rw [kidSet_root0123]; simp
      · right; right
        have hne : starNode star0123 n ≠ {0, 1, 2, 3, 4} := fun e => hn (root0123_unique e)
        exact ⟨hne, (cslot0123 hne).symm⟩
    · left
      exact agree_slot0123 Cw Ct hag n m hm
  exact tree0123.vVal_gOf' star0123_card Cw o hpm0123 hr Ct n hx htri hagree hadm hinv hJ hI (hQ n)

/-! ### The weight of the star of `0123` -/

/-- A product over the nodes of the star of `0123` is the product over its two 4-simplices. -/
lemma prod_starNode0123 (f : Finset (Fin 6) → ℂ) :
    ∏ n : Fin #star0123, f (starNode star0123 n) = f {0, 1, 2, 3, 4} * f {0, 1, 2, 3, 5} := by
  have h : ∏ n : Fin #star0123, f (starNode star0123 n) = ∏ s ∈ star0123, f s := by
    rw [← Finset.prod_coe_sort star0123 f]
    exact Fintype.prod_equiv star0123.equivFin.symm _ _ (fun n => rfl)
  rw [h]
  unfold star0123
  rw [Finset.prod_insert (by decide), Finset.prod_singleton]

/-- **The weight of the star of `0123`**: the weight of the tetrahedron `0123` and the vertices of `01234`, `01235`. -/
lemma cyStarW_0123 (r : ℕ) (o : Finset (Fin 6) → ℤ) (col : Finset (Fin 6) → ℕ) :
    cyStarW r {0, 1, 2, 3} {0, 1, 2, 3}ᶜ o col = (cyTetWeight r col {0, 1, 2, 3} : ℂ) *
      (cyVertexAt r col {0, 1, 2, 3, 4} (o {0, 1, 2, 3, 4}) * cyVertexAt r col {0, 1, 2, 3, 5} (o {0, 1, 2, 3, 5})) := by
  rw [cyStarW, starFaces_0123_three, starFaces_0123_four, union_compl_fin6, compl_0123, prod_empty,
    prod_singleton, prod_insert (by decide), prod_singleton]
  have e4 : (univ : Finset (Fin 6)).erase 4 = {0, 1, 2, 3, 5} := by decide
  have e5 : (univ : Finset (Fin 6)).erase 5 = {0, 1, 2, 3, 4} := by decide
  rw [e4, e5]
  ring

/-- **The local sum of the star of `0123`** is the sum over the colour of `0123` of the weight of the star. -/
lemma star33Sum_0123_eq (r : ℕ) (c : Finset (Fin 6) → ℕ) :
    star33Sum r {0, 1, 2, 3} 1 c = ∑ x ∈ range (r - 1),
      cyStarW r {0, 1, 2, 3} {0, 1, 2, 3}ᶜ (o33 1) (Function.update c {0, 1, 2, 3} x) := by
  have key := sum_pi_insert_gen (M := ℂ) (S := ∅) (a := ({0, 1, 2, 3} : Finset (Fin 6))) (Finset.notMem_empty _)
    (fun _ => range (r - 1)) (fun g => cyStarW r {0, 1, 2, 3} {0, 1, 2, 3}ᶜ (o33 1)
      (glueCol ∅ (insert {0, 1, 2, 3} ∅) c g))
  rw [star33Sum, cyStarLocal, starCol_0123, key, pi_empty, sum_singleton]
  refine sum_congr rfl fun x _ => ?_
  have hg : ∀ g, glueCol ∅ (insert {0, 1, 2, 3} ∅) c (Function.update g {0, 1, 2, 3} x) =
      Function.update c {0, 1, 2, 3} x := by
    intro g
    funext F
    simp only [glueCol, mem_insert, Finset.notMem_empty, or_false, Function.update_apply]
    split_ifs <;> simp_all
  rw [hg]

/-- **One term of the sum of the glued word**: the weight of `0123` at the colour of an assignment times the closed
nodes on its channels is the weight of the colouring. -/
lemma term_eq0123 {r : ℕ} (hr : 2 ≤ r) {c : Finset (Fin 6) → ℕ} (hout : star45OutAdm r c)
    (Cw Ct : Finset (Fin 6) → ℕ) (o : Finset (Fin 6) → ℤ) (g : Fin #star0123 × Fin 5 → ℕ)
    (hag : ∀ F, F ≠ {0, 1, 2, 3} → Ct F = Cw F) (hCt : ∀ F, Ct F ≤ r - 2)
    (hcol : ∀ F, F ≠ {0, 1, 2, 3} → Ct F = c F)
    (hcolE : colE star0123_card Cw treeE0123 g = Ct) (hgE : ∀ x ∈ treeE0123, g x = Ct (starTet star0123_card x)) :
    (∏ x ∈ treeE0123, (cyTetWeight r (colE star0123_card Cw treeE0123 g) (starTet star0123_card x) : ℂ)) *
      ∏ n : Fin #star0123, tree0123.vVal star0123_card Cw o (-(Real.pi / r))
        (fun x => if x ∈ treeE0123 then (tree0123.toGlue star0123_card Cw o).pairOf x (g x) else (0, 0)) n =
    cyStarW r {0, 1, 2, 3} {0, 1, 2, 3}ᶜ o Ct := by
  have hg : (fun x => if x ∈ treeE0123 then (tree0123.toGlue star0123_card Cw o).pairOf x (g x) else (0, 0)) =
      tree0123.gOf star0123_card Cw o Ct := by
    funext x
    by_cases hx : x ∈ treeE0123
    · have hk : x.2 ∈ (tree0123.toGlue star0123_card Cw o).kidSet x.1 := by
        rw [mem_treeE0123.1 hx, kidSet_root0123]; simp
      simp only [StarTree.gOf, hx, hk, ↓reduceIte, GlueTree.pairOf, hgE x hx]
      rfl
    · have hk : ¬ x.2 ∈ (tree0123.toGlue star0123_card Cw o).kidSet x.1 := by
        intro hk
        apply hx
        rw [kidSet_tree0123] at hk
        by_cases hn : x.1 = root0123
        · simp only [hn, ↓reduceIte, Finset.mem_singleton] at hk
          exact mem_treeE0123.2 (Prod.ext hn hk)
        · simp [hn] at hk
      simp only [StarTree.gOf, hx, hk, ↓reduceIte]
  have hprodE : ∏ x ∈ treeE0123, (cyTetWeight r Ct (starTet star0123_card x) : ℂ) =
      (cyTetWeight r Ct {0, 1, 2, 3} : ℂ) := by
    rw [treeE0123, Finset.prod_singleton, starTet_root0123]
  rw [hcolE, hg, hprodE, cyStarW_0123]
  by_cases hW : cyTetWeight r Ct {0, 1, 2, 3} ≠ 0
  · rw [Finset.prod_congr rfl (fun n _ => vVal_node0123 hr hout Cw Ct o hag hCt hcol hW n),
      prod_starNode0123 (fun s => cyVertexAt r Ct s (o s))]
  · have h0 : cyTetWeight r Ct {0, 1, 2, 3} = 0 := not_not.1 hW
    simp [h0]

/-! ### The glued word of the star of `0123` as a sum over the colour of `0123` -/

/-- The triads of the tetrahedron `0123` at the root, at a colour `w`. -/
abbrev RootTetQ (r : ℕ) (c : Finset (Fin 6) → ℕ) (w : ℕ) : Prop :=
  TetQ r c (starNode star0123 root0123) (star0123_card _ (starNode_mem _ root0123)) 0 w

/-- A colour with admissible triads is within the level. -/
lemma rootTetQ_le {r : ℕ} {c : Finset (Fin 6) → ℕ} {w : ℕ} (h : RootTetQ r c w) : w ≤ r - 2 := by
  have := h.1
  unfold qAdm Lightlike.Pentagon.Tri at this
  omega

/-- A node of the glued tree glued into the root by the slot `0` is not the root, and its slot at `0123` is `0`. -/
lemma kid_data0123 {col : Finset (Fin 6) → ℕ} {o : Finset (Fin 6) → ℤ} {m : Fin 5} {c' : Fin #star0123}
    {m' : Fin 5} {xl xu : Bool}
    (hk : (tree0123.toGlue star0123_card col o).kid root0123 m = some (c', m', xl, xu)) :
    m = 0 ∧ m' = 0 ∧ c' ≠ root0123 := by
  have hsome : ((tree0123.toGlue star0123_card col o).kid root0123 m).isSome := by rw [hk]; rfl
  rw [kid_isSome0123] at hsome
  obtain ⟨hkid, htet⟩ := tree0123.toGlue_kid star0123_card col o hk
  have hcr : c' ≠ root0123 := fun e => hkid.1 (by rw [e]; exact starNode_root0123)
  refine ⟨hsome.2, ?_, hcr⟩
  refine (slotTet0123_iff c' m').1 ?_
  rw [htet, hsome.2]
  exact slotTet0123_zero root0123

/-- The triads of the legs of a glued slot and of its slot words agree. -/
lemma srcTgtQ_iff {N : ℕ} (G : GlueTree N) (r : ℕ) (n : Fin N) (m : Fin 5) (w : ℕ) :
    (qAdm r (G.src n m).1 (G.src n m).2 w ∧ qAdm r (G.tgt n m).1 (G.tgt n m).2 w) ↔
      (qAdm r (slotLow (G.J n) m).1 (slotLow (G.J n) m).2 w ∧ qAdm r (slotUp (G.J n) m).1 (slotUp (G.J n) m).2 w) := by
  unfold GlueTree.src GlueTree.tgt NodeKind.slotSrc NodeKind.slotTgt
  split_ifs <;> tauto

/-- **The glued word of the star of `0123` is the sum of the weights of the star over the colour of `0123`**, when the
legs of the glued slot have a common channel `w` within the level. -/
lemma closedVal_glue_pos0123 {r : ℕ} (hr3 : 3 ≤ r) {c : Finset (Fin 6) → ℕ} (hc : ∀ F, c F ≤ r - 2)
    (hout : star45OutAdm r c) {w : ℕ} (hq : RootTetQ r c w) :
    closedVal ((tree0123.toGlue star0123_card c (o33 1)).glueWord (-(Real.pi / r)) 2 root0123) =
      ∑ t ∈ range (r - 1), cyStarW r {0, 1, 2, 3} {0, 1, 2, 3}ᶜ (o33 1) (Function.update c {0, 1, 2, 3} t) := by
  have hr : 2 ≤ r := by omega
  have hw : w ≤ r - 2 := rootTetQ_le hq
  set Cw := Function.update c {0, 1, 2, 3} w with hCwd
  have hCw : ∀ F, Cw F ≤ r - 2 := update_le hc hw
  have hag : ∀ F, F ≠ {0, 1, 2, 3} → c F = Cw F := fun F hF => by
    rw [hCwd, Function.update_of_ne hF]
  have hCwc : ∀ F, F ≠ {0, 1, 2, 3} → Cw F = c F := fun F hF => (hag F hF).symm
  rw [glueWord_tree0123_indep Cw c hag (o33 1) (-(Real.pi / r))]
  have h2 : (tree0123.toGlue star0123_card Cw (o33 1)).glueWord (-(Real.pi / r)) 2 root0123 =
      ((tree0123.toGlue star0123_card Cw (o33 1)).kind root0123).word
        ((tree0123.toGlue star0123_card Cw (o33 1)).J root0123) (-(Real.pi / r))
        (fun m => if m ∈ (tree0123.toGlue star0123_card Cw (o33 1)).kidSet root0123 then
          (tree0123.toGlue star0123_card Cw (o33 1)).glueD (-(Real.pi / r)) 2 root0123 m
          else (tree0123.toGlue star0123_card Cw (o33 1)).nodeDumb (-(Real.pi / r)) root0123 m) := by
    unfold GlueTree.glueWord
    rw [glueD_ite]
  rw [h2]
  have hT : ∀ n : Fin #star0123, Net15jAdmissible ((tree0123.toGlue star0123_card Cw (o33 1)).J n)
      ((tree0123.toGlue star0123_card Cw (o33 1)).I n) := fun n =>
    net15jAdmissible_of_qAdm (nodeQAdm0123 hout hCwc n (slot0_of_rootTetQ hq n))
  have hJ : ∀ n s, (tree0123.toGlue star0123_card Cw (o33 1)).J n s ≤ r - 2 := fun n s => by
    show revJ (vertJ Cw (starNode star0123 n) (star0123_card _ (starNode_mem _ n))) s ≤ r - 2
    rw [revJ_vertJ_apply]; exact hCw _
  have hI : ∀ n m, (tree0123.toGlue star0123_card Cw (o33 1)).I n m ≤ r - 2 := fun n m => by
    show revI (vertI Cw (starNode star0123 n) (star0123_card _ (starNode_mem _ n))) m ≤ r - 2
    rw [revI_vertI_apply]; exact hCw _
  have hd : ∀ n : Fin #star0123, tree0123.depth (starNode star0123 n) < 2 := fun n => by
    rcases node_cases0123 n with e | e
    · rw [e, depth0123_root]; norm_num
    · rw [e, depth0123_child]; norm_num
  rw [tree0123.toGlue_closedVal_eq_rangeSum star0123_card Cw (o33 1) hpm0123 hT hr3 hJ hI root0123 starNode_root0123 2 hd,
    subE_tree0123 Cw (o33 1)]
  refine (sum_asgn_treeE0123 (r - 1) _).trans ?_
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  have hCt : ∀ F, Function.update c {0, 1, 2, 3} t F ≤ r - 2 := update_le hc (by omega)
  have hcolE : colE star0123_card Cw treeE0123 (gE0 t) = Function.update c {0, 1, 2, 3} t := by
    funext F
    rw [colE_treeE0123, gE0_apply]
    by_cases hF : F = {0, 1, 2, 3}
    · subst hF; simp
    · simp only [hF, ↓reduceIte, Function.update_of_ne hF]
      exact hCwc F hF
  refine term_eq0123 hr hout Cw (Function.update c {0, 1, 2, 3} t) (o33 1) (gE0 t) ?_ hCt ?_ hcolE ?_
  · intro F hF
    rw [Function.update_of_ne hF]
    exact hCwc F hF |>.symm
  · intro F hF
    rw [Function.update_of_ne hF]
  · intro x hx
    rw [mem_treeE0123.1 hx, gE0_apply, starTet_root0123, Function.update_self]

/-- **The glued word of the star of `0123` is `0`** when the legs of the glued slot have no common channel. -/
lemma closedVal_glue_zero0123 {r : ℕ} (hr3 : 3 ≤ r) {c : Finset (Fin 6) → ℕ} (hc : ∀ F, c F ≤ r - 2)
    (hout : star45OutAdm r c) (hall : ¬ ∃ w, RootTetQ r c w) :
    closedVal ((tree0123.toGlue star0123_card c (o33 1)).glueWord (-(Real.pi / r)) 2 root0123) = 0 := by
  have hr : 2 ≤ r := by omega
  have hsome : ((tree0123.toGlue star0123_card c (o33 1)).kid root0123 0).isSome :=
    (kid_isSome0123 c (o33 1) root0123 0).2 ⟨rfl, rfl⟩
  obtain ⟨⟨c', m', xl, xu⟩, hk⟩ := Option.isSome_iff_exists.1 hsome
  have hfit := tree0123.toGlue_fits star0123_card c (o33 1)
  have hcolc : ∀ F, F ≠ {0, 1, 2, 3} → c F = c F := fun _ _ => rfl
  have hW : (tree0123.toGlue star0123_card c (o33 1)).WeakT r root0123 := by
    refine ⟨fun m hm => ?_, fun m c'' m'' xl' xu' hk' m''' hm''' => ?_⟩
    · rw [kid_eq_none0123] at hm
      refine ⟨GlueTree.slotTri_of_qAdm (slotQ_outer0123 hout hcolc root0123 m (fun e => hm ⟨rfl, e⟩)), ?_⟩
      show revI (vertI c (starNode star0123 root0123) (star0123_card _ (starNode_mem _ root0123))) m ≤ r - 2
      rw [revI_vertI_apply]; exact hc _
    · obtain ⟨-, hm0, hcr⟩ := kid_data0123 hk'
      have hne : m''' ≠ 0 := fun e => hm''' (e.trans hm0.symm)
      refine ⟨(kid_eq_none0123 _ _ _ _).2 (fun h' => hcr h'.1),
        GlueTree.slotTri_of_qAdm (slotQ_outer0123 hout hcolc c'' m''' hne), ?_⟩
      show revI (vertI c (starNode star0123 c'') (star0123_card _ (starNode_mem _ c''))) m''' ≤ r - 2
      rw [revI_vertI_apply]; exact hc _
  have hθ₀ : IsRootAngle r (-(Real.pi / r)) := Or.inr rfl
  have hJ : ∀ n s, (tree0123.toGlue star0123_card c (o33 1)).J n s ≤ r - 2 := fun n s => by
    show revJ (vertJ c (starNode star0123 n) (star0123_card _ (starNode_mem _ n))) s ≤ r - 2
    rw [revJ_vertJ_apply]; exact hc _
  have hno : ∀ i ∈ chanR r ((tree0123.toGlue star0123_card c (o33 1)).src root0123 0).1
        ((tree0123.toGlue star0123_card c (o33 1)).src root0123 0).2,
      ∀ j ∈ chanR r ((tree0123.toGlue star0123_card c (o33 1)).tgt root0123 0).1
        ((tree0123.toGlue star0123_card c (o33 1)).tgt root0123 0).2,
      ((tree0123.toGlue star0123_card c (o33 1)).src root0123 0).1 +
          ((tree0123.toGlue star0123_card c (o33 1)).src root0123 0).2 - 2 * i ≠
        ((tree0123.toGlue star0123_card c (o33 1)).tgt root0123 0).1 +
          ((tree0123.toGlue star0123_card c (o33 1)).tgt root0123 0).2 - 2 * j := by
    intro i hi j hj heq
    apply hall
    simp only [chanR, Finset.mem_filter, Finset.mem_range] at hi hj
    refine ⟨((tree0123.toGlue star0123_card c (o33 1)).src root0123 0).1 +
      ((tree0123.toGlue star0123_card c (o33 1)).src root0123 0).2 - 2 * i, ?_⟩
    have hs : qAdm r ((tree0123.toGlue star0123_card c (o33 1)).src root0123 0).1
        ((tree0123.toGlue star0123_card c (o33 1)).src root0123 0).2
        (((tree0123.toGlue star0123_card c (o33 1)).src root0123 0).1 +
          ((tree0123.toGlue star0123_card c (o33 1)).src root0123 0).2 - 2 * i) := by
      unfold qAdm Lightlike.Pentagon.Tri; omega
    have ht : qAdm r ((tree0123.toGlue star0123_card c (o33 1)).tgt root0123 0).1
        ((tree0123.toGlue star0123_card c (o33 1)).tgt root0123 0).2
        (((tree0123.toGlue star0123_card c (o33 1)).src root0123 0).1 +
          ((tree0123.toGlue star0123_card c (o33 1)).src root0123 0).2 - 2 * i) := by
      unfold qAdm Lightlike.Pentagon.Tri; omega
    have h := (srcTgtQ_iff (tree0123.toGlue star0123_card c (o33 1)) r root0123 0 _).1 ⟨hs, ht⟩
    exact (slotQ_iff_tetQ c _ _ 0 _).1 h
  have key := (tree0123.toGlue star0123_card c (o33 1)).closedVal_glueSlot_zero hfit hW hθ₀ hr3 hJ hk
    (D := fun θ m'' => (tree0123.toGlue star0123_card c (o33 1)).glueD θ 2 root0123 m'')
    (fun θ m'' _ => (tree0123.toGlue star0123_card c (o33 1)).isTLWord_glueD_two hfit hW θ m'')
    (fun m'' _ w => (tree0123.toGlue star0123_card c (o33 1)).entryCont_glueD_two hfit hW hθ₀ hr hJ m'' w) hno
  rw [Function.update_eq_self] at key
  exact key

/-- **The before side as the closed value of the glued word of the star of `0123`.** -/
theorem before_core {r : ℕ} (hr3 : 3 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hout : star45OutAdm r c) :
    star33Sum r {0, 1, 2, 3} 1 c =
      closedVal ((tree0123.toGlue star0123_card c (o33 1)).glueWord (-(Real.pi / r)) 2 root0123) := by
  rw [star33Sum_0123_eq]
  by_cases hex : ∃ w, RootTetQ r c w
  · obtain ⟨w, hw⟩ := hex
    exact (closedVal_glue_pos0123 hr3 hc hout hw).symm
  · rw [closedVal_glue_zero0123 hr3 hc hout hex]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [cyStarW_0123]
    by_cases hw0 : cyTetWeight r (Function.update c {0, 1, 2, 3} t) {0, 1, 2, 3} = 0
    · simp [hw0]
    · exfalso
      apply hex
      refine ⟨t, ?_⟩
      have h := slotQ_of_weight0123 (r := r) (Function.update c {0, 1, 2, 3} t) root0123 0
        (by rw [slotTet0123_zero]; exact hw0)
      have h2 := (slotQ_iff_tetQ _ _ _ 0 _).1 h
      rw [revI_vertI_apply, slotTet0123_zero, Function.update_self] at h2
      refine (tetQ_congr_col (fun F hF => ?_) _ 0 t).1 h2
      refine Function.update_of_ne (fun e => ?_) _ _
      subst e
      revert hF
      decide

/-- **The before side as a glued band word** (new: the before-side analogue of `star24Sum_after_eq_glueBand`; not on the
route list): the local sum of the star of `0123` is the closed value of `wordBefore` at `θ₀ = -π/r`. The glued slot is
uncrossed, so there is no phase. `hout` is assumed as in the after bridge (the vanishing case is
`star24Sum_before_eq_zero_of_not_outAdm`). -/
theorem star24Sum_before_eq_glueBand {r : ℕ} (hr3 : 3 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hout : star45OutAdm r c) :
    star33Sum r {0, 1, 2, 3} 1 c =
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) c wordBefore) := by
  have h : wordBefore = (tree0123.toGlue star0123_card c (o33 1)).glueBand (StarTree.faceLabs star0123_card)
      (StarTree.tetLabs star0123_card) 2 root0123 := rfl
  rw [h, tree0123.eval_glueBand_toGlue star0123_card c (o33 1)]
  exact before_core hr3 c hc hout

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
