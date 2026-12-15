import Lightlike.TuraevViro.Star24AfterGlue
import Lightlike.TuraevViro.Star24BeforeOut
import Lightlike.Diagram.LongCompleteness
import Lightlike.Diagram.LongCompletenessTwisted
import Lightlike.TemperleyLieb.TwistDual
import Lightlike.TuraevViro.Hexagon
import Lightlike.TuraevViro.FreeLoop

/-!
# The 2-4 move at `0123`: the three joins, the free loop and the case identity (statements; QU2 case 0123, steps 3 to 6)

Statements, compiled to check their types. The lemmas that carry the mathematics are `sorry`; the glue is proved from them
(`glueBand_tree45`, `star24Sum_after_eq_sum_term`, `JoinStep.sum_eq` from the plain and twisted cores, `cyN_ne_zero`,
`phase45_eq_split`, and the case theorem `star24_0123_case`). The route (after `star24Sum_after_eq_glueBand`, which
writes the after side as the closed value of one glued band word `word45`, summed over the colours of the inner
triangles `045, 145, 245, 345` and the cotree tetrahedra `0145, 0245, 0345`):

* **(a) three joins.** A join of the cotree tetrahedron `t` along the inner triangle `f` is two applications of long
  completeness (`JoinStep`, each a channel sum of the glued word over the colour of a run with the weight `κ⁻¹`, equal to
  the word with the two end vertices replaced by a 2-cable). Case `0123`: `J1` = tetrahedron `0345` along `345`, `J2` = `0245`
  along `245`, `J3` = `0145` along `145`. The stops of `J1` and `J3` have their legs reversed (the cable passed the one
  crossed slot), so they use the twisted core; `J2` is matched (plain core). The walk and the mirror-match condition are
  the named hypotheses `hwalk`, `hMM` of every `JoinStep`: the numeric MM runs are not proofs.
* **(b) the phases.** The crossed slot's phase `phase45` equals the product of the twist eigenvalues the twisted joins
  need, times a remainder free of the joined colours (`phase45_eq_J1`, `phaseJ1_eq_J3`).
* **(c) the free loop**: the loop of the inner triangle `045`, left after `J3`, is a free loop (`join_loop`).
* **(d) P5**: the isotopy of the closed word left by the joins to the glued word of the before side
  (`closedVal_final_iso`, with the before-side bridge `star24Sum_before_eq_glueBand`).
* **(e) P6**: the normalisation `cyN` and the phases.
* **(f) the case theorem** `star33Sum r {0,1,2,3} 1 c = (cyN r)⁻¹ * star33Sum r {4,5} (-1) c`
  (`star24_0123_case`), assembled from (a) to (e).

Concrete words: the cuts `T`, `B`, the positions `p` and the stop words are the output of the vertex transport on `word45`
(not yet computed in Lean); they are fields of `JoinStep`. The labels of the legs and runs are the transcription of the
computed edge-star walks.
-/

/-! ### The inverse sense of ha's `BWord.closedVal_longCompleteness_core_twisted` (placeholder; ha's core is imported) -/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

variable {L : Type*} [Inhabited L] [DecidableEq L]

/-- **Placeholder, not in the author's list**: the inverse sense of the twisted core, for the same reversed stop: the
weight `κ⁻¹ λ⁻¹` and the joined word with the crossing `X p false`. It follows from the same twist identity at the
crossing `a⁻¹` (`twist_Wop'` at `a⁻¹`, `twistEig a⁻¹ = (twistEig a)⁻¹`, `.X p false` is `bundleX a⁻¹`). Both senses are
true for one reversed stop; which one pairs with the weights of the state sum is fixed by the phase of the crossed slot
(see `phase45_eq_J1`). -/
theorem BWord.closedVal_longCompleteness_core_twisted_inv_stub {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (ν : L → ℕ) {e₀ x y : L} {p : ℕ} (w w' T B : BWord L) (hfresh : BWord.FreshRun e₀ T B)
    (hx : 1 ≤ ν x) (hy : 1 ≤ ν y) (hx' : ν x ≤ r - 2) (hy' : ν y ≤ r - 2) {bs : List L}
    (hB : BWord.bands B = some bs) (hpy : bs.getD p default = y) (hpx : bs.getD (p + 1) default = x)
    (hclosed : BWord.bands (T ++ [.jw p, .jw (p + 1), .X p false] ++ B) = some [])
    (hadmT : BWord.AdmFrom ν (bs.take p ++ [x, y] ++ bs.drop (p + 2)) T) (hadmB : BWord.AdmFrom ν [] B)
    (hbndT : BWord.BoundFrom ν (r - 2) (bs.take p ++ [x, y] ++ bs.drop (p + 2)) T)
    (hbndB : BWord.BoundFrom ν (r - 2) [] B)
    (hwalk : ∀ i ∈ (Finset.range (min (ν x) (ν y) + 1)).filter (fun i => ν x + ν y - i ≤ r - 2),
      closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) w) =
        closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) w'))
    (hMMtw : w' = T ++ [.V p x y, .W p e₀] ++ B) :
    ∑ i ∈ (Finset.range (min (ν x) (ν y) + 1)).filter (fun i => ν x + ν y - i ≤ r - 2),
        (kapRec (Lightlike.TV.qE θ₀) (ν x) (ν y) i)⁻¹ * (twistEig (aHalf θ₀) (ν x) (ν y) i)⁻¹ *
          closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) w) =
      closedVal (BWord.eval (aHalf θ₀) ν (T ++ [.jw p, .jw (p + 1), .X p false] ++ B)) := by
  sorry

end Lightlike.TemperleyLieb

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

/-! ### The glued word, the colourings and the summand -/

/-- The labels of the glued word of the star: the triangles and the tetrahedra of the complex. -/
abbrev Lab := Finset (Fin 6)

/-- **The glued band word of the star of `45`**: `glueBand` of `tree45.toGlue`. It does not read the colouring (the kinds
and the glued slots of `toGlue` are independent of it), so the colouring at which it is evaluated is free. -/
noncomputable def word45 : BWord Lab :=
  (tree45.toGlue star45_card (fun _ => 0) (o33 (-1))).glueBand (StarTree.faceLabs star45_card)
    (StarTree.tetLabs star45_card) 2 root45

/-- The word of `toGlue` at any colouring is `word45`. -/
lemma glueBand_tree45 (C : Finset (Fin 6) → ℕ) :
    (tree45.toGlue star45_card C (o33 (-1))).glueBand (StarTree.faceLabs star45_card)
      (StarTree.tetLabs star45_card) 2 root45 = word45 := rfl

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
  sorry

/-- **The vanishing of the after side off the outer triads**: where `star45OutAdm r c` fails, a vertex of every term of
the star of `45` has an inadmissible triad at the slots `0` or `1` (these triads read only the boundary), so the local sum
vanishes (the statement `star24Sum_before_eq_zero_of_not_outAdm` for the after side). -/
theorem star24Sum_after_eq_zero_of_not_outAdm {r : ℕ} (c : Finset (Fin 6) → ℕ) (hout : ¬ star45OutAdm r c) :
    star33Sum r {4, 5} (-1) c = 0 := by
  sorry

/-! ### (a) A step of a join -/

/-- The channels of two legs of colours `x, y` at level `r`: the numbers `i` of arcs with `x + y - i ≤ r - 2`; the channel
colour is `x + y - 2 i`. -/
def joinChans (r x y : ℕ) : Finset ℕ := (range (min x y + 1)).filter (fun i => x + y - i ≤ r - 2)

/-- **The side conditions of a stop** at the colouring `ν`, everything in the cores except the walk and the mirror
match: the run `e₀` is fresh, the legs are within `1 ≤ · ≤ r - 2`, `B` delivers the legs at `p, p + 1` (as `(x, y)` for
`none`, the matched stop; as `(y, x)` for `some d`, the reversed stop closed by the crossing of sense `d`), the joined
word is closed, and `T`, `B` are admissible and within the level. -/
def StopOK (r : ℕ) (ν : Lab → ℕ) (e₀ x y : Lab) (p : ℕ) (T B : BWord Lab) : Option Bool → Prop
  | none => BWord.FreshRun e₀ T B ∧ 1 ≤ ν x ∧ 1 ≤ ν y ∧ ν x ≤ r - 2 ∧ ν y ≤ r - 2 ∧
      ∃ bs : List Lab, BWord.bands B = some bs ∧ bs.getD p default = x ∧ bs.getD (p + 1) default = y ∧
        BWord.bands (T ++ [.jw p, .jw (p + 1)] ++ B) = some [] ∧ BWord.AdmFrom ν bs T ∧ BWord.AdmFrom ν [] B ∧
        BWord.BoundFrom ν (r - 2) bs T ∧ BWord.BoundFrom ν (r - 2) [] B
  | some d => BWord.FreshRun e₀ T B ∧ 1 ≤ ν x ∧ 1 ≤ ν y ∧ ν x ≤ r - 2 ∧ ν y ≤ r - 2 ∧
      ∃ bs : List Lab, BWord.bands B = some bs ∧ bs.getD p default = y ∧ bs.getD (p + 1) default = x ∧
        BWord.bands (T ++ [.jw p, .jw (p + 1), .X p d] ++ B) = some [] ∧
        BWord.AdmFrom ν (bs.take p ++ [x, y] ++ bs.drop (p + 2)) T ∧ BWord.AdmFrom ν [] B ∧
        BWord.BoundFrom ν (r - 2) (bs.take p ++ [x, y] ++ bs.drop (p + 2)) T ∧ BWord.BoundFrom ν (r - 2) [] B

/-- The joined word of a stop cut at `p`: the legs `x, y` replaced by the projector pair (`none`), followed by the crossing
of sense `d` when the stop was reversed (`some d`). -/
def joinedWord (tw : Option Bool) (p : ℕ) (T B : BWord Lab) : BWord Lab :=
  match tw with
  | none => T ++ [.jw p, .jw (p + 1)] ++ B
  | some d => T ++ [.jw p, .jw (p + 1), .X p d] ++ B

/-- The weight of the twisted channel sum: none for the matched stop, the twist eigenvalue (`some true`) or its inverse
(`some false`) for the reversed stop. -/
noncomputable def stepWt (θ₀ : ℝ) (x y i : ℕ) : Option Bool → ℂ
  | none => 1
  | some true => twistEig (aHalf θ₀) x y i
  | some false => (twistEig (aHalf θ₀) x y i)⁻¹

/-- **The colourings at which a step is a core**: within the level, both legs of colour at least `1`, and the input word
`w` admissible and within the level at every channel colour of the run (the hypothesis of
`BWord.closedVal_longCompleteness_walk`). The other colourings are the degenerate ones (`hdeg` of `JoinStep`). -/
def StepDom (r : ℕ) {ι : Type} (ν : ι → Lab → ℕ) (w : BWord Lab) (e₀ x y : Lab) (i : ι) : Prop :=
  (∀ F, ν i F ≤ r - 2) ∧ 1 ≤ ν i x ∧ 1 ≤ ν i y ∧
    ∀ k ∈ joinChans r (ν i x) (ν i y),
      BWord.AdmFrom (Function.update (ν i) e₀ (ν i x + ν i y - 2 * k)) [] w ∧
        BWord.BoundFrom (Function.update (ν i) e₀ (ν i x + ν i y - 2 * k)) (r - 2) [] w

/-- **One step of a join**, over the family of colourings `ν i` (`i` in the sum's range `dom`): a run `e₀` of the word `w`,
its vertices walked to a stop with legs `x, y`. The cut `T`, `B` at the position `p` and the walk's end `w'` are the output
of the vertex transport on `w` (not yet computed in Lean), so they are fields. `hwalk` is the walk (per channel, the closed
value of `w` is that of `w'`; it is `Walk.closedVal_eq` of a walk, `BWord.closedVal_longCompleteness_walk`) and `hMM` the
mirror match: the end of the walk is the stop of the cut with the legs `x, y`. **Both stay named hypotheses: the numeric
MM runs are not proofs.** `hdeg` is the step at the degenerate colourings (a leg of colour `0`, where the cores need
`1 ≤ ·`: `MidBandZeroLeg`; or a word that is not admissible, where both sides should vanish): **a named hypothesis too,
to be replaced by a lemma**. -/
structure JoinStep (r : ℕ) {ι : Type} (dom : ι → Prop) (ν : ι → Lab → ℕ) (w : BWord Lab) (e₀ x y : Lab)
    (tw : Option Bool) where
  p : ℕ
  T : BWord Lab
  B : BWord Lab
  w' : BWord Lab
  side : ∀ i, dom i → StepDom r ν w e₀ x y i → StopOK r (ν i) e₀ x y p T B tw
  hwalk : ∀ i, dom i → StepDom r ν w e₀ x y i → ∀ k ∈ joinChans r (ν i x) (ν i y),
    closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update (ν i) e₀ (ν i x + ν i y - 2 * k)) w) =
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update (ν i) e₀ (ν i x + ν i y - 2 * k)) w')
  hMM : w' = T ++ [.V p x y, .W p e₀] ++ B
  hdeg : ∀ i, dom i → (∀ F, ν i F ≤ r - 2) → ¬ StepDom r ν w e₀ x y i →
    ∑ k ∈ joinChans r (ν i x) (ν i y),
        (kapRec (Lightlike.TV.qE (-(Real.pi / r))) (ν i x) (ν i y) k)⁻¹ * stepWt (-(Real.pi / r)) (ν i x) (ν i y) k tw *
          closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update (ν i) e₀ (ν i x + ν i y - 2 * k)) w) =
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) (ν i) (joinedWord tw p T B))

/-- The word after a step: the stop's joined word. -/
def JoinStep.out {r : ℕ} {ι : Type} {dom : ι → Prop} {ν : ι → Lab → ℕ} {w : BWord Lab} {e₀ x y : Lab}
    {tw : Option Bool} (s : JoinStep r dom ν w e₀ x y tw) : BWord Lab :=
  joinedWord tw s.p s.T s.B

/-- **A step is the core**: the channel sum of the word `w` with the weight `κ⁻¹` (times the twist eigenvalue, its
inverse, or nothing) is the closed value of the joined word, at every colouring of the family within the level. (From the
plain core, the twisted core and its inverse, and `hdeg` at the degenerate colourings.) -/
theorem JoinStep.sum_eq {r : ℕ} (hr : 2 ≤ r) {ι : Type} {dom : ι → Prop} {ν : ι → Lab → ℕ} {w : BWord Lab}
    {e₀ x y : Lab} {tw : Option Bool} (s : JoinStep r dom ν w e₀ x y tw) {i : ι} (hi : dom i)
    (hlev : ∀ F, ν i F ≤ r - 2) :
    ∑ k ∈ joinChans r (ν i x) (ν i y),
        (kapRec (Lightlike.TV.qE (-(Real.pi / r))) (ν i x) (ν i y) k)⁻¹ * stepWt (-(Real.pi / r)) (ν i x) (ν i y) k tw *
          closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update (ν i) e₀ (ν i x + ν i y - 2 * k)) w) =
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) (ν i) s.out) := by
  by_cases hD : StepDom r ν w e₀ x y i
  swap
  · exact s.hdeg i hi hlev hD
  have hsd := s.side i hi hD
  have hw := s.hwalk i hi hD
  cases tw with
  | none =>
    obtain ⟨hfresh, hx, hy, hx', hy', bs, hB, hpx, hpy, hcl, hadmT, hadmB, hbndT, hbndB⟩ := hsd
    have := BWord.closedVal_longCompleteness_core (Or.inr rfl) hr (ν i) w s.w' s.T s.B hfresh hx hy hx' hy' hB hpx
      hpy hcl hadmT hadmB hbndT hbndB hw s.hMM
    simpa [stepWt, JoinStep.out, joinedWord, joinChans] using this
  | some d =>
    obtain ⟨hfresh, hx, hy, hx', hy', bs, hB, hpy, hpx, hcl, hadmT, hadmB, hbndT, hbndB⟩ := hsd
    cases d
    · have := BWord.closedVal_longCompleteness_core_twisted_inv_stub (Or.inr rfl) hr (ν i) w s.w' s.T s.B hfresh hx
        hy hx' hy' hB hpy hpx hcl hadmT hadmB hbndT hbndB hw s.hMM
      simpa [stepWt, JoinStep.out, joinedWord, joinChans] using this
    · have := BWord.closedVal_longCompleteness_core_twisted (Or.inr rfl) hr (ν i) w s.w' s.T s.B hfresh hx
        hy hx' hy' hB hpy hpx hcl hadmT hadmB hbndT hbndB hw s.hMM
      simpa [stepWt, JoinStep.out, joinedWord, joinChans] using this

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
  sorry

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
  sorry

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
  sorry

/-! ### (a) The three joins -/

/-- **J1 (twisted, inverse sense, through the crossed slot)**: join the tetrahedron `0345` along the triangle `345`.
Step 1 sums the run `345` with legs `(035, 0345)`, step 2 the run `0345` with legs `(034, 045)`; both stops reversed
(the cable passed the crossed slot), both closed by `X false`. The state-sum weights `Δ_e W(0345) phase45⁻¹` are
`κ⁻¹ κ⁻¹ (λ¹ λ²)⁻¹ phaseJ1⁻¹` (`tlDelta_mul_tetWeight_eq_kap`, `phase45_eq_J1`). Rests on `hwalk` and `hMM` of the
two steps. The cuts and the words are parameters (the output of the vertex transport on `word45`). -/
theorem join1 {r : ℕ} (hr3 : 3 ≤ r) {c : Finset (Fin 6) → ℕ} (hc : ∀ F, c F ≤ r - 2) (hout : star45OutAdm r c)
    (s₁ : JoinStep r (inR r) (nuA c) word45 {3, 4, 5} {0, 3, 5} {0, 3, 4, 5} (some false))
    (s₂ : JoinStep r (inR r) (nuB c) s₁.out {0, 3, 4, 5} {0, 3, 4} {0, 4, 5} (some false))
    (a b d t₁ t₂ : ℕ) (ha : a < r - 1) (hb : b < r - 1) (hd : d < r - 1) (ht₁ : t₁ < r - 1) (ht₂ : t₂ < r - 1) :
    ∑ t₃ ∈ range (r - 1), ∑ e ∈ range (r - 1), star45Term r c a b d e t₁ t₂ t₃ = afterJ1 r c s₂.out a b d t₁ t₂ := by
  sorry

/-- **J2 (matched, plain core)**: join the tetrahedron `0245` along the triangle `245`. Step 1 sums the run `245` with
legs `(025, 0245)`, step 2 the run `0245` with legs `(024, 045)`; both stops matched, the joined words carry no crossing. The
weights `Δ_d W(0245)` are `κ⁻¹ κ⁻¹` and `phase45` does not read `245` or `0245`. Rests on `hwalk` and `hMM` of the two
steps. -/
theorem join2 {r : ℕ} (hr3 : 3 ≤ r) {c : Finset (Fin 6) → ℕ} (hc : ∀ F, c F ≤ r - 2) (hout : star45OutAdm r c)
    {w₂ : BWord Lab}
    (s₃ : JoinStep r (inR r) (nuB c) w₂ {2, 4, 5} {0, 2, 5} {0, 2, 4, 5} none)
    (s₄ : JoinStep r (inR r) (nuC c) s₃.out {0, 2, 4, 5} {0, 2, 4} {0, 4, 5} none)
    (a b t₁ : ℕ) (ha : a < r - 1) (hb : b < r - 1) (ht₁ : t₁ < r - 1) :
    ∑ t₂ ∈ range (r - 1), ∑ d ∈ range (r - 1), afterJ1 r c w₂ a b d t₁ t₂ = afterJ2 r c s₄.out a b t₁ := by
  sorry

/-- **J3 (twisted, through the crossed slot)**: join the tetrahedron `0145` along the triangle `145`. Step 1 sums the run
`145` with legs `(0145, 015)`, step 2 the run `0145` with legs `(045, 014)`; both stops reversed, both closed by `X true`.
The remaining weights `Δ_b W(0145) phaseJ1⁻¹` are `κ⁻¹ κ⁻¹ λ³ λ⁴ phaseK3⁻¹` (`phaseJ1_eq_J3`). The leg `045` of step 2 is the
cable that closes on itself: the loop of `join_loop`. Rests on `hwalk` and `hMM`. -/
theorem join3 {r : ℕ} (hr3 : 3 ≤ r) {c : Finset (Fin 6) → ℕ} (hc : ∀ F, c F ≤ r - 2) (hout : star45OutAdm r c)
    {w₄ : BWord Lab}
    (s₅ : JoinStep r (inR r) (nuC c) w₄ {1, 4, 5} {0, 1, 4, 5} {0, 1, 5} (some true))
    (s₆ : JoinStep r (inR r) (nuD c) s₅.out {0, 1, 4, 5} {0, 4, 5} {0, 1, 4} (some true))
    (a : ℕ) (ha : a < r - 1) :
    ∑ t₁ ∈ range (r - 1), ∑ b ∈ range (r - 1), afterJ2 r c w₄ a b t₁ = afterJ3 r c s₆.out a := by
  sorry

/-! ### (c) The loop of `045` left by `J3` -/

/-- **The `045` loop of `J3`**: if the word `w` that `J3` leaves has the loop of the colour of `045` through a projector
free (`hloop`: its closed value at the colour `a` is `Δ_a` times that of the word `w'` without the loop), the sum over
`a` with the weight `Δ_a` is `N` times the word without the loop (`sum_tlDelta_mul_closedVal_of_loop`).
**`hloop` is a fact about the word the walk produced, not derived here.** -/
theorem join_loop {r : ℕ} (hr : 2 ≤ r) (c : Finset (Fin 6) → ℕ) (w w' : BWord Lab)
    (hloop : ∀ a ∈ range (r - 1),
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update (sc45 c 0 0 0 0 0 0 0) {0, 4, 5} a) w) =
        (tlDelta r a : ℂ) * closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c 0 0 0 0 0 0 0) w')) :
    ∑ a ∈ range (r - 1), afterJ3 r c w a =
      (cyN r : ℂ) * (phaseK3 (-(Real.pi / r)) c)⁻¹ *
        closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c 0 0 0 0 0 0 0) w') := by
  sorry

/-- The three joins, the two steps of each, and the loop: the walked words. Every `hwalk` and `hMM` is a field of a step;
`hloop` is the loop of `join_loop`; `final` is the word `J3` leaves without the loop of `045`. -/
structure JoinChain (r : ℕ) (c : Finset (Fin 6) → ℕ) where
  s₁ : JoinStep r (inR r) (nuA c) word45 {3, 4, 5} {0, 3, 5} {0, 3, 4, 5} (some false)
  s₂ : JoinStep r (inR r) (nuB c) s₁.out {0, 3, 4, 5} {0, 3, 4} {0, 4, 5} (some false)
  s₃ : JoinStep r (inR r) (nuB c) s₂.out {2, 4, 5} {0, 2, 5} {0, 2, 4, 5} none
  s₄ : JoinStep r (inR r) (nuC c) s₃.out {0, 2, 4, 5} {0, 2, 4} {0, 4, 5} none
  s₅ : JoinStep r (inR r) (nuC c) s₄.out {1, 4, 5} {0, 1, 4, 5} {0, 1, 5} (some true)
  s₆ : JoinStep r (inR r) (nuD c) s₅.out {0, 1, 4, 5} {0, 4, 5} {0, 1, 4} (some true)
  final : BWord Lab
  hloop : ∀ a ∈ range (r - 1),
    closedVal (BWord.eval (aHalf (-(Real.pi / r))) (Function.update (sc45 c 0 0 0 0 0 0 0) {0, 4, 5} a) s₆.out) =
      (tlDelta r a : ℂ) * closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c 0 0 0 0 0 0 0) final)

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

/-- **The before side as a glued band word** (new: the before-side analogue of `star24Sum_after_eq_glueBand`; not on the
route list): the local sum of the star of `0123` is the closed value of `wordBefore` at `θ₀ = -π/r`. The glued slot is
uncrossed, so there is no phase. `hout` is assumed as in the after bridge (the vanishing case is
`star24Sum_before_eq_zero_of_not_outAdm`). -/
theorem star24Sum_before_eq_glueBand {r : ℕ} (hr3 : 3 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hout : star45OutAdm r c) :
    star33Sum r {0, 1, 2, 3} 1 c =
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) c wordBefore) := by
  sorry

/-- **P5, the isotopy of the closed words**: the word left by the three joins and the loop (`ch.final`) and the glued word
of the before side have the same closed value up to `phaseK3`, a function of the boundary colours. The statement is
what the case identity forces once the joins and the weights are fixed (**PROXY**: it is not computed anywhere). The
library has no isotopy relation on band words: the proof is a planar isotopy of the cables the joins laid (crossings of
opposite sense cancelling in pairs) plus the framing of the curls it leaves. -/
theorem closedVal_final_iso {r : ℕ} (hr3 : 3 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hout : star45OutAdm r c) (ch : JoinChain r c) :
    closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c 0 0 0 0 0 0 0) ch.final) =
      phaseK3 (-(Real.pi / r)) c * closedVal (BWord.eval (aHalf (-(Real.pi / r))) c wordBefore) := by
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
isotopy (P5) and the normalisation (P6). The hypothesis `ch : JoinChain r c` carries every named walk and mirror-match
hypothesis (`hwalk`, `hMM` of each of the six steps) and the loop (`hloop`). Where `star45OutAdm r c` fails both sides
vanish. -/
theorem star24_0123_case {r : ℕ} (hr3 : 3 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2) (ch : JoinChain r c) :
    star33Sum r {0, 1, 2, 3} 1 c = (cyN r : ℂ)⁻¹ * star33Sum r {4, 5} (-1) c := by
  by_cases hout : star45OutAdm r c
  · have hafter : star33Sum r {4, 5} (-1) c =
        (cyN r : ℂ) * (phaseK3 (-(Real.pi / r)) c)⁻¹ *
          closedVal (BWord.eval (aHalf (-(Real.pi / r))) (sc45 c 0 0 0 0 0 0 0) ch.final) := by
      rw [star24Sum_after_eq_sum_term hr3 c hc hout, sum7_reorder (r - 1) (star45Term r c)]
      calc _ = ∑ a ∈ range (r - 1), ∑ t₁ ∈ range (r - 1), ∑ b ∈ range (r - 1), ∑ t₂ ∈ range (r - 1),
            ∑ d ∈ range (r - 1), afterJ1 r c ch.s₂.out a b d t₁ t₂ := by
            refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun t₁ h₁ =>
              Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun t₂ h₂ =>
              Finset.sum_congr rfl fun d hd => ?_
            exact join1 hr3 hc hout ch.s₁ ch.s₂ a b d t₁ t₂ (mem_range.1 ha) (mem_range.1 hb) (mem_range.1 hd)
              (mem_range.1 h₁) (mem_range.1 h₂)
        _ = ∑ a ∈ range (r - 1), ∑ t₁ ∈ range (r - 1), ∑ b ∈ range (r - 1), afterJ2 r c ch.s₄.out a b t₁ := by
            refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun t₁ h₁ =>
              Finset.sum_congr rfl fun b hb => ?_
            exact join2 hr3 hc hout ch.s₃ ch.s₄ a b t₁ (mem_range.1 ha) (mem_range.1 hb) (mem_range.1 h₁)
        _ = ∑ a ∈ range (r - 1), afterJ3 r c ch.s₆.out a := by
            refine Finset.sum_congr rfl fun a ha => ?_
            exact join3 hr3 hc hout ch.s₅ ch.s₆ a (mem_range.1 ha)
        _ = _ := join_loop (by omega) c ch.s₆.out ch.final ch.hloop
    rw [hafter, closedVal_final_iso hr3 c hc hout ch, star24Sum_before_eq_glueBand hr3 c hc hout]
    have h1 : (cyN r : ℂ) ≠ 0 := cyN_ne_zero (by omega)
    have h2 := phaseK3_ne_zero (-(Real.pi / r)) c
    field_simp
  · rw [star24Sum_before_eq_zero_of_not_outAdm c hout, star24Sum_after_eq_zero_of_not_outAdm c hout, mul_zero]

end Lightlike.TV
