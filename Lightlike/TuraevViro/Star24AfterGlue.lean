import Lightlike.TuraevViro.Star24AfterUnfold
import Lightlike.TuraevViro.CraneYetterGlueBand

/-!
# The 2-4 star around `45` as one glued band word (statements; QU2 case 0123, step (2))

The after side of the 2-4 move with core `0123` is the star of the edge `45`, with the 4-simplices `12345`, `02345`,
`01345`, `01245`. Its star tree `tree45` has root `12345` and the three others as children, glued through the tree
tetrahedra `2345`, `1345`, `1245`. The three other tetrahedra `0145`, `0245`, `0345` (the cotree) and the four inner
triangles `045`, `145`, `245`, `345` stay outside the glued word.

`star24Sum_after_eq_glueBand` (statement, proof pending): the unfolded after sum `star24Sum_after_unfold` equals the sum
over the colours of the four inner triangles and the three cotree tetrahedra of their loop values and weights, the
inverse of the phase of the one crossed glued slot (`phase45`), and the closed value of the glued band word
(`StarTree.glueBand`, `StarTree.eval_glueBand_toGlue`).

The crossed slot is slot 3 of the root, through the tetrahedron `1345`: its start legs are the triangles `134`, `145`
and the child's are `135`, `345`. By `vVal_gOf_crossed` the crossed child is `λ(u, v; i) λ(p₁, p₂; j)⁻¹` times its
Crane–Yetter vertex, `λ = twistEig (aHalf θ)`; by the closed form of `twistEig` the ratio is
`(-1)^((u + v - p₁ - p₂)/2) a^((p₁(p₁+2) + p₂(p₂+2) - u(u+2) - v(v+2))/2)`, the same for every colour of `1345`.
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- The 4-simplices of the star of the edge `45` after the 2-4 move with core `0123`. -/
def star45 : Finset (Finset (Fin 6)) := {{1, 2, 3, 4, 5}, {0, 2, 3, 4, 5}, {0, 1, 3, 4, 5}, {0, 1, 2, 4, 5}}

/-- Every 4-simplex of the star has five vertices. -/
lemma star45_card : ∀ s ∈ star45, #s = 5 := by decide

/-- **The star tree of `45`**: root `12345`, every other 4-simplex its child. -/
def tree45 : StarTree star45 where
  root := {1, 2, 3, 4, 5}
  parent _ := {1, 2, 3, 4, 5}
  rank s := if s = {1, 2, 3, 4, 5} then 0 else 1
  root_mem := by decide
  parent_mem := by decide
  parent_tet := by decide
  rank_lt := by decide

/-- The node of the root `12345`. -/
noncomputable def root45 : Fin #star45 := star45.equivFin ⟨{1, 2, 3, 4, 5}, by decide⟩

/-- **The phase of the crossed slot** of `tree45` (slot 3 of the root, tetrahedron `1345`), at the angle `θ`:
`(-1)^((u + v - p₁ - p₂)/2) a^((p₁(p₁+2) + p₂(p₂+2) - u(u+2) - v(v+2))/2)` with `u, v` the colours of `134`, `145` and
`p₁, p₂` those of `135`, `345`, `a = aHalf θ`. -/
noncomputable def phase45 (θ : ℝ) (col : Finset (Fin 6) → ℕ) : ℂ :=
  (-1 : ℂ) ^ ((((col {1, 3, 4} + col {1, 4, 5} : ℕ) : ℤ) - ((col {1, 3, 5} + col {3, 4, 5} : ℕ) : ℤ)) / 2) *
    ((aHalf θ : ℂˣ) : ℂ) ^ ((((col {1, 3, 5} * (col {1, 3, 5} + 2) + col {3, 4, 5} * (col {3, 4, 5} + 2) : ℕ) : ℤ) -
      ((col {1, 3, 4} * (col {1, 3, 4} + 2) + col {1, 4, 5} * (col {1, 4, 5} + 2) : ℕ) : ℤ)) / 2)

/-- **The outer triads of the star of `45`**: at every 4-simplex `s` of `star45`, in the reversed local frame of the
glued tree (`revJ`, `revI`, as `StarTree.toGlue`), the four triads at the slots `0` and `1`, the tetrahedra of `s` that
omit `5` or `4`. These are the eight tetrahedra `1234, 1235, 0234, 0235, 0134, 0135, 0124, 0125` and their outer
triangles, all coloured by `c` and outside the sums of the star. -/
def star45OutAdm (r : ℕ) (c : Finset (Fin 6) → ℕ) : Prop :=
  ∀ s (hs : s ∈ star45),
    qAdm r (revJ (vertJ c s (star45_card s hs)) {1, 2, 4}) (revJ (vertJ c s (star45_card s hs)) {2, 3, 4})
        (revI (vertI c s (star45_card s hs)) 0) ∧
      qAdm r (revJ (vertJ c s (star45_card s hs)) {1, 2, 3}) (revJ (vertJ c s (star45_card s hs)) {1, 3, 4})
        (revI (vertI c s (star45_card s hs)) 0) ∧
      qAdm r (revJ (vertJ c s (star45_card s hs)) {2, 3, 4}) (revJ (vertJ c s (star45_card s hs)) {0, 2, 4})
        (revI (vertI c s (star45_card s hs)) 1) ∧
      qAdm r (revJ (vertJ c s (star45_card s hs)) {0, 3, 4}) (revJ (vertJ c s (star45_card s hs)) {0, 2, 3})
        (revI (vertI c s (star45_card s hs)) 1)

/-- **The after side of case 0123 as a glued band word** (statement; proof pending): the local sum of the star of `45`
is the sum over the colours `a, b, d, e` of the inner triangles `045, 145, 245, 345` and `t₁, t₂, t₃` of the cotree
tetrahedra `0145, 0245, 0345` of their loop values and weights, the inverse phase of the crossed slot, and the closed
value of the glued band word of `tree45` at `θ₀ = -π/r`. The tree tetrahedra `1245, 1345, 2345` are summed inside the
glued word; their entries in the colouring are not read. The outer triads are admissible (`star45OutAdm`); where
they are not, every Crane–Yetter vertex of the star vanishes while the glued word need not (its arms use truncated
subtraction), so that case is handled apart. -/
theorem star24Sum_after_eq_glueBand {r : ℕ} (hr3 : 3 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hout : star45OutAdm r c) :
    star33Sum r {4, 5} (-1) c =
      ∑ t₃ ∈ range (r - 1), ∑ t₂ ∈ range (r - 1), ∑ t₁ ∈ range (r - 1),
      ∑ e ∈ range (r - 1), ∑ d ∈ range (r - 1), ∑ b ∈ range (r - 1), ∑ a ∈ range (r - 1),
        (tlDelta r a : ℂ) * (tlDelta r b : ℂ) * (tlDelta r d : ℂ) * (tlDelta r e : ℂ) *
          (cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 1, 4, 5} : ℂ) *
          (cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 2, 4, 5} : ℂ) *
          (cyTetWeight r (star24Col c a b d e t₁ t₂ t₃ 0 0 0) {0, 3, 4, 5} : ℂ) *
          (phase45 (-(Real.pi / r)) (star24Col c a b d e t₁ t₂ t₃ 0 0 0))⁻¹ *
          closedVal (BWord.eval (aHalf (-(Real.pi / r))) (star24Col c a b d e t₁ t₂ t₃ 0 0 0)
            ((tree45.toGlue star45_card (star24Col c a b d e t₁ t₂ t₃ 0 0 0) (o33 (-1))).glueBand
              (StarTree.faceLabs star45_card) (StarTree.tetLabs star45_card) 2 root45)) := by
  sorry

end Lightlike.TV
