import Lightlike.TuraevViro.CraneYetterVertex
import Lightlike.TuraevViro.FusionRing
import Lightlike.TuraevViro.Reflect.OrthFull
import Lightlike.FourD.Tests

/-!
# The pillow identity of the Crane–Yetter vertex

Glue two copies of one 4-simplex along their whole boundary, the second copy with the reversed orientation (the
"pillow", a two-simplex triangulation of `S⁴` as a Δ-complex). Its Crane–Yetter sum over the colourings of the 10
triangles and 5 tetrahedra of the 4-simplex, with the triangle dimensions `Δ`, the tetrahedron weights `Δ/(θθ)` and the
two vertices `Φ` and `Φ̄`, is `N⁶` at every level `r ≥ 3` (`pillow_sum`).

With the 1-5 identity, which replaces the five 4-simplices of `∂Δ⁵` through one vertex by `N⁴` times the vertex of
the opposite 4-simplex with the reversed orientation, this gives `craneYetter r sphere6 = N^{-9} N⁴ N⁶ = N`, the
Crane–Kauffman–Yetter value of `S⁴` (`craneYetter_sphere6_cky`).

Proof outline: in 6j form (`cyVertexLoc_eq_sixJ`) the outer theta nets of `|Φ|²` cancel those of the tetrahedron
weights; the q-orthogonality of the 6j symbol (`qSixJ_orth_all`) in the five triangle colours that occur in one 6j
symbol each forces the two middle channels to agree; the fusion identity `Σ_c N_{ab}^c [c+1] = [a+1][b+1]`
(`fusion_dim`) sums the remaining ten colours in five pairs, and `Σ_x [x+1]² = N` sums the channel.
-/

open Finset Lightlike.FourD Lightlike.FourD.Tests

noncomputable section

namespace Lightlike.TV

/-- **The pillow identity.** For every `r ≥ 3`, the sum over the colourings of the faces of one 4-simplex of
`Π Δ(triangles) · Π Δ/(θθ)(tetrahedra) · Φ · Φ̄` is `N⁶`, with `Φ` the Crane–Yetter vertex and `N = cyN r`. -/
theorem pillow_sum (r : ℕ) (hr : 3 ≤ r) :
    ∑ c ∈ (Lightlike.SpinFoam.colFaces delta4).pi (fun _ => range (r - 1)),
      ((∏ f ∈ delta4.tris, (tlDelta r (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces delta4) c f) : ℂ)) *
        (∏ t ∈ delta4.tets, (cyTetWeight r (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces delta4) c) t : ℂ)) *
        (cyVertexAt r (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces delta4) c) univ 1 *
          cyVertexAt r (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces delta4) c) univ (-1))) =
      (cyN r : ℂ) ^ 6 := by
  sorry

end Lightlike.TV
