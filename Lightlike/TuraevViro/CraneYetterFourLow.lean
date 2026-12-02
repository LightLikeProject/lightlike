import Mathlib
import Lightlike.TuraevViro.CraneYetter

/-!
# The Crane–Yetter sum with the weights at `q = e^{iπ/4}` over the colours `{0, 1}`

`craneYetterFourLow K o` is `3^{n₀ - n₁} Σ_col craneYetterWeight 4 K o col`, the sum running over the colourings of the
triangles and tetrahedra by `{0, 1}`: the colour set of level `r = 3`, with every weight (Δ, θ, the tetrahedron factor,
the braided vertex, its internal colour sum and admissibility) at level `r = 4`, i.e. `q = e^{iπ/4}`, and the
normalisation `N = 1 + [2]² = 3` of the two colours at that `q`. It is the level-3 state sum `craneYetter 3` with `q`
moved off its root of unity. It is **not** the level-4 invariant `craneYetter 4`, which sums over the colours `{0, 1, 2}`
with `N = cyN 4`.
-/

open Finset Lightlike.FourD

noncomputable section

namespace Lightlike.TV

variable {V : Type*} [LinearOrder V]

/-- **The Crane–Yetter sum over the colours `{0, 1}` with the weights at `q = e^{iπ/4}`**, normalised by
`N = 1 + [2]_{q}² = 3`: `3^{n₀ - n₁} Σ_{col ∈ {0,1}^{triangles ∪ tetrahedra}} craneYetterWeight 4 K o col`. Not the
level-4 invariant `craneYetter 4` (colours `{0, 1, 2}`). -/
def craneYetterFourLow (K : Complex4 V) (o : Finset V → ℤ) : ℂ :=
  (3 : ℂ) ^ (((K.faces 0).card : ℤ) - (K.faces 1).card) *
    ∑ c ∈ (Lightlike.SpinFoam.colFaces K).pi (fun _ => range 2),
      craneYetterWeight 4 K o (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces K) c)

end Lightlike.TV
