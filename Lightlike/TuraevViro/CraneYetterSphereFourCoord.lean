import Mathlib
import Lightlike.TuraevViro.CraneYetterWeightFourGlobal
import Lightlike.TuraevViro.CraneYetterZetaVec
import Lightlike.TuraevViro.CraneYetterSphereSum

/-!
# The Crane–Yetter weight of `∂Δ⁵` at `q = e^{iπ/4}` in coordinates

The integers `wSign`, `wN`, `wB` of the monomial form of the weight (`craneYetterWeight_four_eq`) of a colouring of the
boundary of the 5-simplex, in the coordinates of `CraneYetterSphere` (`tetIdx`, `tetLeg`, `Jp`), free of
`orderEmbOfFin`, so that kernel `decide` can evaluate them: `sphereSg4`, `sphereN4`, `sphereB4`.
-/

open Finset Lightlike.Pentagon Lightlike.FourD Lightlike.FourD.Tests

namespace Lightlike.TV

/-- The exponent `[a + b + c > 0]` of `-√2` of a theta graph at `r = 4`. -/
def thetaE4 (a b c : ℕ) : ℤ := if a + b + c = 0 then 0 else 1

/-- `tetN` of the tetrahedron `univ \ {p, p.succAbove a}` of `∂Δ⁵`, in coordinates. -/
def tetN6 (col : Finset (Fin 6) → ℕ) (p : Fin 6) (a : Fin 5) : ℤ :=
  (col (univ \ {p, p.succAbove a}) : ℤ) -
    thetaE4 (col (univ \ {p, p.succAbove a})) (col (tetLeg p a 0)) (col (tetLeg p a 2)) -
      thetaE4 (col (univ \ {p, p.succAbove a})) (col (tetLeg p a 1)) (col (tetLeg p a 3))

/-- `simpBits` of the 4-simplex `univ.erase p` of `∂Δ⁵`, in coordinates. -/
def bits6 (col : Finset (Fin 6) → ℕ) (p : Fin 6) : ℕ :=
  bitIdx (Jp col p {0, 1, 2}) (Jp col p {0, 1, 3}) (Jp col p {0, 1, 4}) (Jp col p {0, 2, 3}) (Jp col p {0, 2, 4})
    (Jp col p {0, 3, 4})

/-- The sign of the weight of a colouring of `∂Δ⁵` at `r = 4`, in coordinates. -/
def sphereSg4 (col : Finset (Fin 6) → ℕ) : ℤ :=
  (∏ f ∈ sphere6.tris, (-1 : ℤ) ^ col f) * (∏ x ∈ tetIdx, (-1 : ℤ) ^ (tetN6 col x.1 x.2).natAbs) *
    ∏ p : Fin 6, vtx4Sg (bits6 col p)

/-- The power of `√2` of the weight of a colouring of `∂Δ⁵` at `r = 4`, in coordinates. -/
def sphereN4 (col : Finset (Fin 6) → ℕ) : ℤ :=
  (∑ f ∈ sphere6.tris, (col f : ℤ)) + (∑ x ∈ tetIdx, tetN6 col x.1 x.2) + ∑ p : Fin 6, (vtx4A (bits6 col p) : ℤ)

/-- The power of `ζ` of the weight of a colouring of `∂Δ⁵` at `r = 4` with the orientation `relSign univ`. -/
def sphereB4 (col : Finset (Fin 6) → ℕ) : ℕ :=
  ∑ p : Fin 6, (if relSign univ (univ.erase p) = 1 then 1 else 31) * vtx4B (bits6 col p)

/-- The coefficient vector of `2⁵ ×` the weight of the cone colouring of the datum `γ`. -/
def sphereVec4 (γ : Finset (Fin 6) → ℕ) : Fin 16 → ℤ :=
  zvMono (sphereSg4 (coneCol γ)) (sphereN4 (coneCol γ) + 10).toNat (sphereB4 (coneCol γ))

/-- The chunk key of a datum: its colours on the triangles `012, 013, 014, 015`. -/
def key6 (γ : Finset (Fin 6) → ℕ) : ℕ := γ {0, 1, 2} + 2 * γ {0, 1, 3} + 4 * γ {0, 1, 4} + 8 * γ {0, 1, 5}

/-- The theta parities of a colouring on the tetrahedra of `∂Δ⁵`, in coordinates. -/
def ParCoord6 (col : Finset (Fin 6) → ℕ) : Prop :=
  ∀ x ∈ tetIdx, (col (univ \ {x.1, x.1.succAbove x.2}) + col (tetLeg x.1 x.2 0) + col (tetLeg x.1 x.2 2)) % 2 = 0 ∧
    (col (univ \ {x.1, x.1.succAbove x.2}) + col (tetLeg x.1 x.2 1) + col (tetLeg x.1 x.2 3)) % 2 = 0

instance (col : Finset (Fin 6) → ℕ) : Decidable (ParCoord6 col) := by unfold ParCoord6; infer_instance

/-- The cone data with chunk key `k`. -/
def sphereChunk (k : ℕ) : Finset (∀ f ∈ tri0, ℕ) :=
  (tri0.pi (fun _ => range 2)).filter fun b => key6 (Lightlike.PR.extS tri0 b) = k

end Lightlike.TV
