import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Finset.Option

/-!
# The Schläfli identity for an `n`-simplex in every dimension

For an `n`-simplex with vertices `0, …, n`, write `V_ij` for the `(n-2)`-volume of the hinge
opposite the edge `ij` (the face spanned by the other `n - 1` vertices) and `θ_ij` for the interior
dihedral angle at that hinge, between the facets opposite `i` and opposite `j`. **Schläfli's
identity** says `Σ_{i<j} V_ij dθ_ij = 0` for every variation of the `n(n+1)/2` edge lengths
(Dittrich, Freidel and Speziale, eq. (8)). For `n = 3` the hinge volumes are the edge lengths
(`Lightlike.Regge.schlaefli`), for `n = 4` the triangle areas (`Lightlike.Regge4.schlaefli4`).

Everything is a function of the edge lengths through the Cayley–Menger matrix `Γ` (`cmMatrix`),
the matrix of squared lengths bordered by a row and a column of ones:

* the squared `k`-volume of a face `S` with `k + 1` vertices is `(-1)^{k+1} det Γ_S / (2^k (k!)²)`,
  `Γ_S` the Cayley–Menger matrix of `S` (`volSq`, `faceVolume`);
* the interior dihedral angle is `cos θ_ij = X_ij / √(X_ii X_jj)` with `X = Γ⁻¹` (`dihedral`).
  For a simplex in `ℝⁿ` the vertex block of `Γ⁻¹` is `-½ (w_i · w_j)`, `w_i` the gradient of the
  `i`-th barycentric coordinate, an inward normal of the facet opposite `i`; so this is the angle
  between the facets.

## Implementation notes

The rows of `X` sum to zero over the vertices (the border row of `Γ`), and Jacobi's complementary
minor identity gives `X_ii X_jj - X_ij² = det Γ_hinge / det Γ`. Hence
`V_ij dθ_ij = -√(c det Γ) (dX_ij - ½ X_ij (dX_ii / X_ii + dX_jj / X_jj))` with a constant `c`
depending only on `n`, and the sum over the hinges is `-½ √(c det Γ) d(Σ_ij X_ij) = 0`.

STATEMENT FIRST: the proof is `sorry`.

## References

* B. Dittrich, L. Freidel, S. Speziale, *Linearized dynamics from the 4-simplex Regge action*,
  arXiv:0707.4513, eq. (8).
-/

open Matrix Finset Real

namespace Lightlike.Regge.Simplex

variable {n : ℕ}

/-- The **Cayley–Menger matrix** of an `n`-simplex with vertices `Fin (n + 1)` and edge lengths
`ℓ {a, b}`: indexed by `Option (Fin (n + 1))`, with `0` at `(none, none)`, `1` on the rest of the
border, and the squared lengths `ℓ {a, b} ^ 2` (`0` on the diagonal) at the vertices. -/
noncomputable def cmMatrix (ℓ : Finset (Fin (n + 1)) → ℝ) :
    Matrix (Option (Fin (n + 1))) (Option (Fin (n + 1))) ℝ :=
  Matrix.of fun x y => match x, y with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some a, some b => if a = b then 0 else ℓ {a, b} ^ 2

/-- The Cayley–Menger determinant of the face with vertex set `S`: the determinant of the
Cayley–Menger matrix restricted to the border index and the vertices of `S`. -/
noncomputable def cmDet (ℓ : Finset (Fin (n + 1)) → ℝ) (S : Finset (Fin (n + 1))) : ℝ :=
  ((cmMatrix ℓ).submatrix (fun x : (insertNone S : Finset (Option (Fin (n + 1)))) => (x : _))
    (fun x : (insertNone S : Finset (Option (Fin (n + 1)))) => (x : _))).det

/-- The squared volume of the face `S` with `k + 1 = #S` vertices, by the Cayley–Menger formula
`(-1)^{k+1} det Γ_S / (2^k (k!)²)`. -/
noncomputable def volSq (ℓ : Finset (Fin (n + 1)) → ℝ) (S : Finset (Fin (n + 1))) : ℝ :=
  (-1) ^ S.card * cmDet ℓ S / (2 ^ (S.card - 1) * ((S.card - 1).factorial : ℝ) ^ 2)

/-- The `(#S - 1)`-volume of the face with vertex set `S`. -/
noncomputable def faceVolume (ℓ : Finset (Fin (n + 1)) → ℝ) (S : Finset (Fin (n + 1))) : ℝ :=
  √(volSq ℓ S)

/-- The `(n-2)`-volume `V_ij` of the hinge opposite the edge `ij`: the face spanned by the vertices
other than `i` and `j`. -/
noncomputable def hingeVolume (ℓ : Finset (Fin (n + 1)) → ℝ) (i j : Fin (n + 1)) : ℝ :=
  faceVolume ℓ (univ \ {i, j})

/-- The interior dihedral angle `θ_ij` at the hinge opposite the edge `ij`, between the facets
opposite `i` and opposite `j`: `cos θ_ij = X_ij / √(X_ii X_jj)` with `X` the inverse of the
Cayley–Menger matrix. -/
noncomputable def dihedral (ℓ : Finset (Fin (n + 1)) → ℝ) (i j : Fin (n + 1)) : ℝ :=
  arccos ((cmMatrix ℓ)⁻¹ (some i) (some j) /
    √((cmMatrix ℓ)⁻¹ (some i) (some i) * (cmMatrix ℓ)⁻¹ (some j) (some j)))

/-- A non-degenerate `n`-simplex: the simplex, its facets and its hinges (the faces with at least
`n - 1` vertices) have positive squared volume. -/
def Nondeg (ℓ : Finset (Fin (n + 1)) → ℝ) : Prop :=
  ∀ S : Finset (Fin (n + 1)), n - 1 ≤ S.card → 0 < volSq ℓ S

/-- **Schläfli's identity for an `n`-simplex** (Dittrich–Freidel–Speziale, eq. (8)). At a
non-degenerate `n`-simplex, for every direction `v` of change of the edge lengths,
`Σ_{i<j} V_ij dθ_ij = 0`: the derivative at `τ = 0` of `Σ_{i<j} V_ij θ_ij(ℓ + τ v)` (hinge volumes
held fixed, angles varying) vanishes. -/
theorem schlaefli_simplex (ℓ v : Finset (Fin (n + 1)) → ℝ) (h : Nondeg ℓ) :
    HasDerivAt (fun τ : ℝ => ∑ i, ∑ j ∈ Ioi i, hingeVolume ℓ i j * dihedral (ℓ + τ • v) i j) 0 0 := by
  sorry

end Lightlike.Regge.Simplex
