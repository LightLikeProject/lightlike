# Statement card: deficit angles of flat and curved 3D Regge triangulations (LL-0424 to LL-0427)

| | |
|---|---|
| Result | `Lightlike.Regge.IsGeometric.deficit_eq_zero` and `IsGeometric.reggeAction_eq` (LL-0424), `Tests.octahedron_deficit` and `Tests.cube_deficit` (LL-0425), `Tests.simplexBoundary_deficit` (LL-0426), `Tests.cube_exterior_fails` and `Tests.cube_faceAngle_fails` (LL-0427); milestone RC4 items m1, m2, m3 |
| File | `Lightlike/Regge/Embedded.lean`, lines 478 (`IsGeometric`), 507 and 516; `Lightlike/Regge/Complex.lean`, lines 135 (`deficit`), 140 (`bdryAngle`) and 167 (`reggeAction`); `Lightlike/Regge/Tests.lean`, lines 94, 221, 356, 458 and 472 |
| Source | B. Dittrich, L. Freidel, S. Speziale, *Linearized dynamics from the 4-simplex Regge action*, arXiv:0707.4513 (2007), §2, eqs. (1)–(2) (p. 3) |
| Card written | 2 Dec 2026, from the rendered p. 3 of the arXiv PDF and the Lean files named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(p. 3) "In any dimension n, the curvature is distributional and concentrated on the n−2 simplices of the triangulation, called hinges (edges in 3d, triangles in 4d). The action is

> S_R[l_e] = Σ_{h∈Δ} V_h ε_h(l_e) + S_∂Δ[l_e], (1)

where V_h is the (n − 2)-volume of the hinge h and the deficit angles ε_h represent the curvature. They are defined as ε_h = 2π − Σ_σ θ^σ_h, where θ^σ_h is the dihedral angle of the n-simplex σ sharing the hinge h. … The boundary term is S_∂Δ[l_e] = Σ_h V_h Σ_σ (π − θ^σ_h(l_e)), and using the definition of the deficit angles, one can rewrite the full action as a sum over n-simplices,

> S_R[l_e] = Σ_σ s_σ[l_e], s_σ[l_e] ≡ Σ_{h∈σ∩Δ} V_h (2π/N_h − θ^σ_h(l_e)) + Σ_{h∈σ∩∂Δ} V_h (π/N_h − θ^σ_h(l_e)), (2)

where N_h is the number of n-simplices hinged on h."

The paper defines the deficit angle and the action. It does not state that a flat triangulation has zero deficits, and it computes no deficit of a curved example.

## 2. The Lean statement, verbatim

```lean
structure IsGeometric (K : Complex3 V) (x : V → E) : Prop where
  nondeg : ∀ t ∈ K.tets, AffineIndependent ℝ fun v : t => x v
  disjoint : ∀ t ∈ K.tets, ∀ t' ∈ K.tets, t ≠ t' →
    Disjoint (interior (convexHull ℝ (x '' ↑t))) (interior (convexHull ℝ (x '' ↑t')))

noncomputable def deficit (K : Complex3 V) (ℓ : Finset V → ℝ) (e : Finset V) : ℝ := 2 * π - angleSum K ℓ e
noncomputable def reggeAction (K : Complex3 V) (ℓ : Finset V → ℝ) : ℝ :=
  ∑ e ∈ intEdges K, ℓ e * deficit K ℓ e + ∑ e ∈ bdryEdges K, ℓ e * bdryAngle K ℓ e

theorem IsGeometric.deficit_eq_zero [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3)
    {K : Complex3 V} {x : V → E} (hK : IsGeometric K x) (hM : IsEdgeManifold K)
    {e : Finset V} (he : e ∈ intEdges K) :
    deficit K (ofDist fun u v => dist (x u) (x v)) e = 0

theorem IsGeometric.reggeAction_eq [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3)
    {K : Complex3 V} {x : V → E} (hK : IsGeometric K x) (hM : IsEdgeManifold K) :
    reggeAction K (ofDist fun u v => dist (x u) (x v)) =
      ∑ e ∈ bdryEdges K, ofDist (fun u v => dist (x u) (x v)) e *
        bdryAngle K (ofDist fun u v => dist (x u) (x v)) e

theorem simplexBoundary_deficit {e : Finset (Fin 5)} (he : e ∈ simplexBoundary.edges) :
    deficit simplexBoundary (fun _ => 1) e = 2 * π - 3 * arccos (1 / 3) ∧
      0 < deficit simplexBoundary (fun _ => 1) e

theorem octahedron_deficit : deficit octahedron octLen {0, 1} = 0
theorem cube_deficit : deficit cube cubeLen {0, 7} = 0
theorem cube_exterior_fails :
    deficitWith (fun a b c d f g => π - dihedral a b c d f g) cube cubeLen {0, 7} = -2 * π
theorem cube_faceAngle_fails : deficitWith faceAngle cube cubeLen {0, 7} = π / 2
```

`angleSum K ℓ e` is the sum over the tetrahedra containing `e` of the dihedral angle at `e`, computed from the edge lengths (`Lightlike.PR.dihedral`). `bdryAngle K ℓ e = π − angleSum K ℓ e`. `ofDist d` gives each edge the length `d` of its two endpoints. `IsEdgeManifold K` says the link of every interior edge is a cycle. `deficitWith f` is the deficit with the dihedral angle replaced by `f` (a test device).

## 3. Dictionary

| Lean | Meaning | DFS |
|---|---|---|
| `Complex3`, its edges | a 3D triangulation, the hinges | Δ + ∂Δ, "edges in 3d" |
| `ℓ e` | the edge length | `V_h`, the (n − 2)-volume of the hinge (n = 3) |
| `deficit K ℓ e = 2π − angleSum` | `δ_e` | `ε_h = 2π − Σ_σ θ^σ_h` |
| `bdryAngle K ℓ e = π − angleSum` | the boundary angle `ψ_e` | the boundary term of (1)–(2) (difference 2) |
| `reggeAction` | `Σ_int ℓ_e δ_e + Σ_bdry ℓ_e ψ_e` | (1) with n = 3 |
| `IsGeometric K x` | a flat triangulation: the vertices placed in ℝ³, tetrahedra non-degenerate with disjoint interiors | not in the source |

## 4. Differences from the source

1. **The theorems are the library's own** (kind: not in the source; LL-0424–0427's notes say so). DFS define the deficit angle and the action (1), which is what the location "eq. (1)" supports. Flatness implying zero deficits (m1), the positive deficit of the boundary of the 4-simplex (m2), and the failure of wrong angle formulas (m3) are not stated there. The numerical values are computations.
2. **The boundary term** (kind: reading of the source). DFS's prose writes S_∂Δ = Σ_h V_h Σ_σ (π − θ^σ_h), which literally gives `N_h π − Σ_σ θ` per boundary hinge. Their own (2), summed over σ, gives Σ_h V_h (π − Σ_σ θ^σ_h), since Σ_σ π/N_h = π. Lean's `bdryAngle = π − angleSum` agrees with (2) and with the Hartle–Sorkin boundary term that `reggeAction`'s docstring names. The prose form appears to be a misprint for the form of (2). PROXY: from the text as printed; no erratum is recorded.
3. **Dimension three only** (kind: scope). DFS's (1) is in any dimension; the 3D entries use n = 3 (hinges are edges, `V_h = ℓ_e`). The 4D analogues are separate entries (`Regge/D4/`, RC5).
4. **Flat means embedded** (kind: representation). "Flat triangulation of a region of ℝ³" is `IsGeometric`: vertices in a 3-dimensional inner product space, edge lengths the distances, tetrahedra non-degenerate with disjoint interiors, and `IsEdgeManifold` for the interior edges. DFS do not discuss flatness.
5. **The curved example** (kind: none). The boundary of the 4-simplex with unit lengths is a triangulated 3-sphere. Each edge lies in three tetrahedra with dihedral angle arccos(1/3), so δ = 2π − 3 arccos(1/3) > 0. That is a computation, not a source value.

## 5. Why each hypothesis is needed

- **`hE : finrank ℝ E = 3`.** In a higher-dimensional space the tetrahedra around an edge need not fill a neighbourhood of it, and the angle sum around an interior edge need not be 2π.
- **`IsGeometric` (non-degenerate, disjoint interiors).** A degenerate tetrahedron has no dihedral angles, and overlapping tetrahedra double-count angle.
- **`IsEdgeManifold`, `e ∈ intEdges K`.** The tetrahedra around an interior edge must close up into a cycle for their angles to sum to 2π. At a boundary edge the sum is less than 2π, and `bdryAngle` measures it.
