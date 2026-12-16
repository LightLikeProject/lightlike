# Statement card: near the regular 4-simplex the ten areas determine the ten lengths (LL-0058)

| | |
|---|---|
| Result | `Lightlike.AreaRegge.areaSqMap_local_inj` and `Lightlike.AreaRegge.area_local_inj`, entry LL-0058 (area Regge, milestone RC2 item m1); with `jac_regular_isUnit`, `jac_corner_det`, `corner_pair` and `corner_pair_realized` |
| File | `Lightlike/Regge/AreaRegge/Deriv.lean`, lines 19, 71 and 90; `Lightlike/Regge/AreaRegge/Basic.lean`, lines 29–41 (Heron's formula), 75 (`sReg`), 100, 135 and 185; `Lightlike/Regge/AreaRegge/Realization.lean`, line 89 |
| Source | J. W. Barrett, M. Roček, R. M. Williams, *A note on area variables in Regge calculus*, arXiv:gr-qc/9710056, eq. (2) and the paragraph after it (p. 2) |
| Card written | 2 Dec 2026, from the rendered p. 2 of the arXiv PDF and the Lean files named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(p. 2) "Label the vertices 1, 2, …, 5; let s_ij be the length-squared of the edge joining vertices i and j and A_ijk the area of the triangle with vertices i, j, k. Then

> A²_ijk = (2(s_ij s_jk + s_ik s_jk + s_ij s_ik) − s²_ij − s²_jk − s²_ik)/16. (2)

As Philip Tuckey pointed out, there are pairs of four-simplexes, with squared edge-lengths (1, 1, 1, 1, 1, 1, 1, 1, 1, a) which have the same triangle areas, but with different values of a either side of 2. This follows from the fact that the A²_ijk are quadratic in a and are all a maximum at a = 2. This corresponds to a geometry in which some of the triangles are right-angled. Thus there would have to be a restriction on the class of edge-lengths considered, corresponding to a restriction on the class of metrics, to avoid this two-fold ambiguity. This can be done by restricting to some neighbourhood of the regular four-simplex."

## 2. The Lean statement, verbatim

```lean
def triAreaSq (a b c : ℝ) : ℝ := ((a + b + c) ^ 2 - 2 * (a ^ 2 + b ^ 2 + c ^ 2)) / 16
def areaSq (s : Fin 10 → ℝ) (t : Fin 10) : ℝ :=
  triAreaSq (s (triEdges t 0)) (s (triEdges t 1)) (s (triEdges t 2))
def area (s : Fin 10 → ℝ) (t : Fin 10) : ℝ := Real.sqrt (areaSq s t)
def areaSqMap (s : Fin 10 → ℝ) : Fin 10 → ℝ := fun t => areaSq s t
def sReg : Fin 10 → ℝ := fun _ => 1

theorem areaSqMap_local_inj :
    ∃ U ∈ 𝓝 sReg, IsOpen U ∧ Set.InjOn areaSqMap U ∧ IsOpen (areaSqMap '' U) ∧
      areaSqMap '' U ∈ 𝓝 (areaSqMap sReg)
theorem area_local_inj : ∃ U ∈ 𝓝 sReg, Set.InjOn area U
```

in `namespace Lightlike.AreaRegge`. `s : Fin 10 → ℝ` lists the ten squared edge lengths, and `triEdges t` names the three edges of triangle `t`. `jac_regular_isUnit` says the Jacobian of `areaSqMap` is invertible at `sReg`. `jac_corner_det` says it is singular at the corner configuration `sCorner` (squared lengths 1 on the four edges at one vertex, 2 on the other six). `corner_pair` gives two different squared-length vectors near `sCorner`, both Euclidean 4-simplices (`IsSimplex`, `corner_pair_realized`), with the same ten areas.

## 3. Dictionary

| Lean | Meaning | BRW |
|---|---|---|
| `s e` | squared edge length | `s_ij` |
| `triAreaSq a b c` | Heron's formula in squared lengths | (2): `((a+b+c)² − 2(a²+b²+c²))/16 = (2(ab+bc+ca) − a² − b² − c²)/16` |
| `areaSq`, `area` | squared areas, areas of the ten triangles | `A²_ijk`, `A_ijk` |
| `sReg` (all squared lengths 1) | the regular 4-simplex | "the regular four-simplex" |
| `areaSqMap_local_inj` | injective near `sReg`, with open image | "restricting to some neighbourhood of the regular four-simplex" |
| `corner_pair` | two simplices with the same areas | Tuckey's pairs, a different family (difference 3) |

## 4. Differences from the source

1. **Stated, not proved, in the source** (kind: the source asserts it). BRW say the two-fold ambiguity "can be done [avoided] by restricting to some neighbourhood of the regular four-simplex", with no argument. Lean proves it by the inverse function theorem: the Jacobian at `sReg` is invertible (`jac_regular_isUnit`, through an explicit integer inverse of the edge–triangle incidence matrix).
2. **Squared areas and areas** (kind: representation, both stated). `areaSqMap_local_inj` is for the squared-area map, the form of (2), and also gives an open image. `area_local_inj` is for the areas themselves, since the square root is injective on non-negative values.
3. **The counterexample family** (kind: a different example). BRW's ambiguity is Tuckey's one-parameter family (1, …, 1, a), with equal areas for a on either side of the maximum at a = 2. Lean's `corner_pair` is a different pair: two simplices near the corner configuration (squared lengths 1 at one vertex, 2 elsewhere), where the Jacobian is singular. Both show the injectivity is only local. Tuckey's family itself is not formalized. PROXY: the two families are not compared in Lean.
4. **Euclidean simplices** (kind: scope). The squared lengths are real numbers. `IsSimplex` (positive leading principal minors of the Gram matrix) and `corner_pair_realized` make the corner examples Euclidean 4-simplices of non-zero volume. BRW's setting is Euclidean Regge calculus, the same.
5. **Catalogue location** (kind: citation). LL-0058 records `brw-1999` "eq. (2)", check "neighbourhood of the regular four-simplex". The check phrase is in the paragraph after (2), which is the statement read here.

## 5. Why each hypothesis is needed

- **"near `sReg`".** Injectivity fails globally: Tuckey's family (in the source) and `corner_pair` (in Lean) give distinct simplices with equal areas.
- **The regular simplex as base point.** The inverse function theorem needs an invertible Jacobian, which holds at `sReg` and fails at `sCorner` (`jac_corner_det`).
