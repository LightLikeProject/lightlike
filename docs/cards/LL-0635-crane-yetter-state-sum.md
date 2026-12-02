# Statement card: the Crane–Yetter state sum (LL-0635)

| | |
|---|---|
| Result | `Lightlike.TV.craneYetter`, `craneYetterWeight`, `craneYetterWeight_zero`, `cyVertexAt_neg` (and `sum_tlDelta_hopf`, `sum_tlDelta_sq`), entry LL-0635 (area TuraevViro, milestone QU2 piece p1) |
| File | `Lightlike/TuraevViro/CraneYetter.lean`, lines 36-127 and 197 |
| Source | L. Crane, L. H. Kauffman and D. N. Yetter, *State-sum invariants of 4-manifolds*, J. Knot Theory Ramif. 6 (1997) 177-234, arXiv:hep-th/9409167, §5.1 "Translation" (p. 34) |
| Card written | 2 Dec 2026, from the arXiv PDF: the text extraction and the rendered page 34 (read in full); the Lean file named above (definitions and statements read, not the proofs). The catalogue entry's source is `pending`; this card is a comparison of the state-sum formula, not of the vertex (see difference 4) |

## 1. The source, word for word

(§5.1, p. 34.) "First recall the general definition for a Crane-Yetter invariant:"

> CY_C(M) = Σ_{λ ∈ Λ_{CSB}(T)} ≪λ≫, where ≪λ≫ = N^{n₀−n₁} Π_{faces σ} dim(λ(σ)) Π_{tetrahedra τ} dim(λ(τ))^{−1} Π_{4-simplices ξ} ‖λ, ξ‖

> and ‖λ, ξ‖ is the 15j-network appropriate to the 4-simplex ξ and the coloring λ. Recall n₀ (resp. n₁) is the number of vertices (resp. edges) in the triangulation and N is the sum of the squares of the quantum dimensions.

> In the case of where our category is the truncation of Rep(U_q(sl₂)) at a root of unity, we choose as S, the irreducible representations of U_q(sl₂) at A = √q a 4r-th root of unity, labelling them {0, 1, 2, ..., r − 2}; […] and N, the sum of the squares of the quantum dimensions, has the specific value N = −2r/(q − q⁻¹)². (q = exp(iπ/r)).

The Temperley–Lieb form:

> CY(M) = Σ_{λ ∈ Λ(T)} ≪λ≫ where the sum runs over all labellings of faces and tetrahedra by elements of {0, 1, ..., r − 2} and ≪λ≫ = N^{n₀−n₁} Π_{faces σ} dim(λ(σ)) Π_{tetrahedra τ} dim(λ(τ)) θ(λ(τ), λ(τ₀), λ(τ₂)) θ(λ(τ), λ(τ₁), λ(τ₃)) × Π_{4-simplices ξ} ‖λ, ξ‖_{TL}

> Here ‖λ, ξ‖_{TL} denotes the TL 15j-symbol associated to ξ and the coloring λ, that is the network given by the diagram of Figure 23, with TL 3-vertices in place of the ends of every "dumbbell", and τ₀, τ₁, τ₂, τ₃ are the faces of the tetrahedron τ obtained by omitting the lowest numbered,…, highest numbered vertex of τ in the ordering on T.

## 2. The Lean definitions, verbatim

```lean
noncomputable def tlDelta (r n : ℕ) : ℝ := (-1) ^ n * qnum r (n + 1)

noncomputable def cyTetWeight (r : ℕ) (col : Finset V → ℕ) (t : Finset V) : ℝ :=
  if h : #t = 4 then
    let v := t.orderEmbOfFin h
    tlDelta r (col t) / (tlTheta r (col t) (col (t.erase (v 0))) (col (t.erase (v 2))) *
      tlTheta r (col t) (col (t.erase (v 1))) (col (t.erase (v 3))))
  else 0

noncomputable def cyN (r : ℕ) : ℝ := r / (2 * Real.sin (Real.pi / r) ^ 2)

noncomputable def craneYetterWeight (r : ℕ) (K : Complex4 V) (o : Finset V → ℤ) (col : Finset V → ℕ) : ℂ :=
  (∏ f ∈ K.tris, (tlDelta r (col f) : ℂ)) * (∏ t ∈ K.tets, (cyTetWeight r col t : ℂ)) *
    ∏ s ∈ K.simps, cyVertexAt r col s (o s)

noncomputable def craneYetter (r : ℕ) (K : Complex4 V) (o : Finset V → ℤ) : ℂ :=
  (cyN r : ℂ) ^ (((K.faces 0).card : ℤ) - (K.faces 1).card) *
    ∑ c ∈ (Lightlike.SpinFoam.colFaces K).pi (fun _ => range (r - 1)),
      craneYetterWeight r K o (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces K) c)

theorem craneYetterWeight_zero {r : ℕ} (hr : 2 ≤ r) (K : Complex4 V) (o : Finset V → ℤ) :
    craneYetterWeight r K o (fun _ => 0) = 1
```

in `namespace Lightlike.TV`; `tlTheta` is the Kauffman–Lins theta net (line 41), `cyVertexAt` the vertex of a 4-simplex (line 95), equal to the complex conjugate for orientation `−1` (`cyVertexAt_neg`).

## 3. Dictionary

| Lean | CKY §5.1 |
|---|---|
| colours in `range (r − 1)` = `{0, …, r − 2}` on triangles and tetrahedra | "labellings of faces and tetrahedra by elements of {0, 1, ..., r − 2}" |
| `tlDelta r n = (−1)^n [n + 1]` on every triangle | dim(λ(σ)) (the TL loop value) |
| `cyTetWeight` = `Δ(τ) / (θ(τ, τ₀, τ₂) θ(τ, τ₁, τ₃))`, faces by omitting `v 0, …, v 3` in the vertex order | the tetrahedron factor of the TL form (difference 1) |
| `cyN r = r / (2 sin²(π/r))` | N = −2r/(q − q⁻¹)² at q = e^{iπ/r}: (q − q⁻¹)² = −4 sin²(π/r), so N = r/(2 sin²(π/r)) |
| `(K.faces 0).card − (K.faces 1).card` | n₀ − n₁ |
| `cyVertexAt r col s (o s)` | ‖λ, ξ‖_{TL}, the network of Fig. 23 |

## 4. Differences from the source

1. **The tetrahedron factor: Δ/(θθ) against Δ·θ·θ** (kind: discrepancy, suspected misprint in the source; for the integrator). The rendered page 34 prints the TL tetrahedron factor as dim(λ(τ)) θ(λ(τ), λ(τ₀), λ(τ₂)) θ(λ(τ), λ(τ₁), λ(τ₃)), a product. Lean uses `Δ(τ) / (θ θ)`. The KR form on the same page has dim(λ(τ))^{−1}; translating the four KR 3-vertices at the ends of the two dumbbells of τ (one in each of the two 4-simplices sharing τ) to TL vertices divides by the theta nets, which gives Lean's quotient, not the printed product. The Lean module docstring records numerical checks of its normalisation (the value N on S⁴, N^{3/2} κ^σ on CP², and the 3-3 move, at r = 3, 4, 5); these are numerical evidence, not proofs. Not settled here.
2. **Orientation** (kind: representation). Lean carries an orientation `o` of the 4-simplices and takes the complex conjugate vertex on negatively oriented ones (`cyVertexAt_neg`); CKY's vertex depends on the orientation of the 4-simplex through the network of Fig. 23 ("correctly oriented vertex-ordered 4-simplex", caption of Fig. 23). The equivalence of the two conventions is not checked here.
3. **Definitions, no invariance** (kind: scope). LL-0635 defines the state sum and proves that the zero colouring has weight 1 and the conjugation rule; invariance under Pachner moves (that `CY` is an invariant of the 4-manifold) is not part of this entry (it is the QU2 main item).
4. **The vertex** (kind: comparison pending). The closed form of `cyVertexLoc` was not compared with the diagram of Fig. 23 for this card; the catalogue note's "comparison pending" for the vertex stands.
5. **Signed dimensions** (kind: convention). Lean's `Δ_n = (−1)^n [n + 1]` is the Kauffman–Lins loop value; CKY write dim(λ(σ)) and say the TL translation follows "the formula of Figure 19". The sign convention is the TL one, consistent with CKY's TL form.

## 5. Why each hypothesis is needed

- **`2 ≤ r` in `craneYetterWeight_zero`.** The proof uses `Δ_0 = [1] = 1` and `θ(0, 0, 0) = 1`, which hold for the quantum integers at `q = e^{iπ/r}` when `r ≥ 2`; for `r ≤ 1` the colour range `{0, …, r − 2}` is empty.
- **The state sum itself has no hypotheses**; it is a definition for every `r`, `K` and `o`.
