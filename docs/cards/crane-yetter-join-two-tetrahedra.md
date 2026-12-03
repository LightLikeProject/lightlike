# Statement card: joining two blobs along two shared tetrahedra (Crane–Yetter, the core join)

| | |
|---|---|
| Result | planned: `Lightlike.TemperleyLieb.closedVal_rot_Qab_root` (completeness at a rotated band, the generic step) and `Lightlike.TV.star33Before_join` (its instance at the 3-3 star around `012`); no catalogue entry yet |
| Files | planned: `Lightlike/TuraevViro/RotCompleteness.lean`, `Lightlike/TuraevViro/Star33Join.lean` |
| Source | L. Crane, L. H. Kauffman and D. N. Yetter, *State-sum invariants of 4-manifolds*, J. Knot Theory Ramif. 6 (1997) 177-234, arXiv:hep-th/9409167, Lemma 3.5 (p. 23) and Figure 25 (p. 25) |
| Card written | 3 Dec 2026, from the arXiv PDF: Lemma 3.5 and its proof (pp. 22-23) and Figures 24-29 (pp. 24-30) read on the rendered pages; the Lean statements below are planned, not yet proved |

## 1. The source, word for word

Lemma 3.5 (p. 23): "If M is a 4-manifold equipped with an ordered triangulation T, and D is a 4-blob formed by the
union of 4-simplices in T, then the state-sum […] decomposes as […] and for each λ the first factor (the sum on µ) is
equal to the evaluation of the network associated to the boundary of the 4-blob D."

From its proof: "Select a 4-simplex σ in D which intersect the boundary in a cell of dimension 3. Then D′ = D \ σ is a
4-blob. […] those assigned "inward dumbbells" in one of D′ or σ are assigned "outward dumbbells" in the other and
vice-versa. […] it suffices to show that a local evaluation of the part of the diagram describing the state-sum which
includes the contributions of σ, and all simplices in D′ ∩ σ is equal to the local evaluation of the remaining faces of
σ. A series of diagrammatic calculations verifies this." Figure 25: "One case of joining blobs which share two
tetrahedra".

Figure 25 (read on p. 25) is four rows joined by `=`: the sum over `k, l, m, A, B` with weight
`dim(m) dim⁻¹(l) dim⁻¹(k)` of four dumbbells in a row (labels `k, l*, l, k*`, the face `m` joining the lower ends of
the first two and of the last two); the sum over `k, m, B` with weight `dim(m) dim⁻¹(k)` after the `l` pair is
removed; the sum over `k, B` after the `m` bands are removed; the four arcs that remain.

## 2. The Lean statements (planned)

The generic step, completeness at a band bent sideways (the rotation `rot` of `Rotation.lean`):

```lean
theorem closedVal_rot_Qab_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s a b t n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    -- T, B words with continuous entries, in the form of `closedVal_mid_band_Qab_root`, at the widths of the
    -- rotated band
    :
    closedVal (T θ₀ * sh s (rot (qE θ₀) n (Qab (qE θ₀) a b)) * B θ₀) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        (kapRec (qE θ₀) a b i)⁻¹ * closedVal (T θ₀ * sh s (rot (qE θ₀) n (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i)) * B θ₀)
```

The instance at the 3-3 star around `012`: for every colouring within the level, the sum of glued hosts of
`star33Sum_before` is the closed value of one word, the glued host with the two dumbbells of `0123` and the band of
the face `012` removed and their legs joined by face:

```lean
theorem star33Before_join (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2) :
    ∑ x ∈ range (r - 1), ∑ w ∈ range (r - 1),
        (tlDelta r w : ℂ) * (cyTetWeight r (star33ColB1 c x w) {0, 1, 2, 3} : ℂ) * star33GBefore r (star33ColB1 c x w) =
      star33JoinBefore r c
```

with `star33JoinBefore r c` the gated closed value of the joined word (to be defined with the proof).

## 3. Dictionary

| Lean | CKY |
|---|---|
| `Vop a b i * Wop a b i` with channel `a + b - 2i` | a dumbbell (two TL 3-vertices joined by a bar) |
| `(kapRec a b i)⁻¹ = tlDelta / tlTheta` | `dim(m)` with the normalisation of the basis vectors `A, B` (the thetas absorbed in CKY's labels) |
| `rot n` | the bend of a band that turns a horizontal dumbbell (Fig. 25, row 2: the face band `m` between the lower ends of two dumbbells) into a vertical one |
| `cyTetWeight` of `0123` | `dim(k)⁻¹` with its two thetas: its pairing `(123, 013) (023, 012)` is the pair of the two completeness steps |

## 4. Differences from the source

1. CKY state Lemma 3.5 for a blob in a manifold, with their own network for a blob boundary. The planned instance is
   the 3-3 star around `012` only, on the Lean glued words (`star33GBefore`), not CKY's blob network. The step that makes
   the two agree is a planar bending of the face band `012`: MEASURED crossing-free in the glued word (band trace), so no
   braiding enters.
2. CKY sum over basis vectors `A, B` of the multiplicity spaces; in the Temperley–Lieb case these are one-dimensional
   and the sum is over the channel colours only, with the theta normalisation written out.
3. Numerical check (pre-registered, `cable.py`): the face sum read as completeness on the bundle `(e1, 023)` matches the
   straightened word, max relative 1.5e-14 at r = 4 (6 colourings); a twist on the joined strands fails (1.22).
