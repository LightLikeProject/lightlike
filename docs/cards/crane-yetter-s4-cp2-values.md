# Statement card: the Crane–Yetter invariant of `S⁴` and `CP²` against Crane–Kauffman–Yetter (QU2 trust check t1)

| | |
|---|---|
| Result | on main, at `r = 3`: `craneYetter_sphere_three`, `craneYetter_three_bd7_cky`, `craneYetter_three_sub7_cky` (`S⁴`), `craneYetter_three_cp2`, `craneYetter_three_cp2_neg` (`CP²`, both orientations); the closed form `ckyKappa`, `ckyValue`. Planned: none at `r = 4` (section 5) |
| Files | `Lightlike/TuraevViro/CraneYetterSphereSum.lean`, `CraneYetterBd7ThreeSum.lean`, `CraneYetterSubThreeSum.lean`, `CraneYetterCKY.lean`, `CraneYetterCP2.lean`, `CraneYetterCP2Support.lean`, `CraneYetterCP2Sum.lean` |
| Source | L. Crane, L. H. Kauffman, D. N. Yetter, *State-sum invariants of 4-manifolds*, J. Knot Theory Ramif. 6 (1997) 177, arXiv:hep-th/9409167 (preprint pages 20, 33, 36, 38–39 below); the same authors, *Evaluating the Crane–Yetter invariant*, arXiv:hep-th/9309063, §IV |
| Card written | 8 Dec 2026, from the text extractions of both preprints cached on disk (`~/lightlike-ops/state/analysis/qu2/cky-hep-th-9409167.txt`, `cky-hep-th-9309063.txt`, quoted below) and the Lean statements on main (proofs not re-read). The journal page numbers are not on disk; the page numbers below are those printed in the arXiv preprint |

## 1. Which `r`

The library's level is `r ≥ 3`, `q = e^{iπ/r}`, `A = e^{iπ/(2r)}`, colours `{0, …, r − 2}` on triangles and tetrahedra.
The done-when asks for `S⁴` and `CP²` against the known values without naming `r`. On main the comparison is proved at
`r = 3` only. `r = 4` (`q = e^{iπ/4}`, three colours) is the first level at which colour `1` is not invertible
(not a simple current), so it is the first level where the comparison tests more than a `ℤ/2` Gauss sum.

## 2. The known values and their source

The closed form, quoted.

- hep-th/9409167, §5, p. 36: "The resulting invariant is then seen to be I(W) = κ^{σ(W)} where
  κ = exp(iπ(−3 − r²)/(2r) − iπ/4) and σ(W) is the signature of the 4-manifold W", and, after Fig. 33, "I(W) = N^{−χ(W)/2} CY(W),
  where χ(W) is the Euler characteristic of W. Thus, equivalently CY(W) = N^{χ(W)/2} κ^{σ(W)}."
- hep-th/9409167, Proposition 6.2, p. 38: for a semisimple tortile category with trivial centre,
  "CY_C(W) = N^{χ(W)/2} y^{σ(W)}", and p. 39: for the TL category at the principal `4r`-th root of unity,
  "y = e^{−iπ(3+r²)/(2r) − iπ/4}" (the same number as `κ`, by "explicit calculations of Roberts").
- hep-th/9309063, Introduction and §IV: "Theorem. Let W be a closed 4-manifold. […] Then CY(W) = κ^{σ(W)} N^{χ(W)/2}",
  with "η = (q − q⁻¹)/(i√(2r))", "κ = exp(iπ(−3 − r²)/2r) exp(−iπ/4)", "N = η^{−2}".

The values (closed form evaluated; the evaluation is arithmetic, not quoted):

| `W` | `χ` | `σ` | closed form | `r = 3` (`N = 2`, `κ = e^{−iπ/4}`) | `r = 4` (`N = 4`, `κ = e^{−5iπ/8}`) |
|---|---|---|---|---|---|
| `S⁴` | 2 | 0 | `N` | `2` | `4` |
| `CP²` | 3 | +1 | `N^{3/2} κ` | `2 − 2i` | `8 e^{−5iπ/8} ≈ −3.0615 − 7.3910 i` |
| `CP²` reversed | 3 | −1 | `N^{3/2} κ⁻¹` | `2 + 2i` | `8 e^{5iπ/8} ≈ −3.0615 + 7.3910 i` |

Status: the closed form is quoted from the preprints on disk; the paper proves it via Roberts' chain-mail argument
(not formalized here). No explicit numerical value for `S⁴` or `CP²` at a fixed `r` is printed in either preprint
(none found in the text extraction); the values in the table are the closed form evaluated.

## 3. The triangulations on main

- `S⁴`: `sphere6 = ∂Δ⁵` on `Fin 6`, f-vector `(6, 15, 20, 15, 6)`, `n₀ − n₁ = −9`, orientation `relSign univ`; also
  `bd7` (the same complex on `{0, …, 5} ⊂ Fin 7`, orientation `relSign {0, …, 5}`) and its 1-5 subdivision `sub7`
  (orientation `o7`, `n₀ − n₁ = −13`).
- `CP²`: `cp2_9`, the 9-vertex triangulation of Kühnel and Banchoff, 36 4-simplices as listed in arXiv:2205.00595 §4,
  f-vector `(9, 36, 84, 90, 36)`, `χ = 3` (`euler4_cp2`), `n₀ − n₁ = −27`. Orientations `oCP2` and `oCP2neg = −oCP2`.
  `oCP2` has signature `+1`: the cup square of the generator of `H²(cp2_9; ℚ)` against `Σ_s oCP2(s) s` is positive.
  This is computed outside Lean (`docs/notes/qu2-t1/cp2_signature.py`); the signature is an argument of `ckyValue`, not
  a Lean computation.

## 4. The normalisation

- Lean: `craneYetter r K o = N^{n₀ − n₁} Σ_col weight`, with `N = cyN r = r / (2 sin²(π/r))`.
- CKY (p. 20 and p. 34): `≪λ≫ = N^{n₀ − n₁} Π_faces dim Π_tetrahedra dim⁻¹ Π_4-simplices ‖λ, ξ‖`, "N is the sum of the
  squares of the quantum dimensions", "N = −2r/(q − q⁻¹)², (q = exp(iπ/r))". Since `q − q⁻¹ = 2i sin(π/r)`, this is
  `r / (2 sin²(π/r))` = `cyN r`, and it equals `Σ_{n ≤ r−2} [n + 1]²`. Same power `n₀ − n₁`. So `craneYetter` is CKY's
  `CY`, not the normalised `I(W) = N^{−χ/2} CY(W)`.
- Hence `S⁴` gives `N` (`N`-dependent, not `1`): `χ(S⁴) = 2`, `σ = 0`. It is `I(S⁴)` that is `1`.
- `CP²` gives `N^{3/2} κ^{σ}`; with `ckyValue r χ σ = (√N)^χ κ^σ`, `N^{3/2}` is the positive root.
- `κ` and the Gauss sum of the Kirby colour (ASSUMPTION, by the standard surgery argument; checked numerically for
  `r = 3, 4, 5` in the numbers note, not quoted): with signed dimensions `Δ_n = (−1)^n [n + 1]` and twists
  `θ_n = (−1)^n A^{n(n+2)}`, the `+1`-framed unknot coloured `ω = Σ_n Δ_n · n` has value `p₊ = Σ_n Δ_n² θ_n`, and
  `|p₊|² = N`, `κ = p₊ / |p₊|`. CKY's `y = (a₊/a₋)^{1/2}` (p. 32) is this phase when `a₋ = conj(a₊)`. `CP²` is the
  `+1`-framed unknot, so `σ = +1` goes with `κ`, not `κ⁻¹`.
- Orientation of a 4-simplex (CKY p. 20, quoted): "‖λ, ξ‖ is given by the endomorphism of I graphically in Figure 23 if the
  orientation of ξ induced by the ordering of the vertices is the same as the ambient orientation, and by […] the network
  obtained from that in Figure 23 by mirror-imaging". Lean: `cyVertexAt` is the closed form for `o s = 1` and its complex
  conjugate otherwise. Which ambient orientation of `CP²` has `σ = +1` is not stated by CKY for a triangulation; the
  library fixes it by the cup square (section 3). The agreement `craneYetter 3 cp2_9 oCP2 = 2 − 2i` is therefore a
  one-bit test of the vertex convention (Fig. 23 versus its mirror image) against the topological sign of `σ`.

## 5. What is missing

- `r = 4`: no Lean statement about `craneYetter 4` on `S⁴` or `CP²`. The Lean `r = 4` files (`CraneYetterFourLow`,
  `sphere_sum_four`, `craneYetterFourLow_move15_ne`) are the wrong-`q` control (colours `{0, 1}`, weights at
  `q = e^{iπ/4}`, `N = 3`), not the level-4 invariant.
- The signature is not formalized; `σ` enters as a number.
- A "wrong `q` breaks the value" control on `CP²` (on `S⁴` it is on main as `craneYetterFourLow_sphere6`).

## 6. Differences from the source

1. CKY state the closed form for every closed 4-manifold and every `r`; the library proves single values.
2. The vertex is the braided vertex of CKY Fig. 23 in the closed form `cyVertexLoc` (see the card LL-0635); its agreement
   with the diagram is numerical evidence, not a proof.
3. The pages are those of the arXiv preprint; the journal pages are not on disk.
