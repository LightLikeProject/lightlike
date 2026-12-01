# The 15j network of an ordered 4-simplex as one Temperley–Lieb operator word

Question: which operator word of the model of the Temperley–Lieb algebra (`Lightlike/TemperleyLieb/`) has the closed value
`cyVertexLoc` (`Lightlike/TuraevViro/CraneYetter.lean`), so that `closedVal net15j = cyVertexLoc` can be stated and proved?

Answer (`MEASURED`, numerics only, no Lean): the word below, read from Fig. 23 of Crane, Kauffman and Yetter,
*State-sum invariants of 4-manifolds, I* (arXiv:hep-th/9409167, p. 21), with the inverse crossing `crossInv`, agrees with
`cyVertexLoc` to machine precision on random admissible colourings: `r = 3`: 200 colourings, maximal error `8.7e-16`;
`r = 4`: 400, `2.2e-15`; `r = 5`: 200, `3.2e-15`; `r = 6`: 60, `5.3e-15` (relative error, absolute where the value is
below 1). With `cross` instead of `crossInv` the value is the complex conjugate of `cyVertexLoc`, the mirror image.
The evaluation is the model itself at `q = e^{iπ/r}`, `A = e^{iπ/(2r)}`: sequences of bits, `capOp`, `cupOp`, `modelE`,
the recursion of `jw`, `Vop`, `Wop`, `bundleX` transcribed literally; no recoupling formula is used.

## The figure

Five vertical dumbbells, one per tetrahedron `m̂` (the face of the 4-simplex `01234` omitting the vertex `m`): a bottom
vertex fusing two legs into the tetrahedron band `I m`, the band, a top vertex splitting it into two legs. The legs are
the faces of the tetrahedron, `τ_k` the face omitting its `k`-th vertex: for `0̂, 2̂, 4̂` bottom right `τ₀`, top right
`τ₁`, bottom left `τ₂`, top left `τ₃`; for `1̂, 3̂` left and right exchanged. Ten arcs join the two legs of each
triangle; the arc of `123` passes over the arcs of `134` and `034`. Layout: `2̂` and `4̂` above, `3̂`, `0̂`, `1̂` below.

## The word (bottom to top)

Bands are named by their triangle or tetrahedron; widths are the colours; `cup`/`cap` of a band of width `w` is
`nestCup`/`nestCap` of `w` strands at the position of the band; a vertex at band position `p` is `sh p` of `Wop`/`Vop`.

1. cups, outermost first: `024`; `124` inside it; `234` to the right of `124`; `014` inside `124`.
   Bands: `024, 124, 014, 014, 124, 234, 234, 024`.
2. bottom vertices: `3̂` fuses `(124, 014)` into `I 3`; `0̂` fuses `(124, 234)` into `I 0`; `1̂` fuses `(234, 024)` into `I 1`.
3. top vertices: `3̂` splits `I 3` into `(024, 012)`; `0̂` splits `I 0` into `(123, 134)`; `1̂` splits `I 1` into `(034, 023)`.
4. cap of the two `024` bands (leftmost pair). Bands: `012, 014, 123, 134, 034, 023`.
5. crossings: `134` moves left under `123`, then `034` moves left under `123` (`bundleX` with `crossInv`).
   Bands: `012, 014, 134, 034, 123, 023`.
6. cup `013` between `034` and `123`.
7. bottom vertices: `2̂` fuses `(014, 134)` into `I 2`; `4̂` fuses `(013, 123)` into `I 4`.
8. top vertices: `2̂` splits `I 2` into `(013, 034)`; `4̂` splits `I 4` into `(012, 023)`.
   Bands: `012, 013, 034, 034, 013, 012, 023, 023`.
9. caps: `034`, then `013`, then `023`, then `012`. The closed value is the coefficient of the vacuum.

The script (bit-sequence model, the word, the comparison with a literal transcription of `cyVertexLoc`) is kept with
the other numerics of the Crane–Yetter route; the word above is all that a Lean definition needs.

## Consequences for the Lean proof

- `net15j` is a definition by this word, with the face and tetrahedron colours as parameters; the dumbbells are
  `Vop * Wop` with the tetrahedron colour as channel, so the gluing identity along a tetrahedron (`closedVal_glue`,
  generic `q`; its root form is separate work) applies to them directly.
- The statement `closedVal net15j = cyVertexLoc` is numerically true at the root of unity itself (not only in a limit),
  for every admissible colouring tested.
- Proof route (`ASSUMPTION`, not yet tried in Lean): remove the two crossings by moving the band `123` (naturality of the
  bundle crossing through vertices, twist eigenvalues, `twist_Vop`), which produces the phase `A^P (-1)^s` and the
  braiding `λ^{a₀ b₀}_x`; resolve the planar remainder into the cycle of five recouplings `Tet/θ` around the channel
  `x` (`Fc_eq_klCoef`, `klCoef_root`), giving the closed form `cyVertexLoc_eq_sixJ`. Estimate 10 to 15 pieces
  (`ASSUMPTION`): the definition and its window bookkeeping, the crossing removal, five recoupling steps, the phase,
  the root of unity.
